import FiveQutritCodes.Shared
import FiveQutritCodes.FixedBlocks
import FiveQutritCodes.ModelInvariant
import FiveQutritCodes.RowInvariant

/-! Logical Pauli errors of weight two, expressed in the same symplectic
stabilizer model as the one-erasure criterion. -/
namespace FiveQutritCodes.Distance

open FixedSite Site Checks Equivalence

abbrev Labeled := Site.Site × Row

def weight : List Labeled → Nat
  | [] => 0
  | (_,p) :: rest => (if p = (0,0) then 0 else 1) + weight rest

def Matches (u : Wedge) (ps : List Labeled) := ∀ e ∈ ps, combine u e.1 = e.2

/-- A weight-two Pauli is logical if it commutes with all three checks and is
not their linear combination. -/
def HasWeightTwoLogical (ms : List Site.Site) : Prop :=
  ∃ ps : List Labeled, ps.map Prod.fst = ms ∧ weight ps = 2 ∧ fullSyndrome ps = Checks.zeroWedge ∧
    ¬ ∃ u : Wedge, Matches u ps

private def good (ms : List Site.Site) (rs : List Row) : Prop :=
  let ps := ms.zip rs
  ps.map Prod.fst = ms ∧ weight ps = 2 ∧ fullSyndrome ps = Checks.zeroWedge ∧
    ∀ x y z : Trit, ¬ Matches ⟨x,y,z⟩ ps

private instance (ms : List Site.Site) (rs : List Row) : Decidable (good ms rs) := by
  unfold good Matches; infer_instance

private theorem witness (ms rs) (h : good ms rs) : HasWeightTwoLogical ms :=
  ⟨_, h.1, h.2.1, h.2.2.1, fun ⟨u, hmatch⟩ => h.2.2.2 u.x u.y u.z hmatch⟩

private def pureError (i : Fin 7) : List Row :=
  [(0,1), if i.val = 6 then (1,0) else (0,2), (0,0), (0,0), (0,0)]

theorem pure_rep_two (i : Fin 7) : HasWeightTwoLogical (Shared.pureRep i) := by
  have all : ∀ j : Fin 7, good (Shared.pureRep j) (pureError j) := by decide
  exact witness _ _ (all i)

theorem fixed_rep_two : HasWeightTwoLogical Impure.fixedRep :=
  witness _ [(0,0),(0,1),(0,2),(0,0),(0,0)] (by decide)

private theorem weight_perm {ps qs : List Labeled} (h : ps.Perm qs) : weight ps = weight qs := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [weight, ih]
  | swap => simp [weight, Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

private theorem syndrome_perm {ps qs : List Labeled} (h : ps.Perm qs) : fullSyndrome ps = fullSyndrome qs := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [fullSyndrome, ih]
  | swap =>
    have law : ∀ a b c : Trit, a + (b + c) = b + (a + c) := by decide
    simp [fullSyndrome, add, law]
  | trans _ _ ih jh => exact ih.trans jh

private theorem lift_perm {ms ns : List Site.Site} (h : ms.Perm ns) (ps : List Labeled)
    (e : ps.map Prod.fst = ms) : ∃ qs : List Labeled, ps.Perm qs ∧ qs.map Prod.fst = ns := by
  induction h generalizing ps with
  | nil => exact ⟨ps,.refl _,e⟩
  | cons a _ ih =>
    rcases ps with _ | ⟨p, ps⟩
    · contradiction
    rcases List.cons.inj e with ⟨ha,ht⟩
    obtain ⟨qs,hp,hq⟩ := ih ps ht
    exact ⟨p::qs, .cons _ hp, by simp [ha,hq]⟩
  | swap =>
    rcases ps with _ | ⟨p, ps⟩
    · contradiction
    rcases ps with _ | ⟨q,ps⟩
    · cases e
    rcases List.cons.inj e with ⟨a,eq⟩
    rcases List.cons.inj eq with ⟨b,ht⟩
    exact ⟨q::p::ps, .swap .., by simp [a,b,ht]⟩
  | trans _ _ ih jh =>
    obtain ⟨as,ha,ea⟩ := ih ps e
    obtain ⟨bs,hb,eb⟩ := jh as ea
    exact ⟨_,ha.trans hb,eb⟩

private theorem through_perm {ms ns : List Site.Site} (h : ms.Perm ns) :
    HasWeightTwoLogical ms → HasWeightTwoLogical ns := by
  rintro ⟨ps,e,w,s,m⟩
  obtain ⟨qs,hp,hq⟩ := lift_perm h ps e
  exact ⟨qs, hq, (weight_perm hp).symm.trans w, (syndrome_perm hp).symm.trans s,
    fun ⟨u,hu⟩ => m ⟨u,fun t ht => hu t (hp.mem_iff.mp ht)⟩⟩

private theorem row_inj (g : Block) (hg : det g = 1) (a b : Row) :
    actRow a g = actRow b g ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  simpa only [Model.undo _ _ hg] using congrArg (actRow · (Model.inv g)) h

private theorem lift_local {ms ns : List Site.Site} (h : LocalChanges ms ns) (ps : List Labeled)
    (e : ps.map Prod.fst = ms) : ∃ qs : List Labeled, qs.map Prod.fst = ns ∧ weight qs = weight ps ∧
      fullSyndrome qs = fullSyndrome ps ∧ ∀ u, Matches u qs ↔ Matches u ps := by
  induction h generalizing ps with
  | nil => exact ⟨ps,e,rfl,rfl,fun _ => Iff.rfl⟩
  | cons m g unit _ ih =>
    rcases ps with _ | ⟨⟨m',p⟩,ps⟩
    · contradiction
    rcases List.cons.inj e with ⟨rfl, ep⟩
    obtain ⟨qs,hq,hw,hs,hm⟩ := ih ps ep
    refine ⟨(act m' g,actRow p g)::qs, by simp [hq], ?_, ?_, ?_⟩
    · have hz : actRow p g = (0,0) ↔ p = (0,0) := by
        simpa only [Model.zero_act] using row_inj g unit p (0,0)
      simp [weight,hz,hw]
    · simp [fullSyndrome,Model.syndrome_act _ _ g unit,hs]
    · intro u
      change (∀ v ∈ _::qs, _) ↔ (∀ v ∈ _::ps, _)
      simp only [List.mem_cons, forall_eq_or_imp, Model.combine_act, row_inj _ unit]
      exact and_congr_right (fun _ => hm u)

private theorem through_local {ms ns} (h : LocalChanges ms ns) : HasWeightTwoLogical ms → HasWeightTwoLogical ns := by
  rintro ⟨ps,e,w,s,m⟩
  obtain ⟨qs,hq,hw,hs,hm⟩ := lift_local h ps e
  exact ⟨qs,hq,hw.trans w,hs.trans s,fun ⟨u,hu⟩ => m ⟨u,(hm u).mp hu⟩⟩

open RowBasis (Move move mapSite)

private def change (u : Move) (ps : List Labeled) : List Labeled :=
  ps.map (fun (s,p) => (mapSite (move u) s, p))

private theorem weight_change (u : Move) (ps : List Labeled) : weight (change u ps) = weight ps := by
  induction ps with
  | nil => rfl
  | cons e ps ih => simpa only [change,List.map_cons,weight,Nat.add_left_cancel_iff] using ih

private theorem move_add (u : Move) (v w : Wedge) :
    add (move u v) (move u w) = move u (add v w) := by
  have plus : ∀ i j a b : Trit, (i+j)+(a+b) = (i+a)+(j+b) := by decide
  have neg : ∀ i j : Trit, (0-i)+(0-j) = 0-(i+j) := by decide
  cases u with
  | shear s => cases s <;> simp [move,add,plus]
  | flip => simp [move,add,minus,neg]

private theorem syndrome_change (u : Move) (ps : List Labeled) :
    fullSyndrome (change u ps) = move u (fullSyndrome ps) := by
  induction ps with
  | nil => exact ((RowInvariant.move_zero_iff _ _).mpr rfl).symm
  | cons e ps ih =>
    change add (syndrome (mapSite (move u) e.1) e.2) (fullSyndrome (change u ps)) = _
    simp only [RowInvariant.syndrome_move,ih,move_add,fullSyndrome]

private theorem through_move (u : Move) (ms : List Site.Site) :
    HasWeightTwoLogical ms → HasWeightTwoLogical (ms.map (mapSite (move u))) := by
  rintro ⟨ps,e,w,s,m⟩
  refine ⟨change u ps, by simp [change,← e,List.map_map], (weight_change _ _).trans w,
     (syndrome_change _ _).trans ((RowInvariant.move_zero_iff u _).mpr s), ?_⟩
  rintro ⟨v,hv⟩
  let a := RowInvariant.inverseCoefficients u v
  have h : RowInvariant.coefficients u a = v := RowInvariant.restored u v
  apply m
  refine ⟨a,fun t ht => ?_⟩
  have mapped := hv _ (List.mem_map_of_mem (f := fun p : Labeled => (mapSite (move u) p.1,p.2)) ht)
  exact (RowInvariant.combine_move u a t.1).symm.trans (h ▸ mapped)

private theorem through_word (g : List Move) (ms : List Site.Site) (h : HasWeightTwoLogical ms) :
    HasWeightTwoLogical (ms.map (mapSite (RowBasis.run g))) := by
  induction g generalizing ms with
  | nil => simpa only [show mapSite (RowBasis.run []) = id from rfl,List.map_id_fun] using h
  | cons u rest ih =>
    simpa only [List.map_map] using ih _ (through_move u _ h)

private theorem move_iff (u : Move) (ms : List Site.Site) :
    HasWeightTwoLogical ms ↔ HasWeightTwoLogical (ms.map (mapSite (move u))) := by
  refine ⟨through_move _ _,fun h => ?_⟩
  have back (s : Site.Site) : mapSite (RowBasis.run (RowInvariant.undo u)) (mapSite (move u) s) = s := by
    change RowBasis.fromColumns (RowBasis.run _ (move u _)) (RowBasis.run _ (move u _)) = s
    rw [RowInvariant.undo_move,RowInvariant.undo_move]; rfl
  simpa only [List.map_map,Function.comp_def,back,List.map_id_fun',id_eq] using
    through_word (RowInvariant.undo u) _ h

theorem weight_two_invariant {ms ns} (h : CodeEquiv ms ns) :
    HasWeightTwoLogical ms ↔ HasWeightTwoLogical ns := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | perm h => exact ⟨through_perm h,through_perm h.symm⟩
  | localOps h => exact ⟨through_local h,through_local (Model.changes_symm h)⟩
  | shear s ms =>
    have same : mapSite (move (.shear s)) = changeRows s := by cases s <;> rfl
    simpa only [same] using move_iff (.shear s) ms
  | neg ms => exact move_iff .flip ms

end FiveQutritCodes.Distance
