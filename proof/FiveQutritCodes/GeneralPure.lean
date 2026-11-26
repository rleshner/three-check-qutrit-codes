import FiveQutritCodes.RowSpan
import FiveQutritCodes.FramePair

/-! Pure stabilizers with three independent checks at arbitrary length. -/

namespace FiveQutritCodes.GeneralPure

open Site Checks Model Equivalence

/-- Three independent commuting checks detecting every single-site nonidentity Pauli. -/
def PureAt (n : Nat) (ms : List Site.Site) : Prop :=
  ms.length = n ∧ PairwiseCommuting ms ∧ Independent ms ∧
    ∀ s ∈ ms, ∀ p : Row, syndrome s p = Checks.zeroWedge → p = (0,0)

/-- All entries lie on the same projective line. Each line has two nonzero vectors. -/
def OnOneLine (ws : List Wedge) : Prop :=
  ∃ u : Wedge, u ≠ Checks.zeroWedge ∧ ∀ w ∈ ws, u = w ∨ u = minus w

def AdmissibleAt (n : Nat) (ws : List Wedge) : Prop :=
  ws.length = n ∧ wedgeSum ws = Checks.zeroWedge ∧ Nonzero ws ∧ ¬OnOneLine ws

theorem pure_iff_admissible (n : Nat) (ms : List Site.Site) :
    PureAt n ms ↔ AdmissibleAt n (ms.map wedge) := by
  simp only [PureAt, AdmissibleAt, Independent, OnOneLine, Nonzero, List.length_map,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨hn,hc,hi,hd⟩
    have hf := (no_commuting_single_site_iff _).mp hd
    exact ⟨hn, (pairwise_commuting_iff_wedge_sum_zero _).mp hc, hf,
      fun h => hi ((row_dependence_iff _ hf).mpr h)⟩
  · rintro ⟨hn,hs,hf,hi⟩
    exact ⟨hn, (pairwise_commuting_iff_wedge_sum_zero _).mpr hs,
      fun h => hi ((row_dependence_iff _ hf).mp h), (no_commuting_single_site_iff _).mpr hf⟩

theorem canonical_realizes {ws : List Wedge} (h : Nonzero ws) :
    (ws.map canonical).map wedge = ws := by
  simp only [List.map_map]
  exact (List.map_congr_left (g := id) (fun w hw => wedge_canonical w (h w hw))).trans
    (List.map_id _)

/-- Within the one-erasure model, purity is equivalent to full rank at every site. -/
theorem pure_iff_eligible_nonzero (n : Nat) (ms : List Site.Site) :
    PureAt n ms ↔ EligibleAt n ms ∧ Nonzero (ms.map wedge) := by
  constructor
  · intro h
    refine ⟨⟨h.1, h.2.1, h.2.2.1, ?_⟩, ((pure_iff_admissible n ms).mp h).2.2.1⟩
    rintro pre s post rfl p hp
    have zero (v : Site.Site) : combine Checks.zeroWedge v = (0,0) := by
      simp [combine, Checks.zeroWedge, Fin.zero_mul]
    rw [h.2.2.2 s List.mem_append_cons_self p hp]
    exact ⟨Checks.zeroWedge, List.map_congr_left (fun v _ => zero v), zero s,
      List.map_congr_left (fun v _ => zero v)⟩
  · rintro ⟨h,hn⟩
    refine ⟨h.1, h.2.1, h.2.2.1, (no_commuting_single_site_iff _).mpr ?_⟩
    exact fun s hs => hn _ (List.mem_map_of_mem hs)

theorem physical_iff_wedge {n : Nat} {xs ys : List Site.Site} (hx : PureAt n xs) :
    RowSpan.PhysicalEquiv xs ys ↔ WedgeEquiv (xs.map wedge) (ys.map wedge) :=
  let h := (pure_iff_eligible_nonzero n xs).mp hx
  (RowSpan.physical_iff h.1).trans (pure_equiv_iff h.2)

def pureSetoid (n : Nat) : Setoid {ms : List Site.Site // PureAt n ms} where
  r x y := RowSpan.PhysicalEquiv x.val y.val
  iseqv := ⟨fun _ => .refl _, fun h => h.symm, fun h k => h.trans k⟩

def wedgeSetoid (n : Nat) : Setoid {ws : List Wedge // AdmissibleAt n ws} where
  r x y := WedgeEquiv x.val y.val
  iseqv := ⟨fun _ => .refl _, fun h => h.symm, fun h k => h.trans k⟩

def wedgeClass (n : Nat) : Quotient (pureSetoid n) → Quotient (wedgeSetoid n) :=
  Quotient.lift (fun x => Quotient.mk _ ⟨x.val.map wedge, (pure_iff_admissible n _).mp x.property⟩)
    (fun x _ h => Quotient.sound ((physical_iff_wedge x.property).mp h))

/-- All pure physical equivalence classes at any length correspond bijectively
to admissible zero-sum lists of oriented normals modulo shears and permutations. -/
theorem wedge_class_bijective (n : Nat) :
    Function.Injective (wedgeClass n) ∧ Function.Surjective (wedgeClass n) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ x =>
      induction b using Quotient.inductionOn with | _ y =>
        intro h
        exact Quotient.sound ((physical_iff_wedge x.property).mpr (Quotient.exact h))
  · intro q
    induction q using Quotient.inductionOn with | _ w =>
      have hw := canonical_realizes w.property.2.2.1
      have hm := (pure_iff_admissible n _).mpr (hw ▸ w.property)
      refine ⟨Quotient.mk _ ⟨w.val.map canonical, hm⟩, Quotient.sound ?_⟩
      change WedgeEquiv ((w.val.map canonical).map wedge) w.val
      rw [hw]
      exact .refl _


open RowBasis (Matrix apply onColumns e1 e2 e3)

/-- Determinant of the matrix whose columns are the three indicated vectors. -/
def determinant (m : Matrix) : FixedSite.Trit :=
  let a := m.first
  let b := m.second
  let c := m.third
  a.x * (b.y*c.z - b.z*c.y) + a.y * (b.z*c.x - b.x*c.z) + a.z * (b.x*c.y - b.y*c.x)

private theorem cofactor_cube (s : Shear) (v : Wedge) :
    cofactor s (cofactor s (cofactor s v)) = v := by
  obtain ⟨a,b,c⟩ := v
  cases s <;> revert a b c <;> decide

private theorem cofactor_minus (s : Shear) (v : Wedge) :
    cofactor s (minus v) = minus (cofactor s v) := by
  obtain ⟨a,b,c⟩ := v
  cases s <;> revert a b c <;> decide

private theorem cofactor_line (s : Shear) (ws : List Wedge) (h : OnOneLine ws) :
    OnOneLine (ws.map (cofactor s)) := by
  obtain ⟨u,hu,hw⟩ := h
  refine ⟨cofactor s u, (cofactor_nonzero s _).mpr hu, ?_⟩
  intro w h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  rcases hw v hv with eq | eq
  · exact .inl (congrArg (cofactor s) eq)
  · exact .inr ((congrArg (cofactor s) eq).trans (cofactor_minus s v))

private theorem admissible_shear {n : Nat} (s : Shear) {ws : List Wedge}
    (h : AdmissibleAt n ws) : AdmissibleAt n (ws.map (cofactor s)) := by
  refine ⟨(List.length_map ..).trans h.1, ?_, (preserves_nonzero (.shear s ws)).mp h.2.2.1, ?_⟩
  · have hz : cofactor s Checks.zeroWedge = Checks.zeroWedge := by cases s <;> decide
    rw [RowInvariant.cofactor_sum, h.2.1, hz]
  · intro line
    exact h.2.2.2 (by simpa only [List.map_map, Function.comp_def, cofactor_cube, List.map_id_fun']
      using cofactor_line s _ (cofactor_line s _ line))

theorem admissible_invariant {n : Nat} {xs ys : List Wedge} (h : WedgeEquiv xs ys) :
    AdmissibleAt n xs ↔ AdmissibleAt n ys := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | perm p => simp only [AdmissibleAt, Nonzero, OnOneLine, p.mem_iff, p.length_eq, sum_perm p]
  | shear s ws =>
    refine ⟨admissible_shear s, fun h => ?_⟩
    simpa only [List.map_map, Function.comp_def, cofactor_cube, List.map_id_fun'] using
      admissible_shear s (admissible_shear s h)

def inverseWord : List Shear → List Shear
  | [] => []
  | s :: ss => inverseWord ss ++ [s,s]

theorem undo_run (w : List Shear) (v : Wedge) :
    FramePair.run (inverseWord w) (FramePair.run w v) = v := by
  induction w generalizing v with
  | nil => rfl
  | cons s ss ih =>
    simp only [inverseWord, FramePair.run_append, FramePair.run, ih, cofactor_cube]

private theorem single_word {xs ys : List Wedge} (h : WedgeEquiv xs ys) :
    ∃ w, (xs.map (FramePair.run w)).Perm ys := by
  induction h with
  | refl => exact ⟨[], by simp [FramePair.run]⟩
  | perm h => exact ⟨[], by simpa [FramePair.run] using h⟩
  | shear s xs => exact ⟨[s], .refl _⟩
  | symm _ ih =>
    obtain ⟨w,p⟩ := ih
    refine ⟨inverseWord w, ?_⟩
    simpa only [List.map_map, Function.comp_def, undo_run, List.map_id_fun', id_eq] using
      (p.symm.map (FramePair.run (inverseWord w)))
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨u,p⟩ := ih₁
    obtain ⟨v,q⟩ := ih₂
    refine ⟨u ++ v, ?_⟩
    rw [show FramePair.run (u ++ v) = FramePair.run v ∘ FramePair.run u from
      funext (FramePair.run_append u v), ← List.map_map]
    exact (p.map (FramePair.run v)).trans q

private def transposeShear : Shear → Shear
  | .add12 => .add21 | .add13 => .add31 | .add21 => .add12
  | .add23 => .add32 | .add31 => .add13 | .add32 => .add23

private theorem cofactor_double (s : Shear) (v : Wedge) :
    cofactor s v = RowBasis.move (.shear (transposeShear s)) (RowBasis.move (.shear (transposeShear s)) v) := by
  obtain ⟨x,y,z⟩ := v
  cases s <;> revert x y z <;> decide

private theorem apply_cofactor (s : Shear) (m : Matrix) (v : Wedge) :
    apply (onColumns (cofactor s) m) v = cofactor s (apply m v) := by
  let u := RowBasis.Move.shear (transposeShear s)
  have h : onColumns (cofactor s) m = onColumns (RowBasis.move u) (onColumns (RowBasis.move u) m) := by
    simp [onColumns, cofactor_double, u]
  rw [h, RowBasis.apply_move, RowBasis.apply_move, cofactor_double]

theorem apply_run (w : List Shear) (m : Matrix) (v : Wedge) :
    apply (onColumns (FramePair.run w) m) v = FramePair.run w (apply m v) := by
  induction w generalizing m with
  | nil => rfl
  | cons s ss ih =>
    exact (ih (onColumns (cofactor s) m)).trans (congrArg (FramePair.run ss) (apply_cofactor s m v))

theorem apply_identity (v : Wedge) : apply ⟨e1,e2,e3⟩ v = v := by
  obtain ⟨a,b,c⟩ := v
  revert a b c
  decide

private theorem determinant_shear (s : Shear) (m : Matrix) :
    determinant (onColumns (cofactor s) m) = determinant m := by
  cases s <;> simp only [determinant, onColumns, cofactor] <;> grind

theorem determinant_run (w : List Shear) (m : Matrix) :
    determinant (onColumns (FramePair.run w) m) = determinant m := by
  induction w generalizing m with
  | nil => rfl
  | cons s ss ih => exact (ih (onColumns (cofactor s) m)).trans (determinant_shear s m)

private def clearLast (v : Wedge) : List Shear :=
  List.replicate v.x.val .add31 ++ List.replicate v.y.val .add32

private theorem clear_last (v : Wedge) (h : v.z = 1) :
    FramePair.run (clearLast v) v = e3 ∧ FramePair.run (clearLast v) e1 = e1 ∧
    FramePair.run (clearLast v) e2 = e2 := by
  obtain ⟨a,b,c⟩ := v
  revert h a b c
  decide

private theorem frame_independent (m : Matrix) (h : determinant m = 1) :
    m.first ≠ Checks.zeroWedge ∧ m.second ≠ Checks.zeroWedge ∧
      m.second ≠ m.first ∧ m.second ≠ minus m.first := by
  obtain ⟨a,b,c⟩ := m
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro bad <;>
    simp only at bad <;> simp only [determinant, bad, Checks.zeroWedge, minus] at h <;> grind

private theorem normalize_matrix (m : Matrix) (hm : determinant m = 1) :
    ∃ w, ∀ v, FramePair.run w (apply m v) = v := by
  obtain ⟨ha,hb,hd,hn⟩ := frame_independent m hm
  obtain ⟨w,hw₁,hw₂⟩ := FramePair.normalize_pair m.first m.second ha hb hd hn
  let c := FramePair.run w m.third
  have unit : determinant ⟨e1,e2,c⟩ = 1 := by
    simpa only [onColumns, hw₁, hw₂, c] using (determinant_run w m).trans hm
  have cz : c.z = 1 := by
    have d (v : Wedge) : determinant ⟨e1,e2,v⟩ = v.z := by
      obtain ⟨x,y,z⟩ := v
      revert x y z
      decide
    exact (d c).symm.trans unit
  obtain ⟨hc,h₁,h₂⟩ := clear_last c cz
  let ops := w ++ clearLast c
  have idn : onColumns (FramePair.run ops) m = ⟨e1,e2,e3⟩ := by
    simp only [ops, onColumns, FramePair.run_append, hw₁, hw₂, h₁, h₂]
    exact congrArg (Matrix.mk e1 e2) hc
  exact ⟨ops, fun v => (apply_run ops m v).symm.trans ((congrArg (apply · v) idn).trans (apply_identity v))⟩

/-- Every explicit determinant-one matrix acts by a word of elementary shears. -/
theorem matrix_is_word (m : Matrix) (hm : determinant m = 1) :
    ∃ w, ∀ v, apply m v = FramePair.run w v := by
  obtain ⟨w,hw⟩ := normalize_matrix m hm
  exact ⟨inverseWord w, fun v =>
    (undo_run w (apply m v)).symm.trans (congrArg (FramePair.run (inverseWord w)) (hw v))⟩

/-- The geometric relation is exactly one explicit determinant-one linear map
followed by a permutation of the physical sites, at any length. -/
theorem wedge_iff_matrix_orbit (xs ys : List Wedge) :
    WedgeEquiv xs ys ↔ ∃ m : Matrix, determinant m = 1 ∧ (xs.map (apply m)).Perm ys := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := single_word h
    let m := onColumns (FramePair.run w) ⟨e1,e2,e3⟩
    have mat (v : Wedge) : apply m v = FramePair.run w v := by
      rw [show apply m v = _ from apply_run w ⟨e1,e2,e3⟩ v, apply_identity]
    exact ⟨m, (determinant_run w _).trans (by decide), by rwa [funext mat]⟩
  · rintro ⟨m,hm,p⟩
    obtain ⟨w,hw⟩ := normalize_matrix m hm
    have h := FramePair.run_equiv w (xs.map (apply m))
    have maps : (xs.map (apply m)).map (FramePair.run w) = xs := by
      simp only [List.map_map, Function.comp_def, hw, List.map_id_fun', id_eq]
    exact ((maps ▸ h).symm).trans (.perm p)

/-- A direct test using the same SL(3,3) action as the orbit-counting program. -/
theorem physical_iff_matrix_orbit {n : Nat} {xs ys : List Site.Site} (hx : PureAt n xs) :
    RowSpan.PhysicalEquiv xs ys ↔ ∃ m : Matrix, determinant m = 1 ∧
      ((xs.map wedge).map (apply m)).Perm (ys.map wedge) :=
  (physical_iff_wedge hx).trans (wedge_iff_matrix_orbit ..)

end FiveQutritCodes.GeneralPure
