import FiveQutritCodes.Distance
import FiveQutritCodes.Classification

/-! The minimum Pauli weight in the centralizer outside the stabilizer. -/
namespace FiveQutritCodes.MinimumDistance

open Site Checks Model Distance

def NontrivialLogical (ps : List Labeled) : Prop :=
  fullSyndrome ps = Checks.zeroWedge ∧ ¬ ∃ u, Matches u ps

def HasDistance (ms : List Site.Site) (d : Nat) : Prop :=
  (∃ ps : List Labeled, ps.map Prod.fst = ms ∧ NontrivialLogical ps ∧ weight ps = d) ∧
  ∀ ps : List Labeled, ps.map Prod.fst = ms → NontrivialLogical ps → d ≤ weight ps

private theorem zero_form (ps : List Labeled) (hz : weight ps = 0) :
    ps = identityLabels (ps.map Prod.fst) := by
  induction ps with
  | nil => rfl
  | cons t ps ih =>
    rcases t with ⟨m,p⟩
    by_cases h : p = (0,0)
    · subst p
      simp [weight] at hz
      exact congrArg ((m,(0,0)) :: ·) (ih hz)
    · simp [weight,h] at hz

private theorem one_form (ps : List Labeled) (hw : weight ps = 1) :
    ∃ before m p after, ps = identityLabels before ++ (m,p) :: identityLabels after := by
  induction ps with
  | nil => contradiction
  | cons t ps ih =>
    rcases t with ⟨m,p⟩
    by_cases h : p = (0,0)
    · subst p
      simp [weight] at hw
      obtain ⟨l,x,q,r,hr⟩ := ih hw
      exact ⟨m::l,x,q,r,congrArg ((m,(0,0)) :: ·) hr⟩
    · have hz : weight ps = 0 := by
        simp only [weight, if_neg h] at hw; omega
      exact ⟨[],m,p,ps.map Prod.fst,congrArg ((m,p) :: ·) (zero_form ps hz)⟩

private theorem matches_id (u : Wedge) (ms : List Site.Site) :
    Matches u (identityLabels ms) ↔ ms.map (combine u) = ms.map (fun _ => (0,0)) := by
  simp [Matches, identityLabels]

theorem minimum_ge_two {ms : List Site.Site} (corrects : CorrectsOne ms)
    (ps : List Labeled) (hm : ps.map Prod.fst = ms) (logical : NontrivialLogical ps) :
    2 ≤ weight ps := by
  apply Classical.byContradiction
  intro small
  have hw : weight ps = 0 ∨ weight ps = 1 := by omega
  apply logical.2
  rcases hw with hz | ho
  · refine ⟨Checks.zeroWedge, ?_⟩
    rw [zero_form ps hz, matches_id]
    apply List.map_congr_left
    intro s _
    apply Prod.ext <;> simp [combine, Checks.zeroWedge] <;> grind
  · obtain ⟨l,m,p,r,eq⟩ := one_form ps ho
    subst ps
    have site_projection (ss : List Site.Site) : (identityLabels ss).map Prod.fst = ss := by
      simp [identityLabels, List.map_map, Function.comp_def]
    have split : ms = l ++ m :: r := by simpa only [List.map_append, List.map_cons, site_projection] using hm.symm
    have hsy := (single_site_full_syndrome l r m p).symm.trans logical.1
    obtain ⟨u,hl,hu,hr⟩ := corrects l m r split p hsy
    refine ⟨u,fun t ht => ?_⟩
    rcases List.mem_append.mp ht with ht | ht
    · exact (matches_id u l).mpr hl t ht
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact hu
      · exact (matches_id u r).mpr hr t ht

/-- Every eligible matrix has minimum logical weight exactly two. -/
theorem exactly_two {ms : List Site.Site} (h : Eligible ms) : HasDistance ms 2 := by
  obtain ⟨i, equiv⟩ := Classification.representative_surjective h
  have rep_two : HasWeightTwoLogical (Classification.representative i) :=
    Fin.cases fixed_rep_two pure_rep_two i
  obtain ⟨ps, hm, hw, hs, hn⟩ := (weight_two_invariant equiv).mpr rep_two
  exact ⟨⟨ps, hm, ⟨hs, hn⟩, hw⟩, minimum_ge_two h.2.2.2⟩

private theorem only_one_weight (l r : List Site.Site) (s : Site.Site) (p : Row) :
    weight (identityLabels l ++ (s,p) :: identityLabels r) ≤ 1 := by
  have zeros (xs : List Site.Site) : weight (identityLabels xs) = 0 := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simpa [identityLabels, weight] using ih
  induction l with
  | nil =>
    change (if p = (0,0) then 0 else 1) + weight (identityLabels r) ≤ 1
    rw [zeros r, Nat.add_zero]
    split <;> decide
  | cons a l ih =>
    change 0 + weight (identityLabels l ++ (s,p) :: identityLabels r) ≤ 1
    rwa [Nat.zero_add]

/-- Distance two ensures that every commuting single-site error is a stabilizer. -/
theorem corrects_of_distance_two {ms : List Site.Site} (hd : HasDistance ms 2) : CorrectsOne ms := by
  rintro l m r rfl p hp
  let ps := identityLabels l ++ (m,p) :: identityLabels r
  have proj (xs : List Site.Site) : (identityLabels xs).map Prod.fst = xs := by
    simp [identityLabels,List.map_map,Function.comp_def]
  have es : ps.map Prod.fst = l ++ m :: r := by simp [ps,proj]
  have matchable : ∃ u, Matches u ps := by
    apply Classical.byContradiction
    intro none
    have two := hd.2 ps es ⟨(single_site_full_syndrome l r m p).trans hp, none⟩
    have one : weight ps ≤ 1 := only_one_weight l r m p
    omega
  obtain ⟨u,hu⟩ := matchable
  exact ⟨u, (matches_id u l).mp (fun t ht => hu t (List.mem_append_left _ ht)),
    hu (m,p) List.mem_append_cons_self,
    (matches_id u r).mp (fun t ht => hu t (List.mem_append_right _ (List.mem_cons_of_mem _ ht)))⟩

/-- For a five-site, two-logical-qutrit stabilizer, the one-erasure predicate
and ordinary minimum distance exactly two select the same inputs. -/
theorem eligible_iff_distance_two (ms : List Site.Site) (len : ms.length = 5)
    (comm : PairwiseCommuting ms) (ind : Independent ms) :
    Eligible ms ↔ HasDistance ms 2 :=
  ⟨exactly_two, fun hd => ⟨len, comm, ind, corrects_of_distance_two hd⟩⟩

end FiveQutritCodes.MinimumDistance
