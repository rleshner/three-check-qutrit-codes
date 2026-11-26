import FiveQutritCodes.Model

namespace FiveQutritCodes.Model

open Site FixedSite Checks Equivalence

theorem sum_perm {a b : List Wedge} (h : a.Perm b) : wedgeSum a = wedgeSum b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [wedgeSum, ih]
  | swap => simp only [wedgeSum, Checks.add, Wedge.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem correct_perm {xs ys : List Site.Site} (h : xs.Perm ys) (hc : CorrectsOne xs) :
    CorrectsOne ys := by
  rintro pre m post rfl p hp
  have hm : m ∈ xs := h.mem_iff.mpr List.mem_append_cons_self
  obtain ⟨left, right, eq⟩ := List.mem_iff_append.mp hm
  obtain ⟨u, hl, hu, hr⟩ := hc left m right eq p hp
  subst xs
  have rest := List.Perm.cons_inv (List.perm_middle.symm.trans (h.trans List.perm_middle))
  have hz (t) (ht : t ∈ pre ++ post) : combine u t = (0,0) := by
    have := List.mem_append.mp (rest.mem_iff.mpr ht)
    exact this.elim (List.map_eq_map_iff.mp hl t) (List.map_eq_map_iff.mp hr t)
  exact ⟨u, List.map_eq_map_iff.mpr (fun t ht => hz t (List.mem_append_left _ ht)),
    hu, List.map_eq_map_iff.mpr (fun t ht => hz t (List.mem_append_right _ ht))⟩

theorem eligible_perm {n : Nat} {xs ys} (h : List.Perm xs ys) : EligibleAt n xs ↔ EligibleAt n ys := by
  have hc : PairwiseCommuting xs ↔ PairwiseCommuting ys := by
    rw [pairwise_commuting_iff_wedge_sum_zero, pairwise_commuting_iff_wedge_sum_zero, sum_perm (h.map wedge)]
  have hi : Independent xs ↔ Independent ys := by simp only [Independent, h.mem_iff]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨h.length_eq ▸ a, hc.mp b, hi.mp c, correct_perm h d⟩,
    fun ⟨a,b,c,d⟩ => ⟨h.length_eq.symm ▸ a, hc.mpr b, hi.mpr c, correct_perm h.symm d⟩⟩

def inv (g : Block) : Block := ⟨g.d, 0-g.b, 0-g.c, g.a⟩
private theorem inv_unit (g : Block) (h : det g = 1) : det (inv g) = 1 := by
  simp [det, inv] at *; grind
theorem undo (r : Row) (g : Block) (h : det g = 1) : actRow (actRow r g) (inv g) = r := by
  rcases r with ⟨a,b⟩
  apply Prod.ext <;> simp [det, inv, actRow] at * <;> grind
private theorem redo (r : Row) (g : Block) (h : det g = 1) : actRow (actRow r (inv g)) g = r := by
  rcases r with ⟨a,b⟩
  apply Prod.ext <;> simp [det, inv, actRow] at * <;> grind

private theorem undo_site (s : Site.Site) (g : Block) (h : det g = 1) : act (act s g) (inv g) = s := by
  cases s; simp [act, undo _ g h]

theorem changes_symm {xs ys} (h : LocalChanges xs ys) : LocalChanges ys xs := by
  induction h with
  | nil => exact .nil
  | cons m g unit _ ih => simpa only [undo_site _ _ unit] using LocalChanges.cons (act m g) (inv g) (inv_unit _ unit) ih

theorem combine_act (u : Wedge) (m : Site.Site) (g : Block) :
    combine u (act m g) = actRow (combine u m) g := by
  apply Prod.ext <;> simp [combine, act, actRow] <;> grind

private theorem pairing_act (a b : Row) (g : Block) (unit : det g = 1) :
    localPairing (actRow a g) (actRow b g) = localPairing a b := by
  exact congrArg Wedge.z (wedge_invariant ⟨a,b,(0,0)⟩ g unit)

theorem syndrome_act (s : Site.Site) (p : Row) (g : Block) (unit : det g = 1) :
    syndrome (act s g) (actRow p g) = syndrome s p := by
  simp [syndrome, act, pairing_act _ _ _ unit]

theorem zero_act (g : Block) : actRow (0,0) g = (0,0) := by apply Prod.ext <;> simp [actRow] <;> grind

private theorem zeros_map {xs ys} (h : LocalChanges xs ys) (u : Wedge)
    (hz : ∀ m ∈ xs, combine u m = (0,0)) : ∀ m ∈ ys, combine u m = (0,0) := by
  induction h with
  | nil => simp
  | cons m g hg tail ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [combine_act, hz m List.mem_cons_self, zero_act]
    · exact ih (fun v hv => hz v (List.mem_cons_of_mem _ hv)) t ht

private theorem split_local {xs ys} (h : LocalChanges xs ys) (pre : List Site.Site) (m : Site.Site) (post : List Site.Site)
    (split : ys = pre ++ m :: post) :
    ∃ pre' m' post' g, xs = pre' ++ m' :: post' ∧ LocalChanges pre' pre ∧
      det g = 1 ∧ act m' g = m ∧ LocalChanges post' post := by
  induction pre generalizing xs ys with
  | nil =>
    subst ys; cases h with
    | cons t g hg tl => exact ⟨[], t, _, g, rfl, .nil, hg, rfl, tl⟩
  | cons q pre ih =>
    subst ys; cases h with
    | cons t g hg ht =>
      obtain ⟨l, v, r, k, eq, ll, hk, heq, rr⟩ := ih ht rfl
      exact ⟨t :: l, v, r, k, congrArg (t :: ·) eq, .cons t g hg ll, hk, heq, rr⟩

private theorem correct_local {xs ys} (h : LocalChanges xs ys) (hc : CorrectsOne xs) : CorrectsOne ys := by
  intro pre m post eq p hp
  obtain ⟨l, t, r, g, he, hl, hg, rfl, hr⟩ := split_local h pre m post eq
  let q := actRow p (inv g)
  have hq : actRow q g = p := redo p g hg
  have hsy : syndrome t q = Checks.zeroWedge := (syndrome_act t q g hg).symm.trans (hq ▸ hp)
  obtain ⟨u, h₁, hu, h₂⟩ := hc l t r he q hsy
  exact ⟨u, List.map_eq_map_iff.mpr (zeros_map hl u (List.map_eq_map_iff.mp h₁)), by rw [combine_act, hu, hq],
    List.map_eq_map_iff.mpr (zeros_map hr u (List.map_eq_map_iff.mp h₂))⟩

private theorem length_local {xs ys} (h : LocalChanges xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp only [List.length_cons, ih]

theorem eligible_local {n : Nat} {xs ys} (h : LocalChanges xs ys) : EligibleAt n xs ↔ EligibleAt n ys := by
  have hf {as bs} (l : LocalChanges as bs) : EligibleAt n as → EligibleAt n bs := by
    rintro ⟨hn, hc, hi, hd⟩
    refine ⟨(length_local l).symm.trans hn, ?_, ?_, correct_local l hd⟩
    · apply (pairwise_commuting_iff_wedge_sum_zero _).mpr
      rw [← localChanges_wedges l]
      exact (pairwise_commuting_iff_wedge_sum_zero _).mp hc
    · rintro ⟨u, hu, hv⟩
      exact hi ⟨u, hu, zeros_map (changes_symm l) u hv⟩
  exact ⟨hf h, hf (changes_symm h)⟩

end FiveQutritCodes.Model
