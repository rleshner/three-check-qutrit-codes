import FiveQutritCodes.Checks

/-! Correspondence between all pure three-check matrices of length five and the
admissible oriented vectors, before quotienting by permutations and basis changes. -/
namespace FiveQutritCodes.Pure

open Site Checks

/-- Five sites, commuting independent checks, and no nonidentity single-site
Pauli commuting with every check. -/
def PureMatrix (sites : List Site.Site) : Prop :=
  sites.length = 5 ∧ PairwiseCommuting sites ∧
  (∀ m ∈ sites, ∀ p : Row, syndrome m p = zeroWedge → p = (0, 0)) ∧
  ¬ (∃ u : Wedge, u ≠ zeroWedge ∧ ∀ m ∈ sites, combine u m = (0,0))

/-- Five nonzero oriented vectors, summing to zero, with no common line. -/
def Admissible (ws : List Wedge) : Prop :=
  ws.length = 5 ∧ wedgeSum ws = zeroWedge ∧ (∀ w ∈ ws, w ≠ zeroWedge) ∧
  ¬ (∃ u : Wedge, u ≠ zeroWedge ∧ ∀ w ∈ ws, u = w ∨ u = minus w)

theorem matrix_iff_admissible (ms : List Site.Site) :
    PureMatrix ms ↔ Admissible (ms.map wedge) := by
  simp only [PureMatrix, Admissible, List.length_map, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨hlen, hcomm, hsingle, hind⟩
    have hfull := (no_commuting_single_site_iff ms).mp hsingle
    exact ⟨hlen, (pairwise_commuting_iff_wedge_sum_zero _).mp hcomm, hfull,
      fun h => hind ((row_dependence_iff _ hfull).mpr h)⟩
  · rintro ⟨hlen, hsum, hfull, hind⟩
    exact ⟨hlen, (pairwise_commuting_iff_wedge_sum_zero _).mpr hsum,
      (no_commuting_single_site_iff _).mpr hfull,
      fun h => hind ((row_dependence_iff _ hfull).mp h)⟩

private theorem reconstruct (ws : List Wedge) (hw : ∀ w ∈ ws, w ≠ zeroWedge) :
    (ws.map canonical).map wedge = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons]
    rw [wedge_canonical _ (hw _ List.mem_cons_self), ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))]

/-- Every admissible list of wedges gives an actual pure stabilizer matrix. -/
theorem admissible_iff_realizable (ws : List Wedge) :
    Admissible ws ↔ ∃ ms : List Site.Site, PureMatrix ms ∧ ms.map wedge = ws := by
  constructor
  · intro hw
    have eq := reconstruct ws hw.2.2.1
    exact ⟨ws.map canonical, (matrix_iff_admissible _).mpr (eq.symm ▸ hw), eq⟩
  · rintro ⟨ms, hm, rfl⟩
    exact (matrix_iff_admissible _).mp hm

end FiveQutritCodes.Pure
