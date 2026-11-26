import FiveQutritCodes.Cover
import FiveQutritCodes.Distinct
import FiveQutritCodes.Model

namespace FiveQutritCodes.PureClassification

open Site FixedSite Checks Model Pure Shared Equivalence

theorem rep_wedges (i : Fin 7) : (pureRep i).map wedge = wedgeRep i := by
  exact (by decide : ∀ j : Fin 7, (pureRep j).map wedge = wedgeRep j) i

theorem rep_admissible (i : Fin 7) : Admissible (wedgeRep i) := by
  have table : ∀ j : Fin 7, let ws := wedgeRep j;
    ws.length = 5 ∧ wedgeSum ws = Checks.zeroWedge ∧ (∀ w ∈ ws, w ≠ Checks.zeroWedge) ∧
    ∀ x y z : Trit, let u : Wedge := ⟨x,y,z⟩;
      u ≠ Checks.zeroWedge → ¬ (∀ w ∈ ws, u = w ∨ u = minus w) := by decide
  obtain ⟨hn, hs, hnon, hrel⟩ := table i
  exact ⟨hn, hs, hnon, fun ⟨u, hu, h⟩ => hrel u.x u.y u.z hu h⟩

theorem pure_eligible {ms} (h : PureMatrix ms) : Eligible ms := by
  obtain ⟨hn,hc,hs,hi⟩ := h
  refine ⟨hn,hc,hi,?_⟩
  rintro pre m post rfl p hp
  have hz := hs m List.mem_append_cons_self p hp
  have zero (s : Site.Site) : combine Checks.zeroWedge s = (0,0) := by
    apply Prod.ext <;> simp [combine, Checks.zeroWedge] <;> grind
  exact ⟨Checks.zeroWedge, List.map_eq_map_iff.mpr (fun t _ => zero t),
    (zero m).trans hz.symm, List.map_eq_map_iff.mpr (fun t _ => zero t)⟩

theorem rep_eligible (i : Fin 7) : Eligible (pureRep i) :=
  pure_eligible ((matrix_iff_admissible _).mpr (rep_wedges i ▸ rep_admissible i))

theorem rep_nonzero (i : Fin 7) : Nonzero ((pureRep i).map wedge) := by
  rw [rep_wedges]
  exact (rep_admissible i).2.2.1

theorem coverage {ms} (he : Eligible ms) (hn : ∀ m ∈ ms, wedge m ≠ Checks.zeroWedge) :
    ∃ i : Fin 7, CodeEquiv ms (pureRep i) := by
  have hp : PureMatrix ms := ⟨he.1, he.2.1, (no_commuting_single_site_iff _).mpr hn, he.2.2.1⟩
  obtain ⟨i, hi⟩ := Cover.covers ((matrix_iff_admissible _).mp hp)
  have hs := ((matrix_iff_admissible _).mp hp).2.2.1
  exact ⟨i, (pure_equiv_iff hs).mpr (by rwa [rep_wedges])⟩

theorem distinct (i j : Fin 7) (h : CodeEquiv (pureRep i) (pureRep j)) : i = j := by
  have t := project_equiv h
  rw [rep_wedges,rep_wedges] at t
  exact Distinct.representatives_distinct i j t

end FiveQutritCodes.PureClassification
