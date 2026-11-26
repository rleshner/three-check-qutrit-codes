import FiveQutritCodes.GeneralClassification
import FiveQutritCodes.PureMultiplicity

/-! The physical class count for three stabilizer checks at any length n ≥ 4. -/
namespace FiveQutritCodes.GeneralCount

open Burnside GeneralClassification TernaryOrbits

def finiteIndices (k : Nat) : Enumeration (Fin k) where
  elems := List.finRange k
  complete x := List.mem_ofFn.mpr ⟨x,rfl⟩
  nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    have vals := congrArg Fin.val eq
    simp only [List.getElem_finRange] at vals
    exact (Nat.ne_of_lt lt) vals

def disjoint (a : Enumeration α) (b : Enumeration β) : Enumeration (Sum α β) where
  elems := a.elems.map Sum.inl ++ b.elems.map Sum.inr
  nodup := by
    apply List.nodup_append.mpr
    refine ⟨a.nodup.map _ (fun _ _ ne h => ne (Sum.inl.inj h)),
      b.nodup.map _ (fun _ _ ne h => ne (Sum.inr.inj h)), ?_⟩
    rintro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp
  complete x := by
    cases x with
    | inl v => exact List.mem_append_left _ (List.mem_map_of_mem (a.complete v))
    | inr v => exact List.mem_append_right _ (List.mem_map_of_mem (b.complete v))

/-- A complete, duplicate-free enumeration of the physical equivalence classes. -/
noncomputable def physicalClasses {n : Nat} (hn : 4 ≤ n) : Enumeration (CodeClass n) :=
  (disjoint (PureMultiplicity.normalEnumeration n) (finiteIndices (GeneralFixed.signClassCount (n-1)))).map
    (classOf hn) (fun _ _ h => (classification_bijective hn).1 h) (classification_bijective hn).2

/-- Every length uses the same 5,616 transformations. Each summand counts the
admissible normal multisets fixed by that matrix; the last term counts fixed-site codes. -/
theorem all_length_count {n : Nat} (hn : 4 ≤ n) :
    (physicalClasses hn).elems.length =
      (group.elems.map (fun g => fixedMultiplicityCount (action.act g) (PureMultiplicity.points n))).sum /
        5616 + GeneralFixed.signClassCount (n-1) := by
  simp only [physicalClasses, Enumeration.map, disjoint, finiteIndices, List.length_map,
    List.length_append, List.length_finRange, PureMultiplicity.normal_class_count]

end FiveQutritCodes.GeneralCount
