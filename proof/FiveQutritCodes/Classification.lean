import FiveQutritCodes.PureClassification
import FiveQutritCodes.Impure
import FiveQutritCodes.RowSpan

/-! Exactly eight local-Clifford-and-permutation classes of five-qutrit
stabilizer codes encoding two qutrits and correcting any one known erasure. -/
namespace FiveQutritCodes.Classification

open Site Model Equivalence Shared

/-- Index zero is the fixed-site code. Indices one through seven are the pure codes. -/
def representative : Fin 8 → List Site.Site := Fin.cases Impure.fixedRep pureRep

theorem representative_valid (i : Fin 8) : Eligible (representative i) := by
  refine Fin.cases Impure.fixed_valid (fun j => PureClassification.rep_eligible j) i

private theorem fixed_not_pure (i : Fin 7) : ¬ CodeEquiv Impure.fixedRep (pureRep i) := by
  intro h
  have hn := (preserves_nonzero (project_equiv h)).mpr (PureClassification.rep_nonzero i)
  exact hn (wedge Impure.marker) (by simp [Impure.fixedRep]) rfl

theorem representative_injective {i j : Fin 8}
    (h : CodeEquiv (representative i) (representative j)) : i = j := by
  revert h
  induction i using Fin.cases <;> induction j using Fin.cases
  · intro _; rfl
  · intro hb; exact (fixed_not_pure _ hb).elim
  · intro hb; exact (fixed_not_pure _ hb.symm).elim
  · intro hb; exact congrArg Fin.succ (PureClassification.distinct _ _ hb)

theorem representative_surjective {ms} (h : Eligible ms) :
    ∃ i : Fin 8, CodeEquiv ms (representative i) := by
  classical
  by_cases impure : ∃ m ∈ ms, wedge m = Checks.zeroWedge
  · exact ⟨0, Impure.impure_to_fixed h impure⟩
  · obtain ⟨j,hj⟩ := PureClassification.coverage h (fun m hm eq => impure ⟨m,hm,eq⟩)
    exact ⟨j.succ,hj⟩

/-- Every eligible input is equivalent to exactly one of the eight explicit codes. -/
theorem unique_representative {ms} (h : Eligible ms) :
    ∃ i : Fin 8, RowSpan.PhysicalEquiv ms (representative i) ∧
      ∀ j : Fin 8, RowSpan.PhysicalEquiv ms (representative j) → j = i := by
  obtain ⟨i, hi⟩ := representative_surjective h
  exact ⟨i, RowSpan.physical_of_code hi, fun _ hj =>
    representative_injective (((RowSpan.physical_iff h).mp hj).symm.trans hi)⟩

/-- Valid stabilizer matrices modulo change of check basis, independent
single-site symplectic transformations, and permutations of sites. -/
def codeSetoid : Setoid {ms : List Site.Site // Eligible ms} where
  r x y := RowSpan.PhysicalEquiv x.val y.val
  iseqv := ⟨fun _ => .refl _, fun h => h.symm, fun h k => h.trans k⟩

abbrev CodeClass := Quotient codeSetoid

def classOf (i : Fin 8) : CodeClass :=
  Quotient.mk codeSetoid ⟨representative i, representative_valid i⟩

/-- A bijection from the eight-element type to the full quotient of eligible codes. -/
theorem exactly_eight : Function.Injective classOf ∧ Function.Surjective classOf := by
  constructor
  · intro i j h
    exact representative_injective ((RowSpan.physical_iff (representative_valid i)).mp (Quotient.exact h))
  · intro q
    induction q using Quotient.inductionOn with
    | _ m =>
      obtain ⟨i,hi⟩ := representative_surjective m.property
      exact ⟨i, Quotient.sound (RowSpan.physical_of_code hi.symm)⟩

end FiveQutritCodes.Classification
