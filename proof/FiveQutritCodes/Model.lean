import FiveQutritCodes.Pure
import FiveQutritCodes.Equivalence

/-! The phase-free symplectic stabilizer model. A weight-one error that
commutes with all three checks is harmless exactly when it is a check product. -/
namespace FiveQutritCodes.Model

open Site Checks

/-- No nonzero combination of the three generator rows is the zero Pauli label. -/
def Independent (ms : List Site.Site) : Prop :=
  ¬ ∃ u : Wedge, u ≠ Checks.zeroWedge ∧ ∀ m ∈ ms, combine u m = (0,0)

/-- The stabilizer erasure criterion at each physical site. Every commuting Pauli
supported there is a row combination supported there with the very same local label. -/
def CorrectsOne (ms : List Site.Site) : Prop :=
  ∀ pre m post, ms = pre ++ m :: post → ∀ p : Row, syndrome m p = Checks.zeroWedge →
    ∃ u : Wedge, pre.map (combine u) = pre.map (fun _ => (0,0)) ∧
      combine u m = p ∧ post.map (combine u) = post.map (fun _ => (0,0))

/-- Three independent commuting checks that correct each known one-site erasure. -/
def EligibleAt (n : Nat) (ms : List Site.Site) : Prop :=
  ms.length = n ∧ PairwiseCommuting ms ∧ Independent ms ∧ CorrectsOne ms

/-- The original five-site, two-logical-qutrit problem. -/
abbrev Eligible := EligibleAt 5

end FiveQutritCodes.Model
