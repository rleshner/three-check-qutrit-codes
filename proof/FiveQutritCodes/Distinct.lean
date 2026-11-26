import FiveQutritCodes.Equivalence
import FiveQutritCodes.Shared

/-! Two elementary incidence counts distinguish the seven pure representatives. -/
namespace FiveQutritCodes.Distinct

open Equivalence Site

private def total (ws : List Wedge) (f : Wedge → Nat) := (ws.map f).sum

private theorem total_perm {xs ys : List Wedge} (h : xs.Perm ys) (f : Wedge → Nat) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [total, List.map_cons, List.sum_cons, Nat.add_left_cancel_iff] using ih
  | swap a b xs => simp [total, Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem total_map (ws : List Wedge) (g : Wedge → Wedge) (f : Wedge → Nat) :
    total (ws.map g) f = total ws (fun w => f (g w)) := by
  simp only [total, List.map_map, Function.comp_def]

/-- Count ordered equal pairs and ordered solutions to u + v = w. An occurrence
may be chosen more than once, with its multiplicity in the original list. -/
def incidence (ws : List Wedge) : Nat × Nat :=
  (total ws fun u => total ws fun v => if u = v then 1 else 0,
   total ws fun u => total ws fun v => total ws fun w => if Checks.add u v = w then 1 else 0)

private theorem incidence_perm {xs ys : List Wedge} (h : xs.Perm ys) :
    incidence xs = incidence ys := by
  simp only [incidence, total_perm h]

private theorem cofactor_cube (s : Shear) (w : Wedge) :
    cofactor s (cofactor s (cofactor s w)) = w := by
  obtain ⟨x,y,z⟩ := w
  cases s <;> revert x y z <;> decide

private theorem cofactor_inj (s : Shear) (u v : Wedge) :
    cofactor s u = cofactor s v ↔ u = v := by
  exact ⟨fun h => (cofactor_cube s u).symm.trans
    ((congrArg (fun w => cofactor s (cofactor s w)) h).trans (cofactor_cube s v)), congrArg _⟩

private theorem cofactor_add (s : Shear) (u v : Wedge) :
    Checks.add (cofactor s u) (cofactor s v) = cofactor s (Checks.add u v) := by
  obtain ⟨a,b,c⟩ := u
  obtain ⟨d,e,f⟩ := v
  cases s <;> revert a b c d e f <;> decide

private theorem incidence_shear (s : Shear) (ws : List Wedge) :
    incidence ws = incidence (ws.map (cofactor s)) := by
  simp only [incidence, total_map, cofactor_add, cofactor_inj]

theorem incidence_invariant {xs ys : List Wedge} (h : WedgeEquiv xs ys) :
    incidence xs = incidence ys := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | perm h => exact incidence_perm h
  | shear s xs => exact incidence_shear s xs

theorem representatives_distinct (i j : Fin 7)
    (h : WedgeEquiv (Shared.wedgeRep i) (Shared.wedgeRep j)) : i = j := by
  have table : ∀ i j : Fin 7, incidence (Shared.wedgeRep i) = incidence (Shared.wedgeRep j) →
    i = j := by decide +kernel
  exact table i j (incidence_invariant h)

end FiveQutritCodes.Distinct
