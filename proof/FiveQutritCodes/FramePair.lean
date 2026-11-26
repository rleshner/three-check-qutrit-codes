import FiveQutritCodes.RowBasis

/-! Every ordered pair of independent wedge vectors can be moved to the first
two coordinate vectors by determinant-one shears. -/
namespace FiveQutritCodes.FramePair

open Site Equivalence

def run : List Shear → Wedge → Wedge
  | [], v => v
  | s :: ss, v => run ss (cofactor s v)

theorem run_append (a b : List Shear) (v : Wedge) :
    run (a ++ b) v = run b (run a v) := by
  induction a generalizing v with
  | nil => rfl
  | cons h t ih => exact ih _

theorem run_equiv (ss : List Shear) (ws : List Wedge) :
    WedgeEquiv ws (ws.map (run ss)) := by
  induction ss generalizing ws with
  | nil => simpa [run] using WedgeEquiv.refl ws
  | cons h t ih => exact (WedgeEquiv.shear h ws).trans (by simpa [List.map_map] using ih (ws.map (cofactor h)))

/-- Cofactor s subtracts one coordinate from another, so one or two operations
clear an entry of one or two when the pivot is one. -/
private def clear (s : Shear) (v : FixedSite.Trit) : List Shear := List.replicate v.val s

/-- Signed quarter-turn squared negates the two selected coordinates. -/
private def flipPair (i j : Shear) : List Shear :=
  let turn := [i,j,j,i]
  turn ++ turn

def firstWord (v : Wedge) : List Shear :=
  let pivot := if v.x != 0 then [] else if v.y != 0 then [.add21] else [.add31]
  let sign := if (run pivot v).x == 2 then flipPair .add21 .add12 else []
  let w := pivot ++ sign
  let u := run w v
  w ++ clear .add12 u.y ++ clear .add13 u.z

def secondWord (v : Wedge) : List Shear :=
  let pivot := if v.y != 0 then [] else [.add32]
  let sign := if (run pivot v).y == 2 then flipPair .add32 .add23 else []
  let w := pivot ++ sign
  let u := run w v
  w ++ clear .add21 u.x ++ clear .add23 u.z

private theorem first_scaled (v : Wedge) (h : v ≠ zeroWedge) : run (firstWord v) v = RowBasis.e1 := by
  obtain ⟨x,y,z⟩ := v
  revert h x y z
  decide

private theorem second_scaled (v : Wedge) (h : v.y ≠ 0 ∨ v.z ≠ 0) :
    run (secondWord v) v = RowBasis.e2 ∧ run (secondWord v) RowBasis.e1 = RowBasis.e1 := by
  obtain ⟨x,y,z⟩ := v
  revert h x y z
  decide

private theorem second_off_axis (a b : Wedge) (ha : a ≠ zeroWedge) (hb : b ≠ zeroWedge)
    (hne : b ≠ a) (hneg : b ≠ minus a) :
    (run (firstWord a) b).y ≠ 0 ∨ (run (firstWord a) b).z ≠ 0 := by
  obtain ⟨x,y,z⟩ := a
  obtain ⟨p,q,r⟩ := b
  revert ha hb hne hneg x y z p q r
  decide

theorem normalize_pair (a b : Wedge) (ha : a ≠ zeroWedge) (hb : b ≠ zeroWedge)
    (hne : b ≠ a) (hneg : b ≠ minus a) :
    ∃ w, run w a = RowBasis.e1 ∧ run w b = RowBasis.e2 := by
  let w := firstWord a
  have h₁ := first_scaled a ha
  have h₂ := second_scaled (run w b) (second_off_axis a b ha hb hne hneg)
  exact ⟨w ++ secondWord (run w b), by rw [run_append, show run w a = _ from h₁, h₂.2],
    by rw [run_append, h₂.1]⟩

end FiveQutritCodes.FramePair
