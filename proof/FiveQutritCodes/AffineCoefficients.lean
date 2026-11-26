import FiveQutritCodes.GeneralFixed

/-! Coefficient evaluation of the affine cycle-index formula. The frequencies
below are the input from the exhaustive affine-group enumeration. -/
namespace FiveQutritCodes.AffineCoefficients

abbrev CycleType := List (Nat × Nat)

/-- Each pair within a cycle type is (cycle length, number of such cycles). -/
def frequencies : List (Nat × CycleType) :=
  [(1, [(1,27)]),             (312, [(1,9),(3,6)]),
   (1053, [(1,3),(2,12)]),    (5616, [(1,3),(3,8)]),
   (6318, [(1,3),(4,6)]),     (2522, [(3,9)]),
   (8424, [(1,3),(2,3),(6,3)]), (37908, [(1,1),(2,1),(8,3)]),
   (18954, [(3,1),(6,4)]),    (46656, [(1,1),(13,2)]),
   (11232, [(9,3)]),          (12636, [(3,1),(12,2)])]

/-- For the factor 1/(1-t^d), the new coefficient at n is the old one
plus the new coefficient at n-d. Indices below zero contribute zero. -/
private def geometric (window : List Nat) : List Nat → List Nat
  | [] => []
  | c :: tail =>
    let next := c + window.headD 0
    next :: geometric (window.tail ++ [next]) tail

private def coefficients (cycles : CycleType) (limit : Nat) :=
  let one := 1 :: List.replicate limit 0
  cycles.foldl (fun acc pair => (List.replicate pair.2 pair.1).foldl
    (fun a degree => geometric (List.replicate degree 0) a) acc) one

private def fixedTotal (limit : Nat) : List Nat :=
  frequencies.foldl (fun acc entry =>
    List.zipWith (fun total fixed => total + entry.1 * fixed) acc (coefficients entry.2 limit))
    (List.replicate (limit+1) 0)

/-- Return the pure and fixed-site coefficients for n = 4 through limit. -/
def table (limit : Nat) : List (Nat × Nat) :=
  let sums := fixedTotal limit
  (List.range (limit-3)).map fun i =>
    let n := i+4
    let zeroSum := (sums[n]?.getD 0 - sums[n-1]?.getD 0) / 151632
    (zeroSum - GeneralFixed.signClassCount n, GeneralFixed.signClassCount (n-1))

theorem cycle_sizes :
    frequencies.all (fun e => (e.2.map (fun (d,k) => d*k)).sum == 27) = true ∧
    (frequencies.map Prod.fst).sum = 151632 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Kernel evaluation of the explicit formula from the twelve given cycle types. -/
theorem through_twelve : table 12 =
    [(3,1),(7,1),(21,1),(49,2),(151,1),(456,2),(1417,2),(4312,2),(12886,2)] := by decide +kernel

end FiveQutritCodes.AffineCoefficients
