import FiveQutritCodes.Finite

open FiveQutritCodes.Finite

/-- Independent executable cross-check using all 3×3 determinant-one matrices
and every admissible sorted row, without first choosing a normalized frame. -/
def main : IO UInt32 := do
  let orbits := representatives.map orbit
  let inputs := admissibleRows
  let observed := orbits.flatten.mergeSort
  IO.println s!"Admissible multisets: {inputs.length}"
  IO.println s!"Orbit sizes in representative order: {orbits.map List.length}"
  if observed == inputs then
    IO.println "The seven orbits partition the entire admissible list."
    return 0
  IO.eprintln "Partition check failed."
  return 1
