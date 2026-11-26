import Std

/-!
A wedge vector over the field of three elements is encoded as `9*x + 3*y + z`.
A five-element multiset is encoded by sorting its entries and packing the result
in base 27. The public checks use exact natural-number arithmetic.
-/
namespace FiveQutritCodes.Finite

def x (v : Nat) := v / 9
def y (v : Nat) := v / 3 % 3
def z (v : Nat) := v % 3
def encode (a b c : Nat) := 9 * (a % 3) + 3 * (b % 3) + c % 3
def add (a b : Nat) := encode (x a + x b) (y a + y b) (z a + z b)
def neg (a : Nat) := encode (3 - x a) (3 - y a) (3 - z a)
def dot (a b : Nat) := (x a * x b + y a * y b + z a * z b) % 3

/-- Determinant of the matrix with the three given rows, computed modulo three. -/
def det (a b c : Nat) : Nat :=
  (x a * y b * z c + y a * z b * x c + z a * x b * y c +
    2 * (x a * z b * y c + z a * y b * x c + y a * x b * z c)) % 3

def applyMatrix (a b c v : Nat) := encode (dot a v) (dot b v) (dot c v)
def pack (row : List Nat) := row.foldl (fun acc v => 27 * acc + v) 0

def representatives : List (List Nat) :=
  [[1,1,1,3,6], [1,1,2,3,8], [1,1,3,3,4], [1,1,3,9,25],
   [1,2,3,4,5], [1,2,3,9,24], [1,3,4,9,22]]

private def upFrom (n : Nat) : List Nat :=
  (List.range (27 - n)).map (n + ·)

/-- Sorted nonzero wedges, summing to zero and not all proportional. The last
entry is uniquely determined by the first four. -/
def admissibleRows : List Nat :=
  (upFrom 1).flatMap fun a => (upFrom a).flatMap fun b =>
    (upFrom b).flatMap fun c => (upFrom c).filterMap fun d =>
      let e := neg (add (add a b) (add c d))
      if d ≤ e && [b,c,d,e].any (fun v => v != a && v != neg a) then
        some (pack [a,b,c,d,e])
      else none

def allMatrices : List (Nat × Nat × Nat) :=
  (List.range 27).flatMap fun a => (List.range 27).flatMap fun b =>
    (List.range 27).filterMap fun c =>
      if det a b c == 1 then some (a,b,c) else none

private def dedupSorted [BEq α] : List α → List α
  | [] => []
  | x :: xs => x :: go x xs
where
  go (prev : α) : List α → List α
  | [] => []
  | x :: xs => if x == prev then go prev xs else x :: go x xs

def orbit (rep : List Nat) : List Nat :=
  dedupSorted ((allMatrices.map fun (a,b,c) =>
    pack ((rep.map (applyMatrix a b c)).mergeSort)).mergeSort)

/-! ## Frame-normalized orbit certificate

An ordered pair of independent vectors in a two-dimensional span can be sent to
the first two coordinate vectors, using the complementary direction to fix the
ambient determinant. In a three-dimensional span, choose three independent
vectors and swap two if necessary to get determinant one. Thus the normalized
lists below suffice. The equalities checked in Lean are precisely the two
disjoint partitions of these normalized lists.
-/

private def insertSorted [Ord α] (v : α) : List α → List α
  | [] => [v]
  | a :: as => if compare v a != .gt then v :: a :: as else a :: insertSorted v as

private def sorted [Ord α] (vs : List α) := vs.foldr insertSorted []
private def distinctRows (rows : List (List Nat)) := dedupSorted (sorted rows)

/-- The eight nonzero vectors in the coordinate plane. -/
def planeVectors := (upFrom 1).filter fun v => z v == 0

/-- The signed 2×2 minor in the coordinate plane, modulo 3. -/
def minor (a b : Nat) := (x a * y b + 2 * y a * x b) % 3

/-- Coordinates in an ordered planar frame. Each nonzero scalar in F₃
is its own inverse, accounting for the multiplication by the minor. -/
def planeCoordinates (a b v : Nat) :=
  encode (minor v b * minor a b) (minor a v * minor a b) 0

/-- Cramer's coordinates for a frame of determinant one. -/
def spaceCoordinates (a b c v : Nat) :=
  encode (det v b c) (det a v c) (det a b v)

/-- All distinct sorted encodings obtained by choosing an independent pair
from a planar multiset as the coordinate frame. -/
def planeImages (row : List Nat) : List (List Nat) := distinctRows <|
  row.flatMap fun a => row.filterMap fun b =>
    if minor a b != 0 then some (sorted (row.map (planeCoordinates a b))) else none

/-- All distinct sorted encodings obtained by choosing an ordered triple from
the multiset whose determinant is one. -/
def spaceImages (row : List Nat) : List (List Nat) := distinctRows <|
  row.flatMap fun a => row.flatMap fun b => row.filterMap fun c =>
    if det a b c == 1 then some (sorted (row.map (spaceCoordinates a b c))) else none

/-- All possible normalized planar zero-sum multisets containing e₁ and e₂.
After two further choices the required last vector is determined. -/
def planeInputs : List (List Nat) := distinctRows <|
  planeVectors.flatMap fun c => planeVectors.filterMap fun d =>
    let e := neg (add (add 9 3) (add c d))
    if e != 0 then some (sorted [9,3,c,d,e]) else none

/-- All possible normalized spatial zero-sum multisets containing the standard
basis. After one further choice the required last vector is determined. -/
def spaceInputs : List (List Nat) := distinctRows <|
  (upFrom 1).filterMap fun d =>
    let e := neg (add (add 9 3) (add 1 d))
    if e != 0 then some (sorted [9,3,1,d,e]) else none

/-- Planar representatives live in the x–y plane so that the planar frames
apply directly. Here each entry from the corresponding representative in the
y–z plane is multiplied by 3, cyclically rotating the coordinates. -/
def planeRepresentatives : List (List Nat) :=
  ((representatives.filter fun row => row.all (fun v => x v == 0)).map
    (List.map (3 * ·)))

def spaceRepresentatives : List (List Nat) :=
  representatives.filter fun row => row.any (fun v => x v != 0)

/-- Sorting the concatenation preserves multiplicities between representatives.
Each image list is already deduplicated, as is the independently enumerated
input list. The equality asserts coverage and disjointness simultaneously. -/
theorem plane_partition :
    sorted ((planeRepresentatives.map planeImages).flatten) = planeInputs := by
  decide +kernel

theorem space_partition :
    sorted ((spaceRepresentatives.map spaceImages).flatten) = spaceInputs := by
  decide +kernel

inductive Frame where
  | plane
  | space

def Frame.inputs : Frame → List (List Nat)
  | .plane => planeInputs
  | .space => spaceInputs

def Frame.seeds : Frame → List (List Nat)
  | .plane => planeRepresentatives
  | .space => spaceRepresentatives

def Frame.images : Frame → List Nat → List (List Nat)
  | .plane => planeImages
  | .space => spaceImages

/-- Every admissible normalized multiset is matched by exactly one seed when
all admissible choices of coordinate frame from that seed are tested. -/
theorem unique_normalized_representative (f : Frame) (row : List Nat)
    (h : row ∈ f.inputs) :
    ∃ rep, f.seeds.filter (fun r => (f.images r).contains row) = [rep] := by
  have table : f.inputs.all (fun xs =>
      (f.seeds.filter (fun r => (f.images r).contains xs)).length == 1) = true := by
    cases f <;> decide +kernel
  exact List.length_eq_one_iff.mp (eq_of_beq (List.all_eq_true.mp table row h))

theorem normalized_representative_count :
    planeRepresentatives.length + spaceRepresentatives.length = 7 := rfl

end FiveQutritCodes.Finite
