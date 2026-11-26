import Std

/-! Local normal form for the four active sites after a fixed qutrit is removed.
Coordinates in `Fin 3` use modular arithmetic. -/
namespace FiveQutritCodes.FixedSite

abbrev Trit := Fin 3

/-- The two rows are stabilizer checks and the two columns are local Pauli coordinates. -/
structure Block where
  a : Trit
  b : Trit
  c : Trit
  d : Trit
  deriving DecidableEq, Repr

def det (m : Block) : Trit := m.a * m.d - m.b * m.c

def mul (x y : Block) : Block :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

def diagonal (t : Trit) : Block := ⟨1, 0, 0, t⟩

/-- For an invertible block this is its inverse times diag(1, det m).
Both nonzero field elements are their own inverse. -/
def localChange (m : Block) : Block :=
  ⟨det m * m.d, 0 - m.b, 0 - det m * m.c, m.a⟩

theorem normalize_block (m : Block) (h : det m ≠ 0) :
    det (localChange m) = 1 ∧ mul m (localChange m) = diagonal (det m) := by
  have table : ∀ a b c d : Trit, let m : Block := ⟨a, b, c, d⟩;
      det m ≠ 0 → det (localChange m) = 1 ∧ mul m (localChange m) = diagonal (det m) := by
    decide
  obtain ⟨a, b, c, d⟩ := m
  exact table a b c d h

private theorem det_pattern : ∀ a b c d : Trit,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a + b + c + d = 0 →
    List.Perm [a, b, c, d] [1, 1, 2, 2] := by decide

/-- Four invertible local blocks from two commuting checks have a unique normal
form under independent determinant-one changes of coordinates and a site permutation. -/
theorem four_site_normal_form (a b c d : Block)
    (ha : det a ≠ 0) (hb : det b ≠ 0) (hc : det c ≠ 0) (hd : det d ≠ 0)
    (commute : det a + det b + det c + det d = 0) :
    (∀ m ∈ [a, b, c, d], det (localChange m) = 1) ∧
      List.Perm ([a, b, c, d].map fun m => mul m (localChange m))
        [diagonal 1, diagonal 1, diagonal 2, diagonal 2] := by
  constructor
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> exact (normalize_block _ (by assumption)).1
  · simpa only [List.map_cons, List.map_nil, (normalize_block _ ha).2,
      (normalize_block _ hb).2, (normalize_block _ hc).2, (normalize_block _ hd).2]
      using (det_pattern _ _ _ _ ha hb hc hd commute).map diagonal

end FiveQutritCodes.FixedSite
