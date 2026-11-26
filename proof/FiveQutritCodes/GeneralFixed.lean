import FiveQutritCodes.FixedSite

/-! Two-check codes left after removing one fixed site, at arbitrary length. -/
namespace FiveQutritCodes.GeneralFixed

open FixedSite

/-- One common nonsingular row change, site permutations and independent
determinant-one transformations of the local columns generate the equivalence. -/
inductive Local : List Block → List Block → Prop
  | nil : Local [] []
  | cons (m g : Block) (hg : det g = 1) {xs ys} (rest : Local xs ys) :
      Local (m :: xs) (mul m g :: ys)

inductive BlockEquiv : List Block → List Block → Prop
  | refl (xs) : BlockEquiv xs xs
  | symm {xs ys} : BlockEquiv xs ys → BlockEquiv ys xs
  | trans {xs ys zs} : BlockEquiv xs ys → BlockEquiv ys zs → BlockEquiv xs zs
  | localOps {xs ys} : Local xs ys → BlockEquiv xs ys
  | perm {xs ys} : xs.Perm ys → BlockEquiv xs ys
  | changeRows (r : Block) (hr : det r ≠ 0) (xs) : BlockEquiv xs (xs.map (mul r))

def flip (x : Trit) : Trit := 2 * x

private theorem twice_flip (x : Trit) : flip (flip x) = x := by
  revert x; decide

private theorem twice_map (xs : List Trit) : (xs.map flip).map flip = xs := by
  simp [List.map_map, Function.comp_def, twice_flip]

/-- The only remaining global choice is to reverse every determinant sign. -/
def SignedPerm (xs ys : List Trit) := xs.Perm ys ∨ (xs.map flip).Perm ys

private theorem signed_symm {xs ys} : SignedPerm xs ys → SignedPerm ys xs := by
  rintro (hp | hp)
  · exact Or.inl hp.symm
  · exact Or.inr (by simpa only [twice_map] using hp.symm.map flip)

private theorem signed_trans {xs ys zs} : SignedPerm xs ys → SignedPerm ys zs → SignedPerm xs zs := by
  rintro (ha | ha) (hb | hb)
  · exact Or.inl (ha.trans hb)
  · exact Or.inr ((ha.map flip).trans hb)
  · exact Or.inr (ha.trans hb)
  · exact Or.inl (by simpa only [twice_map] using (ha.map flip).trans hb)

set_option maxHeartbeats 2000000 in
private theorem det_mul (left right : Block) : det (mul left right) = det left * det right := by
  rcases left with ⟨a,b,c,d⟩
  rcases right with ⟨e,f,g,h⟩
  revert a b c d e f g h
  decide

private theorem local_signs {xs ys} (h : Local xs ys) : xs.map det = ys.map det := by
  induction h with
  | nil => rfl
  | cons m g hg _ ih => simp [det_mul, hg, ih, Fin.mul_one]

private theorem projects {xs ys} (h : BlockEquiv xs ys) : SignedPerm (xs.map det) (ys.map det) := by
  induction h with
  | refl => exact Or.inl (.refl _)
  | symm _ ih => exact signed_symm ih
  | trans _ _ ih jk => exact signed_trans ih jk
  | perm hp => exact Or.inl (hp.map det)
  | localOps hp => rw [local_signs hp]; exact Or.inl (.refl _)
  | changeRows r hr xs =>
    have cases3 : ∀ x : Trit, x ≠ 0 → x = 1 ∨ x = 2 := by decide
    obtain (h1|h2) := cases3 (det r) hr
    · exact Or.inl (by simp [List.map_map, Function.comp_def, det_mul, h1, Fin.one_mul])
    · exact Or.inr (by simp [List.map_map, Function.comp_def, det_mul, h2, flip])

private theorem normal {xs : List Block} (inv : ∀ m ∈ xs, det m ≠ 0) :
    Local xs ((xs.map det).map diagonal) := by
  induction xs with
  | nil => exact .nil
  | cons m ms ih =>
    have hn := normalize_block m (inv _ (by simp))
    simpa only [List.map_cons, hn.2] using
      Local.cons m (localChange m) hn.1 (ih (fun v hv => inv v (by simp [hv])))

private theorem flip_normal (xs : List Trit) :
    BlockEquiv (xs.map diagonal) ((xs.map flip).map diagonal) := by
  have eqn : ∀ x : Trit, mul (diagonal 2) (diagonal x) = diagonal (flip x) := by decide
  simpa [List.map_map, Function.comp_def, eqn] using
    BlockEquiv.changeRows (diagonal 2) (by decide) (xs.map diagonal)

/-- At any length, invertible two-row blocks are equivalent exactly when their
determinants match as multisets, up to exchanging the two signs everywhere. -/
theorem equiv_iff_signedPerm {xs ys : List Block}
    (hx : ∀ m ∈ xs, det m ≠ 0) (hy : ∀ m ∈ ys, det m ≠ 0) :
    BlockEquiv xs ys ↔ SignedPerm (xs.map det) (ys.map det) := by
  refine ⟨projects, fun h => (BlockEquiv.localOps (normal hx)).trans
    (BlockEquiv.trans ?_ (BlockEquiv.localOps (normal hy)).symm)⟩
  rcases h with h | h
  · exact .perm (h.map diagonal)
  · exact (flip_normal _).trans (.perm (h.map diagonal))

def signs (a b : Nat) : List Trit := List.replicate a 1 ++ List.replicate b 2

private theorem count_one (a b : Nat) : (signs a b).count 1 = a := by
  simp [signs, List.count_replicate, show ((2 : Trit) == 1) = false by decide]

private theorem count_two (a b : Nat) : (signs a b).count 2 = b := by
  simp [signs, List.count_replicate, show ((1 : Trit) == 2) = false by decide]

theorem no_zero (a b : Nat) : (0 : Trit) ∉ signs a b := by
  simp [signs, show (0 : Trit) ≠ 1 by decide, show (0 : Trit) ≠ 2 by decide]

private theorem flip_signs (a b : Nat) : ((signs a b).map flip).Perm (signs b a) := by
  simpa [signs, show flip 1 = 2 by decide, show flip 2 = 1 by decide] using
    (List.perm_append_comm (l₁ := List.replicate a (2 : Trit)) (l₂ := List.replicate b 1))

private theorem sort_signs (xs : List Trit) (h : (0 : Trit) ∉ xs) :
    xs.Perm (signs (xs.count 1) (xs.count 2)) := by
  apply List.perm_iff_count.mpr
  intro x
  have tri : ∀ t : Trit, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  rcases tri x with rfl | rfl | rfl
  · rw [List.count_eq_zero.mpr h, List.count_eq_zero.mpr (no_zero _ _)]
  · rw [count_one]
  · rw [count_two]

theorem signed_signs {a b c d : Nat} (hab : b ≤ a) (hcd : d ≤ c) :
    SignedPerm (signs a b) (signs c d) → a = c ∧ b = d := by
  rintro (h | h)
  · exact ⟨by simpa only [count_one] using h.count_eq 1,
           by simpa only [count_two] using h.count_eq 2⟩
  · have hp := (flip_signs a b).symm.trans h
    have h1 : b = c := by simpa only [count_one] using hp.count_eq 1
    have h2 : a = d := by simpa only [count_two] using hp.count_eq 2
    omega

/-- In two rows, their symplectic pairing is the sum of all block determinants. -/
def commutator : List Trit → Trit
  | [] => 0
  | x :: xs => x + commutator xs

theorem commutator_counts (xs : List Trit) (h : (0 : Trit) ∉ xs) :
    (commutator xs).val = (xs.count 1 + 2 * xs.count 2) % 3 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx : x ≠ 0 := fun he => h (by simp [he])
    have rest := ih (fun he => h (by simp [he]))
    have tri : ∀ t : Trit, t ≠ 0 → t = 1 ∨ t = 2 := by decide
    rcases tri x hx with rfl | rfl
    · simp only [commutator, Fin.val_add, rest, List.count_cons,
        show ((1 : Trit) == 1) = true by decide, show ((1 : Trit) == 2) = false by decide,
        if_true, Bool.false_eq_true, if_false, Nat.add_zero, show (1 : Trit).val = 1 by decide]
      omega
    · simp only [commutator, Fin.val_add, rest, List.count_cons,
        show ((2 : Trit) == 1) = false by decide, show ((2 : Trit) == 2) = true by decide,
        Bool.false_eq_true, if_false, if_true, Nat.add_zero, show (2 : Trit).val = 2 by decide]
      omega

/-- A sign pattern is determined by its minority multiplicity, which must make
the determinant sum vanish in the field of three elements. -/
def Minority (n : Nat) := {b : Nat // 2 * b ≤ n ∧ (n + b) % 3 = 0}

def signClassCount (n : Nat) := n / 6 + if n % 6 = 1 then 0 else 1

/-- The possible minorities are an arithmetic progression with step three. -/
def minorityAt (n : Nat) (i : Fin (signClassCount n)) : Minority n :=
  ⟨3 * i.val + (2*n) % 3, by
    have hi := i.isLt
    unfold signClassCount at hi
    split at hi <;> constructor <;> omega⟩

theorem minorityAt_bijective (n : Nat) :
    Function.Injective (minorityAt n) ∧ Function.Surjective (minorityAt n) := by
  constructor
  · intro i j he
    have eqn := congrArg Subtype.val he
    change 3*i.val + (2*n)%3 = 3*j.val + (2*n)%3 at eqn
    exact Fin.ext (by omega)
  · rintro ⟨b, hb, hz⟩
    have hi : b / 3 < signClassCount n := by
      unfold signClassCount
      split <;> omega
    refine ⟨⟨b / 3, hi⟩, Subtype.ext ?_⟩
    change 3*(b/3) + (2*n)%3 = b
    omega

/-- Invertible blocks for two commuting checks on exactly n sites. -/
def Valid (n : Nat) (xs : List Block) : Prop :=
  xs.length = n ∧ (∀ m ∈ xs, det m ≠ 0) ∧ commutator (xs.map det) = 0

def representative {n : Nat} (b : Minority n) : List Block :=
  (signs (n - b.val) b.val).map diagonal

theorem rep_signs {n} (b : Minority n) :
    (representative b).map det = signs (n - b.val) b.val := by
  have td : ∀ x : Trit, det (diagonal x) = x := by decide
  simp [representative, List.map_map, Function.comp_def, td]

theorem representative_valid {n} (b : Minority n) : Valid n (representative b) := by
  obtain ⟨hsize, hz⟩ := b.property
  have hn := no_zero (n-b.val) b.val
  constructor
  · simp [representative, signs]; omega
  constructor
  · intro m hm he
    apply hn
    rw [← rep_signs b]
    exact List.mem_map.mpr ⟨m, hm, he⟩
  · apply Fin.ext
    rw [rep_signs, commutator_counts _ hn, count_one, count_two]
    change (n - b.val + 2 * b.val) % 3 = 0
    omega

theorem choose_minority {xs : List Trit} (h : (0 : Trit) ∉ xs)
    (hz : commutator xs = 0) :
    ∃ b : Minority xs.length, SignedPerm xs (signs (xs.length - b.val) b.val) := by
  have sorted := sort_signs xs h
  have hsize : xs.length = xs.count 1 + xs.count 2 := by
    simpa [signs] using sorted.length_eq
  have hzero := commutator_counts xs h
  rw [hz] at hzero
  change 0 = (xs.count 1 + 2 * xs.count 2) % 3 at hzero
  by_cases order : xs.count 2 ≤ xs.count 1
  · refine ⟨⟨xs.count 2, by constructor <;> omega⟩, Or.inl ?_⟩
    simpa [show xs.length - xs.count 2 = xs.count 1 by omega] using sorted
  · refine ⟨⟨xs.count 1, by constructor <;> omega⟩, Or.inr ?_⟩
    simpa [show xs.length - xs.count 1 = xs.count 2 by omega] using
      (sorted.map flip).trans (flip_signs _ _)

theorem representative_covers {n : Nat} {xs : List Block} (h : Valid n xs) :
    ∃ b : Minority n, BlockEquiv xs (representative b) := by
  obtain ⟨hlen, hinv, hz⟩ := h
  have hn : (0 : Trit) ∉ xs.map det := by
    rintro hzero
    obtain ⟨m, hm, he⟩ := List.mem_map.mp hzero
    exact hinv m hm he
  have sort := choose_minority hn hz
  rw [List.length_map, hlen] at sort
  obtain ⟨b, hb⟩ := sort
  refine ⟨b, (equiv_iff_signedPerm hinv (representative_valid b).2.1).mpr ?_⟩
  rwa [rep_signs]

theorem representative_distinct {n : Nat} {a b : Minority n}
    (h : BlockEquiv (representative a) (representative b)) : a = b := by
  have hp := projects h
  rw [rep_signs, rep_signs] at hp
  have ha := a.property.1
  have hb := b.property.1
  exact Subtype.ext (signed_signs (by omega) (by omega) hp).2

def blockSetoid (n : Nat) : Setoid {xs : List Block // Valid n xs} where
  r x y := BlockEquiv x.val y.val
  iseqv := ⟨fun _ => .refl _, .symm, .trans⟩

abbrev BlockClass (n : Nat) := Quotient (blockSetoid n)

def classAt (n : Nat) (i : Fin (signClassCount n)) : BlockClass n :=
  Quotient.mk _ ⟨representative (minorityAt n i), representative_valid _⟩

/-- Exact closed count at every length for the remaining invertible two-row
blocks modulo changes of rows, local Clifford operations, and permutations. -/
theorem exactly_signClassCount (n : Nat) :
    Function.Injective (classAt n) ∧ Function.Surjective (classAt n) := by
  constructor
  · intro i j h
    exact (minorityAt_bijective n).1 (representative_distinct (Quotient.exact h))
  · intro c
    induction c using Quotient.inductionOn with
    | _ xs =>
      obtain ⟨b, hb⟩ := representative_covers xs.property
      obtain ⟨i, hi⟩ := (minorityAt_bijective n).2 b
      exact ⟨i, Quotient.sound (hi ▸ hb.symm)⟩

end FiveQutritCodes.GeneralFixed
