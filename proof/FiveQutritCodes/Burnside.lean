import Std

/-! Burnside's lemma for a finite group action. The fixed-point incidence
bijection sends a pair `(g, x)` to `(g * tₓ, orbit(x))`, where `tₓ` sends
the chosen representative of the orbit to `x`. -/
namespace FiveQutritCodes.Burnside

/-- A group and a left action, given by their operations and usual laws. -/
structure Action (G X : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  act : G → X → X
  assoc (a b c) : mul (mul a b) c = mul a (mul b c)
  right_one (a) : mul a one = a
  left_inv (a) : mul (inv a) a = one
  right_inv (a) : mul a (inv a) = one
  act_one (x) : act one x = x
  act_mul (g h x) : act (mul g h) x = act g (act h x)

/-- An explicit duplicate-free enumeration of a finite type. -/
structure Enumeration (α : Type) where
  elems : List α
  nodup : elems.Nodup
  complete (x) : x ∈ elems

namespace Action

variable (A : Action G X)

/-- Two points lie in the same orbit when a group element takes one to the other. -/
def orbits : Setoid X where
  r x y := ∃ g, A.act g x = y
  iseqv := {
    refl := fun x => ⟨A.one, A.act_one x⟩
    symm := by
      rintro x y ⟨g, rfl⟩
      exact ⟨A.inv g, by rw [← A.act_mul, A.left_inv, A.act_one]⟩
    trans := by
      rintro x y z ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨A.mul h g, A.act_mul ..⟩ }

abbrev orbitOf (x : X) := Quotient.mk A.orbits x

private noncomputable def representative (q : Quotient A.orbits) : X :=
  Classical.choose (Quotient.exists_rep q)

private theorem orbit_representative (q : Quotient A.orbits) :
    A.orbitOf (A.representative q) = q := Classical.choose_spec (Quotient.exists_rep q)

private theorem orbit_act (g : G) (x : X) : A.orbitOf (A.act g x) = A.orbitOf x :=
  (Quotient.sound (s := A.orbits) (show ∃ h, A.act h x = A.act g x from ⟨g, rfl⟩)).symm

private noncomputable def transporter (x : X) : G :=
  Classical.choose (show ∃ g, A.act g (A.representative (A.orbitOf x)) = x from
    Quotient.exact (A.orbit_representative (A.orbitOf x)))

private theorem transport (x : X) : A.act (A.transporter x) (A.representative (A.orbitOf x)) = x :=
  Classical.choose_spec (show ∃ g, A.act g (A.representative (A.orbitOf x)) = x from
    Quotient.exact (A.orbit_representative (A.orbitOf x)))

private theorem transport_back (x : X) :
    A.act (A.inv (A.transporter x)) x = A.representative (A.orbitOf x) := by
  calc
    _ = A.act (A.inv (A.transporter x))
        (A.act (A.transporter x) (A.representative (A.orbitOf x))) := by rw [A.transport]
    _ = _ := by rw [← A.act_mul, A.left_inv, A.act_one]

private noncomputable def forward (p : G × X) : G × Quotient A.orbits :=
  (A.mul p.1 (A.transporter p.2), A.orbitOf p.2)

private noncomputable def backward (p : G × Quotient A.orbits) : G × X :=
  let x := A.act p.1 (A.representative p.2)
  (A.mul p.1 (A.inv (A.transporter x)), x)

private theorem backward_fixed (p : G × Quotient A.orbits) :
    A.act (A.backward p).1 (A.backward p).2 = (A.backward p).2 := by
  simp only [backward, A.act_mul, A.transport_back, A.orbit_act, A.orbit_representative]

private theorem backward_forward (p : G × X) (h : A.act p.1 p.2 = p.2) :
    A.backward (A.forward p) = p := by
  simp only [backward, forward, A.act_mul, A.transport, h, A.assoc, A.right_inv, A.right_one]

private theorem forward_backward (p : G × Quotient A.orbits) :
    A.forward (A.backward p) = p := by
  simp only [backward, forward, A.assoc, A.left_inv, A.right_one, A.orbit_act, A.orbit_representative]

end Action

private def pairs (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map (x, ·)

private theorem mem_pairs {xs : List α} {ys : List β} {p : α × β} :
    p ∈ pairs xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  obtain ⟨a,b⟩ := p
  simp [pairs]

private theorem nodup_pairs {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (pairs xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact hy.map _ (fun _ _ h e => h (congrArg Prod.snd e))
  · apply hx.imp
    intro a b hab x hx y hy he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact hab (congrArg Prod.fst he)

private theorem length_bijection {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup)
    (f : α → β) (b : β → α)
    (hf : ∀ x ∈ xs, f x ∈ ys) (hb : ∀ y ∈ ys, b y ∈ xs)
    (hbf : ∀ x ∈ xs, b (f x) = x) (hfb : ∀ y ∈ ys, f (b y) = y) :
    xs.length = ys.length := by
  classical
  have nd : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply hx.imp_of_mem
    intro x x' h h' hne he
    exact hne ((hbf x h).symm.trans ((congrArg b he).trans (hbf x' h')))
  have perm : (xs.map f).Perm ys := by
    apply List.perm_iff_count.mpr
    intro y
    have iff_mem : y ∈ xs.map f ↔ y ∈ ys := by
      constructor
      · intro h
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        exact hf x hx
      · intro h
        exact List.mem_map.mpr ⟨b y, hb y h, hfb y h⟩
    simp only [nd.count, hy.count, iff_mem]
  simpa using perm.length_eq

/-- A canonical (up to the choice of an initial enumeration) list without duplicates. -/
private def unique [DecidableEq α] : List α → List α
  | [] => []
  | a :: xs => if a ∈ xs then unique xs else a :: unique xs

private theorem mem_unique [DecidableEq α] (xs : List α) (a : α) :
    a ∈ unique xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons b xs ih =>
    simp only [unique]
    split <;> simp_all

private theorem nodup_unique [DecidableEq α] (xs : List α) : (unique xs).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons b xs ih => simp only [unique]; split <;> simp_all [mem_unique]

namespace Enumeration

/-- The size of a finite type is independent of the chosen enumeration. -/
theorem length_eq (a b : Enumeration α) : a.elems.length = b.elems.length :=
  length_bijection a.nodup b.nodup id id
    (fun x _ => b.complete x) (fun x _ => a.complete x) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Remove repetitions from any complete list to obtain an enumeration. -/
def ofList [DecidableEq α] (xs : List α) (cover : ∀ x, x ∈ xs) : Enumeration α :=
  ⟨unique xs, nodup_unique xs, fun x => (mem_unique xs x).mpr (cover x)⟩

def product (a : Enumeration α) (b : Enumeration β) : Enumeration (α × β) :=
  ⟨pairs a.elems b.elems, nodup_pairs a.nodup b.nodup,
   fun _ => mem_pairs.mpr ⟨a.complete _, b.complete _⟩⟩

def map (a : Enumeration α) (f : α → β) (inj : ∀ x y, f x = f y → x = y)
    (sur : ∀ y, ∃ x, f x = y) : Enumeration β where
  elems := a.elems.map f
  nodup := a.nodup.map f (fun x y h e => h (inj x y e))
  complete y := by
    obtain ⟨x, rfl⟩ := sur y
    exact List.mem_map.mpr ⟨x, a.complete _, rfl⟩

def restrict (a : Enumeration α) (P : α → Prop) [DecidablePred P] : Enumeration {x // P x} := by
  let xs := a.elems.filter (fun x => decide (P x))
  have holds : ∀ x ∈ xs, P x := by intro x h; exact of_decide_eq_true (List.mem_filter.mp h).2
  refine ⟨xs.attachWith P holds, ?_, ?_⟩
  · exact (a.nodup.sublist List.filter_sublist).pmap holds
      (by intro x hx y hy h eq; exact h (congrArg Subtype.val eq))
  · intro x
    exact (List.mem_attachWith holds x).mpr
      (List.mem_filter.mpr ⟨a.complete _, decide_eq_true x.property⟩)

end Enumeration

/-- The actual quotient classes, listed exactly once. -/
noncomputable def orbitEnumeration (A : Action G X) (points : Enumeration X) :
    Enumeration (Quotient A.orbits) := by
  classical
  let xs := points.elems.map A.orbitOf
  refine ⟨unique xs, nodup_unique xs, fun q => (mem_unique xs q).mpr ?_⟩
  obtain ⟨x, h⟩ := Quotient.exists_rep q
  exact List.mem_map.mpr ⟨x, points.complete x, h⟩

/-- Sum of fixed-point counts equals the order of the group times the number of orbits. -/
theorem fixedPointSum [DecidableEq X] (A : Action G X) (group : Enumeration G)
    (points : Enumeration X) :
    (group.elems.map (fun g => points.elems.countP fun x => A.act g x == x)).sum =
      group.elems.length * (orbitEnumeration A points).elems.length := by
  classical
  let orbs := orbitEnumeration A points
  let incidences := (pairs group.elems points.elems).filter fun p => A.act p.1 p.2 == p.2
  have mem_fixed (p : G × X) : p ∈ incidences ↔ A.act p.1 p.2 = p.2 := by
    simp [incidences, mem_pairs, group.complete, points.complete]
  have h := length_bijection (xs := incidences) (ys := pairs group.elems orbs.elems)
    ((nodup_pairs group.nodup points.nodup).sublist List.filter_sublist)
    (nodup_pairs group.nodup orbs.nodup) A.forward A.backward
    (fun _ _ => mem_pairs.mpr ⟨group.complete _, orbs.complete _⟩)
    (fun p _ => (mem_fixed _).mpr (A.backward_fixed p))
    (fun p hp => A.backward_forward p ((mem_fixed p).mp hp))
    (fun p _ => A.forward_backward p)
  simpa [incidences, pairs, ← List.countP_eq_length_filter, List.countP_flatMap,
    List.countP_map, Function.comp_def, List.length_flatMap, List.map_const', orbs] using h

/-- Number of orbits as an exact integer average. -/
theorem orbitCount [DecidableEq X] (A : Action G X) (group : Enumeration G)
    (points : Enumeration X) :
    (orbitEnumeration A points).elems.length =
      (group.elems.map (fun g => points.elems.countP fun x => A.act g x == x)).sum /
        group.elems.length := by
  rw [fixedPointSum, Nat.mul_div_cancel_left]
  exact List.length_pos_iff_exists_mem.mpr ⟨A.one, group.complete _⟩

/-- For a permutation, the quotient identifying each point with its successor is
the set of its cycles. -/
abbrev Cycle (step : V → V) := Quot (fun x y => step x = y)

abbrev cycleOf (step : V → V) (x : V) : Cycle step := Quot.mk _ x

/-- Fixed multisets are exactly those obtained by choosing one multiplicity
per cycle. Every such choice is unique. -/
theorem cycleMultiplicities (step : V → V) (m : V → Nat) :
    (∀ x, m (step x) = m x) ↔
      ∃ t : Cycle step → Nat, (∀ x, m x = t (cycleOf step x)) ∧
        ∀ u : Cycle step → Nat, (∀ x, m x = u (cycleOf step x)) → u = t := by
  constructor
  · intro fixed
    let t : Cycle step → Nat := Quot.lift m (by rintro x y rfl; exact (fixed x).symm)
    refine ⟨t, fun _ => rfl, ?_⟩
    intro u hu
    funext c
    exact Quot.inductionOn c fun x => (hu x).symm
  · rintro ⟨t, ht, _⟩ x
    exact (ht _).trans (((congrArg t (Quot.sound (r := fun x y => step x = y)
      (show step x = step x from rfl))).symm).trans (ht x).symm)

/-- One traversal from the specified initial point. -/
def cycleVertices (step : V → V) (initial : V) (length : Nat) : List V :=
  (List.range length).map fun k => Nat.repeat step k initial

private theorem repeat_const (step : V → V) (m : V → Nat) (fixed : ∀ x, m (step x) = m x)
    (initial : V) (k : Nat) : m (Nat.repeat step k initial) = m initial := by
  induction k with
  | zero => rfl
  | succ n ih => exact (fixed _).trans ih

private theorem sum_scale (xs : List V) (weight : V → Nat) (a : Nat) :
    (xs.map (fun x => a * weight x)).sum = a * (xs.map weight).sum := by
  induction xs <;> simp_all [Nat.mul_add]

/-- Given a partition into permutation cycles, a fixed multiset's total weight
is the sum of the cycle weights times their multiplicities. Choose weight one
for length, or a ternary coordinate (then reduce modulo three) for the vector sum. -/
theorem weightedCycleSum (step : V → V) (m weight : V → Nat) (fixed : ∀ x, m (step x) = m x)
    (vertices : List V) (cycles : List (V × Nat))
    (partition : vertices.Perm (cycles.flatMap fun (v, n) => cycleVertices step v n)) :
    (vertices.map (fun x => m x * weight x)).sum =
      (cycles.map (fun (v, n) => m v * ((cycleVertices step v n).map weight).sum)).sum := by
  refine (partition.map (fun x => m x * weight x)).sum_nat.trans ?_
  clear partition vertices
  induction cycles with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨v, n⟩ := entry
    simp only [List.flatMap_cons, List.map_append, List.sum_append_nat, List.map_cons,
      List.sum_cons, ih]
    congr 1
    rw [← sum_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    rw [repeat_const step m fixed v k]

namespace Action

variable (A : Action G V)

private theorem undo (g : G) (v : V) : A.act (A.inv g) (A.act g v) = v := by
  rw [← A.act_mul, A.left_inv, A.act_one]

private theorem redo (g : G) (v : V) : A.act g (A.act (A.inv g) v) = v := by
  rw [← A.act_mul, A.right_inv, A.act_one]

private theorem inverse_product_act (g h : G) (v : V) :
    A.act (A.inv (A.mul g h)) v = A.act (A.inv h) (A.act (A.inv g) v) := by
  have eq : A.act (A.mul g h) (A.act (A.inv (A.mul g h)) v) =
      A.act (A.mul g h) (A.act (A.inv h) (A.act (A.inv g) v)) := by
    rw [A.redo, A.act_mul, A.redo, A.redo]
  simpa only [A.undo] using congrArg (A.act (A.inv (A.mul g h))) eq

/-- Pull back multiplicities by the inverse permutation. This gives a left action
on any invariant family, such as fixed-size zero-sum configurations. -/
def multiplicityAction (P : (V → Nat) → Prop)
    (stable : ∀ g m, P m → P (fun v => m (A.act g v))) : Action G {m // P m} where
  one := A.one
  mul := A.mul
  inv := A.inv
  assoc := A.assoc
  right_one := A.right_one
  left_inv := A.left_inv
  right_inv := A.right_inv
  act g m := ⟨fun v => m.val (A.act (A.inv g) v), stable _ _ m.property⟩
  act_one m := by
    apply Subtype.ext
    funext v
    exact congrArg m.val (by simpa only [A.act_one] using A.undo A.one v)
  act_mul g h m := by
    apply Subtype.ext
    funext v
    exact congrArg m.val (A.inverse_product_act g h v)

end Action

/-- Count selected multiplicities constant on every cycle of a permutation. -/
noncomputable def fixedMultiplicityCount {V : Type} (step : V → V) {P : (V → Nat) → Prop}
    (points : Enumeration {m // P m}) : Nat := by
  classical
  exact points.elems.countP fun m => decide (∀ v, m.val (step v) = m.val v)

/-- Burnside's formula specialized to an arbitrary invariant finite family
of multiplicities. Each summand counts precisely the cycle-constant
multiplicities in that family. -/
theorem multiplicityOrbitCount (A : Action G V) (P : (V → Nat) → Prop)
    (stable : ∀ g m, P m → P (fun v => m (A.act g v)))
    (group : Enumeration G) (points : Enumeration {m // P m}) :
    (orbitEnumeration (A.multiplicityAction P stable) points).elems.length =
      (group.elems.map (fun g => fixedMultiplicityCount (A.act g) points)).sum /
        group.elems.length := by
  classical
  rw [orbitCount]
  congr 2
  apply List.map_congr_left
  intro g _
  apply List.countP_congr
  intro m _
  simp only [beq_iff_eq, decide_eq_true_iff, Subtype.ext_iff]
  constructor
  · intro e v
    simpa only [Action.multiplicityAction, A.undo] using (congrFun e (A.act g v)).symm
  · intro fixed
    funext v
    simpa only [Action.multiplicityAction, A.redo] using (fixed (A.act (A.inv g) v)).symm

end FiveQutritCodes.Burnside
