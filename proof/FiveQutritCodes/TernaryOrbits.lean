import FiveQutritCodes.Burnside
import FiveQutritCodes.GeneralPure

/-! The determinant-one group on ternary wedges, its finite enumeration, and
its orbit-counting formula on multiplicity functions. -/
namespace FiveQutritCodes.TernaryOrbits

open Site Checks Equivalence
open RowBasis (Matrix apply onColumns e1 e2 e3)
open GeneralPure (determinant)
open Burnside (Action Enumeration)

abbrev SL := {m : Matrix // determinant m = 1}

private def identity : Matrix := ⟨e1,e2,e3⟩

private def one : SL := ⟨identity, by decide⟩

private def product (a b : SL) : SL := ⟨onColumns (apply a.val) b.val, by
  obtain ⟨w,hw⟩ := GeneralPure.matrix_is_word _ a.property
  rw [funext hw, GeneralPure.determinant_run, b.property]⟩

private theorem product_act (a b : SL) (v : Wedge) :
    apply (product a b).val v = apply a.val (apply b.val v) := by
  obtain ⟨w,hw⟩ := GeneralPure.matrix_is_word _ a.property
  change apply (onColumns (apply a.val) b.val) v = _
  rw [funext hw, GeneralPure.apply_run]

private theorem same_matrix {a b : SL} (h : ∀ v, apply a.val v = apply b.val v) : a = b := by
  have a1 (m : Matrix) : apply m e1 = m.first := by
    simp [apply, RowBasis.form, e1, Fin.one_mul, Fin.zero_mul]
  have a2 (m : Matrix) : apply m e2 = m.second := by
    simp [apply, RowBasis.form, e2, Fin.one_mul, Fin.zero_mul]
  have a3 (m : Matrix) : apply m e3 = m.third := by
    simp [apply, RowBasis.form, e3, Fin.one_mul, Fin.zero_mul]
  obtain ⟨⟨_,_,_⟩, _⟩ := a
  obtain ⟨⟨_,_,_⟩, _⟩ := b
  apply Subtype.ext
  exact Matrix.mk.injEq .. |>.mpr
    ⟨(a1 _).symm.trans ((h e1).trans (a1 _)), (a2 _).symm.trans ((h e2).trans (a2 _)),
     (a3 _).symm.trans ((h e3).trans (a3 _))⟩

private def wordMatrix (w : List Shear) : SL :=
  ⟨onColumns (FramePair.run w) identity, (GeneralPure.determinant_run w _).trans (by decide)⟩

private theorem word_apply (w : List Shear) (v : Wedge) :
    apply (wordMatrix w).val v = FramePair.run w v := by
  change apply (onColumns _ _) v = _
  rw [GeneralPure.apply_run, identity, GeneralPure.apply_identity]

private noncomputable def inverse (a : SL) : SL :=
  wordMatrix (GeneralPure.inverseWord (Classical.choose (GeneralPure.matrix_is_word a.val a.property)))

private theorem inv_act (a : SL) (v : Wedge) : apply (inverse a).val (apply a.val v) = v := by
  rw [inverse, word_apply, Classical.choose_spec (GeneralPure.matrix_is_word a.val a.property) v]
  exact GeneralPure.undo_run _ _

private theorem apply_injective (a : SL) {x y} (e : apply a.val x = apply a.val y) : x = y := by
  simpa only [inv_act] using congrArg (apply (inverse a).val) e

/-- The group of determinant-one matrices acting on the actual wedge model. -/
noncomputable def action : Action SL Wedge where
  one := one
  mul := product
  inv := inverse
  act g := apply g.val
  assoc a b c := same_matrix (by intro v; simp only [product_act])
  right_one a := same_matrix (by intro v; rw [product_act, show apply one.val v = v from GeneralPure.apply_identity v])
  left_inv a := same_matrix (by intro v; rw [product_act, inv_act]; exact (GeneralPure.apply_identity _).symm)
  right_inv a := same_matrix (by
    intro v
    apply apply_injective (inverse a)
    rw [product_act, inv_act]
    exact congrArg _ (GeneralPure.apply_identity v).symm)
  act_one := GeneralPure.apply_identity
  act_mul := product_act

theorem inverse_inverse (g : SL) : action.inv (action.inv g) = g := by
  apply same_matrix
  intro v
  apply apply_injective (inverse g)
  change action.act (action.inv g) (action.act (action.inv (action.inv g)) v) =
    action.act (action.inv g) (action.act g v)
  rw [← action.act_mul, ← action.act_mul, action.right_inv, action.left_inv]

private def wedges : Enumeration Wedge where
  elems := (List.finRange 3).flatMap fun a => (List.finRange 3).flatMap fun b =>
    (List.finRange 3).map fun c => ⟨a,b,c⟩
  nodup := by decide
  complete := by rintro ⟨a,b,c⟩; revert a b c; decide

private def matrices : Enumeration Matrix :=
  (wedges.product (wedges.product wedges)).map (fun (a,b,c) => ⟨a,b,c⟩)
    (by rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h; cases h; rfl)
    (by rintro ⟨a,b,c⟩; exact ⟨(a,b,c), rfl⟩)

/-- All 27³ matrices are enumerated once before the determinant filter. -/
def group : Enumeration SL := matrices.restrict (fun m => determinant m = 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem group_order : group.elems.length = 5616 := by decide +kernel

/-- A multiset is the multiplicity function of a list satisfying the given property. -/
def Realizes (P : List Wedge → Prop) (m : Wedge → Nat) : Prop :=
  ∃ ws, P ws ∧ ∀ v, ws.count v = m v

private def words : Nat → List (List Wedge)
  | 0 => [[]]
  | n + 1 => wedges.elems.flatMap fun v => (words n).map (v :: ·)

private theorem mem_words (ws : List Wedge) : ws ∈ words ws.length := by
  induction ws with
  | nil => simp [words]
  | cons v vs ih =>
    exact List.mem_flatMap.mpr ⟨v, wedges.complete v, List.mem_map.mpr ⟨vs, ih, rfl⟩⟩

/-- An enumeration for any family of multiplicities witnessed by lists of a fixed length. -/
noncomputable def familyEnumeration (n : Nat) (P : List Wedge → Prop)
    (hlen : ∀ ws, P ws → ws.length = n) : Enumeration {m // Realizes P m} := by
  classical
  let pass := (words n).filter fun ws => decide (P ws)
  have prop : ∀ ws ∈ pass, P ws := by intro ws hw; exact of_decide_eq_true (List.mem_filter.mp hw).2
  let encode (ws : {xs // P xs}) : {m // Realizes P m} :=
    ⟨fun v => ws.val.count v, ⟨ws.val, ws.property, fun _ => rfl⟩⟩
  apply Enumeration.ofList ((pass.attachWith P prop).map encode)
  intro m
  obtain ⟨ws,hp,hm⟩ := m.property
  refine List.mem_map.mpr ⟨⟨ws,hp⟩, (List.mem_attachWith prop _).mpr ?_, Subtype.ext (funext hm)⟩
  exact List.mem_filter.mpr ⟨hlen ws hp ▸ mem_words ws, decide_eq_true hp⟩

/-- Counts transfer contragrediently when every list entry is acted on. -/
theorem count_map_action (g : SL) (ws : List Wedge) (v : Wedge) :
    (ws.map (action.act g)).count v = ws.count (action.act (action.inv g) v) := by
  rw [List.count_eq_countP, List.countP_map, List.count_eq_countP]
  apply List.countP_congr
  intro x _
  simp only [Function.comp_apply, beq_iff_eq]
  constructor
  · intro h
    exact (inv_act g x).symm.trans (congrArg (action.act (action.inv g)) h)
  · intro h
    rw [h, ← action.act_mul, action.right_inv, action.act_one]

theorem realizesStable (P : List Wedge → Prop)
    (invariant : ∀ {xs ys}, WedgeEquiv xs ys → P xs → P ys)
    (g : SL) (m : Wedge → Nat) : Realizes P m → Realizes P (fun v => m (action.act g v)) := by
  rintro ⟨ws,hp,hm⟩
  let h := action.inv g
  refine ⟨ws.map (action.act h), invariant ((GeneralPure.wedge_iff_matrix_orbit ..).mpr
    ⟨h.val, h.property, .refl _⟩) hp, fun v => ?_⟩
  rw [count_map_action, show action.inv h = g from inverse_inverse g, hm]

/-- The orbit count of any invariant fixed-length ternary multiset family, with
the matrix group and family enumeration provided explicitly. -/
theorem familyOrbitCount (n : Nat) (P : List Wedge → Prop) (hlen : ∀ ws, P ws → ws.length = n)
    (invariant : ∀ {xs ys}, WedgeEquiv xs ys → P xs → P ys) :
    (Burnside.orbitEnumeration (action.multiplicityAction (Realizes P) (realizesStable P invariant))
      (familyEnumeration n P hlen)).elems.length =
    (group.elems.map (fun g => Burnside.fixedMultiplicityCount (action.act g)
      (familyEnumeration n P hlen))).sum / 5616 := by
  rw [← group_order]
  exact Burnside.multiplicityOrbitCount ..

/-- The uncorrected family counted by the cycle program includes collinear
multisets. Independence is imposed separately for pure codes. -/
def ZeroSumAt (n : Nat) (ws : List Wedge) : Prop :=
  ws.length = n ∧ Checks.wedgeSum ws = Checks.zeroWedge ∧ Nonzero ws

theorem zeroSumInvariant {n : Nat} {xs ys : List Wedge} (h : WedgeEquiv xs ys) :
    ZeroSumAt n xs ↔ ZeroSumAt n ys := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | perm p => simp only [ZeroSumAt, Nonzero, p.length_eq, Model.sum_perm p, p.mem_iff]
  | shear s ws =>
    have preserve : cofactor s (wedgeSum ws) = Checks.zeroWedge ↔ wedgeSum ws = Checks.zeroWedge :=
      by
        have h := cofactor_nonzero s (wedgeSum ws)
        exact ⟨fun e => Classical.byContradiction (fun ne => h.mpr ne e),
          fun e => Classical.byContradiction (fun ne => h.mp ne e)⟩
    simp only [ZeroSumAt, List.length_map, RowInvariant.cofactor_sum, preserve,
      ← preserves_nonzero (.shear s ws)]

theorem zeroSumLength (n : Nat) (ws : List Wedge) (h : ZeroSumAt n ws) :
    ws.length = n := h.1

theorem zeroSumStable (n : Nat) : ∀ {xs ys}, WedgeEquiv xs ys → ZeroSumAt n xs → ZeroSumAt n ys :=
  fun h => (zeroSumInvariant h).mp

/-- The orbit count of all n-element zero-sum multisets of nonzero ternary
vectors equals the exact average over the 5,616 determinant-one matrices. -/
theorem zeroSumOrbitCount (n : Nat) :
    (Burnside.orbitEnumeration
      (action.multiplicityAction (Realizes (ZeroSumAt n))
        (realizesStable _ (zeroSumStable n)))
      (familyEnumeration n _ (zeroSumLength n))).elems.length =
    (group.elems.map (fun g => Burnside.fixedMultiplicityCount (action.act g)
      (familyEnumeration n _ (zeroSumLength n)))).sum / 5616 :=
  familyOrbitCount n _ (zeroSumLength n) (zeroSumStable n)

end FiveQutritCodes.TernaryOrbits
