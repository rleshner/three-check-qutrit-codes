import FiveQutritCodes.GeneralCount

/-! The zero-sum orbit enumeration includes configurations supported on a
single projective line. They contribute exactly one class per sign minority. -/
namespace FiveQutritCodes.Collinear

open Site Checks FixedSite GeneralFixed GeneralPure Equivalence TernaryOrbits Burnside

private def axis (s : Trit) : Wedge := ⟨s,0,0⟩

private def signRow {n : Nat} (b : Minority n) : List Wedge :=
  (signs (n - b.val) b.val).map axis

private theorem axis_zero (v : Trit) : axis v = Checks.zeroWedge ↔ v = 0 := by
  simp [axis, Checks.zeroWedge]

private theorem axis_sum (ss : List Trit) :
    wedgeSum (ss.map axis) = axis (commutator ss) := by
  induction ss with
  | nil => rfl
  | cons v ss ih => simp [wedgeSum, axis, commutator, Checks.add, ih]

private theorem sign_valid {n : Nat} (b : Minority n) : ZeroSumAt n (signRow b) := by
  have hsize := b.property.1
  have hzero := (representative_valid b).2.2
  rw [rep_signs] at hzero
  refine ⟨?_, ?_, ?_⟩
  · simp [signRow, signs]; omega
  · rw [signRow, axis_sum, hzero]; rfl
  · intro w hw he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact no_zero _ _ (axis_zero v |>.mp he ▸ hv)

private theorem sign_collinear {n : Nat} (b : Minority n) : OnOneLine (signRow b) := by
  refine ⟨RowBasis.e1, by decide, ?_⟩
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  have ne : v ≠ 0 := fun he => no_zero _ _ (he ▸ hv)
  have tri : ∀ v : Trit, v ≠ 0 → RowBasis.e1 = axis v ∨ RowBasis.e1 = minus (axis v) := by decide
  exact tri v ne

private theorem x_sum (ws : List Wedge) : (wedgeSum ws).x = commutator (ws.map Wedge.x) := by
  induction ws <;> simp_all [wedgeSum, commutator, Checks.add, Checks.zeroWedge]

private theorem run_minus (ops : List Shear) (v : Wedge) :
    FramePair.run ops (minus v) = minus (FramePair.run ops v) := by
  induction ops generalizing v with
  | nil => rfl
  | cons s ops ih =>
    have linear (u : Wedge) : cofactor s (minus u) = minus (cofactor s u) := by
      obtain ⟨a,b,c⟩ := u
      cases s <;> revert a b c <;> decide
    rw [FramePair.run, linear, ih]; rfl

private theorem axis_flip (ss : List Trit) : WedgeEquiv (ss.map axis) ((ss.map flip).map axis) := by
  let m : RowBasis.Matrix := ⟨⟨2,0,0⟩,⟨0,2,0⟩,RowBasis.e3⟩
  have he (v : Trit) : RowBasis.apply m (axis v) = axis (flip v) := by revert v; decide
  apply (wedge_iff_matrix_orbit ..).mpr
  refine ⟨m, by decide, ?_⟩
  simp only [List.map_map, Function.comp_def, he, List.Perm.refl]

private theorem aligned_covers {n : Nat} {ws : List Wedge} (hz : ZeroSumAt n ws)
    (aligned : ∀ w ∈ ws, w = RowBasis.e1 ∨ w = minus RowBasis.e1) :
    ∃ b : Minority n, WedgeEquiv ws (signRow b) := by
  let ss := ws.map Wedge.x
  have ne : (0 : Trit) ∉ ss := by
    intro h
    obtain ⟨w,hw,he⟩ := List.mem_map.mp h
    rcases aligned w hw with rfl | rfl <;> contradiction
  have sum : commutator ss = 0 := (x_sum ws).symm.trans (congrArg Wedge.x hz.2.1)
  have hlen : ss.length = n := (List.length_map ..).trans hz.1
  have choices := choose_minority ne sum
  rw [hlen] at choices
  obtain ⟨b,h⟩ := choices
  have proj : ss.map axis = ws := by
    simp only [ss, List.map_map]
    exact (List.map_congr_left (g := id) (fun w hw => by
      rcases aligned w hw with rfl | rfl <;> rfl)).trans (List.map_id _)
  refine ⟨b, ?_⟩
  rw [←proj]
  rcases h with p | p
  · exact .perm (p.map axis)
  · exact (axis_flip ss).trans (.perm (p.map axis))

/-- Every zero-sum collinear nonzero configuration has the canonical sign
pattern on the first coordinate line for some admissible minority count. -/
theorem collinear_covers {n : Nat} {ws : List Wedge} (hz : ZeroSumAt n ws) (hl : OnOneLine ws) :
    ∃ b : Minority n, WedgeEquiv ws (signRow b) := by
  obtain ⟨u,hu,hl⟩ := hl
  let ops := FramePair.firstWord u
  have unit : FramePair.run ops u = RowBasis.e1 := by
    clear hl
    obtain ⟨a,b,c⟩ := u
    revert hu a b c; decide
  have he := FramePair.run_equiv ops ws
  have was : ∀ w ∈ ws.map (FramePair.run ops), w = RowBasis.e1 ∨ w = minus RowBasis.e1 := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    rcases hl v hv with rfl | he
    · exact .inl unit
    · have invol (x : Wedge) : minus (minus x) = x := by
        obtain ⟨a,b,c⟩ := x; revert a b c; decide
      have eqv : v = minus u := (invol v).symm.trans (congrArg minus he.symm)
      rw [eqv, run_minus, unit]; exact .inr rfl
  obtain ⟨b,hb⟩ := aligned_covers ((zeroSumInvariant he).mp hz) was
  exact ⟨b,he.trans hb⟩

private def lineSetoid (n : Nat) : Setoid {ws : List Wedge // ZeroSumAt n ws ∧ OnOneLine ws} where
  r a b := WedgeEquiv a.val b.val
  iseqv := ⟨fun _ => .refl _, .symm, .trans⟩

def lineClass (n : Nat) (i : Fin (signClassCount n)) : Quotient (lineSetoid n) :=
  let b := minorityAt n i
  Quotient.mk _ ⟨signRow b, sign_valid b, sign_collinear b⟩

theorem collinear_classification (n : Nat) (hn : 0 < n) :
    Function.Injective (lineClass n) ∧ Function.Surjective (lineClass n) := by
  constructor
  · intro a b h
    have he : WedgeEquiv (signRow (minorityAt n a)) (signRow (minorityAt n b)) := Quotient.exact h
    exact (minorityAt_bijective n).1 (MarkedClassification.line_minorities_eq hn he)
  · intro q
    induction q using Quotient.inductionOn with
    | _ w =>
      obtain ⟨b,he⟩ := collinear_covers w.property.1 w.property.2
      obtain ⟨i,rfl⟩ := (minorityAt_bijective n).2 b
      exact ⟨i, Quotient.sound he.symm⟩


private noncomputable abbrev allAction (n : Nat) :=
  action.multiplicityAction (Realizes (ZeroSumAt n)) (realizesStable _ (zeroSumStable n))

private abbrev ZeroOrbit (n : Nat) := Quotient (allAction n).orbits

private def zeroOrbit {n : Nat} (ws : List Wedge) (h : ZeroSumAt n ws) : ZeroOrbit n :=
  (allAction n).orbitOf ⟨fun v => ws.count v, ws, h, fun _ => rfl⟩

private theorem zero_eq_iff {n : Nat} {xs ys : List Wedge} (hx : ZeroSumAt n xs)
    (hy : ZeroSumAt n ys) : zeroOrbit xs hx = zeroOrbit ys hy ↔ WedgeEquiv xs ys := by
  rw [wedge_iff_matrix_orbit]
  constructor
  · intro h
    obtain ⟨g,hg⟩ := Quotient.exact h
    refine ⟨g.val,g.property, List.perm_iff_count.mpr (fun v => ?_)⟩
    exact (count_map_action g xs v).trans (congrFun (congrArg Subtype.val hg) v)
  · rintro ⟨m,hm,p⟩
    let g : SL := ⟨m,hm⟩
    exact Quotient.sound (s := (allAction n).orbits)
      ⟨g, Subtype.ext (funext fun v => (count_map_action g xs v).symm.trans (p.count_eq v))⟩

private theorem zero_of_admissible {n : Nat} {ws : List Wedge} (h : AdmissibleAt n ws) :
    ZeroSumAt n ws := ⟨h.1,h.2.1,h.2.2.1⟩

private def pureOrbit (n : Nat) : GeneralClassification.NormalClass n → ZeroOrbit n :=
  Quotient.lift (fun w => zeroOrbit w.val (zero_of_admissible w.property))
    (fun _ _ h => (zero_eq_iff _ _).mpr h)

private def embed (n : Nat) : Sum (GeneralClassification.NormalClass n) (Fin (signClassCount n)) → ZeroOrbit n :=
  Sum.elim (pureOrbit n) (fun i => zeroOrbit (signRow (minorityAt n i)) (sign_valid _))

private theorem separate (n : Nat) (q : GeneralClassification.NormalClass n) (b : Minority n) :
    pureOrbit n q ≠ zeroOrbit (signRow b) (sign_valid b) := by
  induction q using Quotient.inductionOn with
  | _ w =>
    intro e
    have he := (zero_eq_iff (zero_of_admissible w.property) (sign_valid b)).mp e
    exact ((admissible_invariant he).mp w.property).2.2.2 (sign_collinear b)

private theorem embed_bijection (n : Nat) (hn : 0 < n) :
    Function.Injective (embed n) ∧ Function.Surjective (embed n) := by
  constructor
  · intro a b he
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        induction x using Quotient.inductionOn with | _ x =>
          induction y using Quotient.inductionOn with | _ y =>
            exact congrArg Sum.inl (Quotient.sound ((zero_eq_iff (zero_of_admissible x.property) (zero_of_admissible y.property)).mp he))
      | inr i => exact (separate n x (minorityAt n i) he).elim
    | inr i =>
      cases b with
      | inl y => exact (separate n y (minorityAt n i) he.symm).elim
      | inr j =>
        have hw := (zero_eq_iff (sign_valid (minorityAt n i)) (sign_valid (minorityAt n j))).mp he
        exact congrArg Sum.inr ((minorityAt_bijective n).1 (MarkedClassification.line_minorities_eq hn hw))
  · intro q
    induction q using Quotient.inductionOn with | _ m =>
      obtain ⟨ws, hw, freqs⟩ := m.property
      have rep : zeroOrbit ws hw = Quotient.mk (allAction n).orbits m :=
        congrArg (Quotient.mk (allAction n).orbits) (Subtype.ext (funext freqs))
      by_cases onLine : OnOneLine ws
      · obtain ⟨b,hb⟩ := collinear_covers hw onLine
        obtain ⟨i,rfl⟩ := (minorityAt_bijective n).2 b
        exact ⟨.inr i, ((zero_eq_iff (sign_valid _) hw).mpr hb.symm).trans rep⟩
      · let point : {vs : List Wedge // AdmissibleAt n vs} := ⟨ws, hw.1, hw.2.1, hw.2.2, onLine⟩
        exact ⟨.inl (Quotient.mk _ point), rep⟩

/-- Number of unrestricted zero-sum multiset orbits, computed by the finite-group average. -/
noncomputable def zeroSumCount (n : Nat) :=
  (group.elems.map (fun g => fixedMultiplicityCount (action.act g)
    (familyEnumeration n (ZeroSumAt n) (zeroSumLength n)))).sum / 5616

/-- Exactly the collinear sign orbits must be removed from the unrestricted average. -/
theorem zero_sum_decomposition (n : Nat) (hn : 0 < n) :
    zeroSumCount n = (PureMultiplicity.normalEnumeration n).elems.length + signClassCount n := by
  let all := orbitEnumeration (allAction n) (familyEnumeration n _ (zeroSumLength n))
  let split := GeneralCount.disjoint (PureMultiplicity.normalEnumeration n) (GeneralCount.finiteIndices (signClassCount n))
  let enumerated := split.map (embed n) (fun _ _ h => (embed_bijection n hn).1 h) (embed_bijection n hn).2
  calc
    zeroSumCount n = all.elems.length := (zeroSumOrbitCount n).symm
    _ = enumerated.elems.length := all.length_eq enumerated
    _ = _ := by simp [enumerated, Enumeration.map, split, GeneralCount.disjoint, GeneralCount.finiteIndices]

/-- The exact all-length physical count in the form evaluated by the cycle program. -/
theorem corrected_physical_count {n : Nat} (hn : 4 ≤ n) :
    (GeneralCount.physicalClasses hn).elems.length =
      zeroSumCount n - signClassCount n + signClassCount (n-1) := by
  have h := zero_sum_decomposition n (by omega)
  rw [PureMultiplicity.normal_class_count] at h
  rw [GeneralCount.all_length_count]
  omega

end FiveQutritCodes.Collinear
