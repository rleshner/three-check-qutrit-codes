import FiveQutritCodes.TernaryOrbits

/-! Burnside's formula counts the physical equivalence classes of pure
three-check stabilizers at every prescribed length. -/
namespace FiveQutritCodes.PureMultiplicity

open Site GeneralPure TernaryOrbits Burnside

private theorem invariant {n : Nat} {xs ys : List Wedge} (h : Equivalence.WedgeEquiv xs ys) :
    AdmissibleAt n xs → AdmissibleAt n ys := (admissible_invariant h).mp

abbrev Config (n : Nat) := {m // Realizes (AdmissibleAt n) m}

noncomputable def multiplicityAction (n : Nat) : Action SL (Config n) :=
  action.multiplicityAction _ (realizesStable _ (@invariant n))

def frequencies {n : Nat} (ws : List Wedge) (h : AdmissibleAt n ws) : Config n :=
  ⟨fun v => ws.count v, ws, h, fun _ => rfl⟩

/-- Taking multiplicities forgets precisely the ordering of physical sites. -/
theorem same_orbit_iff {n : Nat} {xs ys : List Wedge} (hx : AdmissibleAt n xs)
    (hy : AdmissibleAt n ys) :
    Equivalence.WedgeEquiv xs ys ↔
      ∃ g, (multiplicityAction n).act g (frequencies xs hx) = frequencies ys hy := by
  rw [wedge_iff_matrix_orbit]
  constructor
  · rintro ⟨m, hm, per⟩
    let g : SL := ⟨m,hm⟩
    refine ⟨g, Subtype.ext (funext fun v => ?_)⟩
    exact (count_map_action g xs v).symm.trans (per.count_eq v)
  · rintro ⟨g,h⟩
    refine ⟨g.val,g.property,List.perm_iff_count.mpr (fun v => ?_)⟩
    exact (count_map_action g xs v).trans (congrFun (congrArg Subtype.val h) v)

/-- The actual physical quotient maps to the orbit of its vector multiplicities. -/
noncomputable def physicalOrbit (n : Nat) : Quotient (pureSetoid n) → Quotient (multiplicityAction n).orbits :=
  Quotient.lift (fun x => (multiplicityAction n).orbitOf
    (frequencies (x.val.map wedge) ((pure_iff_admissible n _).mp x.property)))
    (fun x _ h => Quotient.sound ((same_orbit_iff _ _).mp ((physical_iff_wedge x.property).mp h)))

theorem physical_orbit_bijective (n : Nat) :
    Function.Injective (physicalOrbit n) ∧ Function.Surjective (physicalOrbit n) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ x =>
      induction b using Quotient.inductionOn with | _ y =>
        intro h
        exact Quotient.sound ((physical_iff_wedge x.property).mpr ((same_orbit_iff _ _).mpr (Quotient.exact h)))
  · intro q
    induction q using Quotient.inductionOn with | _ m =>
      obtain ⟨ws, hw, hf⟩ := m.property
      have hproj := canonical_realizes hw.2.2.1
      let s : {ss : List Site.Site // PureAt n ss} :=
        ⟨ws.map canonical, (pure_iff_admissible n _).mpr (by rwa [hproj])⟩
      refine ⟨Quotient.mk _ s, ?_⟩
      apply congrArg (Quotient.mk (multiplicityAction n).orbits)
      apply Subtype.ext
      funext v
      change ((ws.map canonical).map wedge).count v = m.val v
      rw [hproj, hf v]

noncomputable def points (n : Nat) : Enumeration (Config n) := familyEnumeration n (AdmissibleAt n) (fun _ h => h.1)

private noncomputable def inverseOrbit (n : Nat) (q : Quotient (multiplicityAction n).orbits) :
    Quotient (pureSetoid n) := Classical.choose ((physical_orbit_bijective n).2 q)

private theorem inverse_spec (n : Nat) (q : Quotient (multiplicityAction n).orbits) :
    physicalOrbit n (inverseOrbit n q) = q := Classical.choose_spec ((physical_orbit_bijective n).2 q)

/-- The pure physical classes, each occurring once; independent of any choice of
a preferred stabilizer presentation. -/
noncomputable def physicalEnumeration (n : Nat) : Enumeration (Quotient (pureSetoid n)) :=
  (orbitEnumeration (multiplicityAction n) (points n)).map (inverseOrbit n)
    (fun a b he => (inverse_spec n a).symm.trans ((congrArg (physicalOrbit n) he).trans (inverse_spec n b)))
    (fun x => ⟨physicalOrbit n x, (physical_orbit_bijective n).1 (inverse_spec n _)⟩)

/-- For arbitrary n, the number of pure physical code classes is the sum of
the fixed admissible-multiplicity counts divided by |SL(3,3)| = 5,616. -/
theorem pure_class_count (n : Nat) :
    (physicalEnumeration n).elems.length =
      (group.elems.map (fun g => fixedMultiplicityCount (action.act g) (points n))).sum / 5616 := by
  change ((orbitEnumeration (multiplicityAction n) (points n)).elems.map _).length = _
  rw [List.length_map]
  exact familyOrbitCount n (AdmissibleAt n) (fun _ h => h.1) (@invariant n)

/-- An enumeration of the admissible normal classes used in the all-code classification. -/
noncomputable def normalEnumeration (n : Nat) : Enumeration (Quotient (wedgeSetoid n)) :=
  (physicalEnumeration n).map (wedgeClass n) (fun _ _ h => (wedge_class_bijective n).1 h)
    (wedge_class_bijective n).2

theorem normal_class_count (n : Nat) :
    (normalEnumeration n).elems.length =
      (group.elems.map (fun g => fixedMultiplicityCount (action.act g) (points n))).sum / 5616 := by
  exact (List.length_map ..).trans (pure_class_count n)

end FiveQutritCodes.PureMultiplicity
