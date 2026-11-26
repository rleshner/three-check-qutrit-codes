import FiveQutritCodes.GeneralPure
import FiveQutritCodes.MarkedClassification

/-! Classification of eligible three-check qutrit stabilizers at every length n ≥ 4. -/
namespace FiveQutritCodes.GeneralClassification

open Site Model Equivalence GeneralPure

def codeSetoid (n : Nat) : Setoid {xs : List Site.Site // EligibleAt n xs} where
  r x y := RowSpan.PhysicalEquiv x.val y.val
  iseqv := ⟨fun _ => .refl _, .symm, .trans⟩

abbrev CodeClass (n : Nat) := Quotient (codeSetoid n)
abbrev NormalClass (n : Nat) := Quotient (wedgeSetoid n)

private theorem realize_pure {n : Nat} {ws : List Wedge} (h : AdmissibleAt n ws) :
    PureAt n (ws.map canonical) := by
  apply (pure_iff_admissible n _).mpr
  rwa [canonical_realizes h.2.2.1]

def pureClass (n : Nat) : NormalClass n → CodeClass n :=
  Quotient.lift (fun w => Quotient.mk _ ⟨w.val.map canonical,
    ((pure_iff_eligible_nonzero _ _).mp (realize_pure w.property)).1⟩)
    (fun a _ h => Quotient.sound (RowSpan.physical_of_code (lift_canonical h a.property.2.2.1)))

private def forgetFixed (n : Nat) : MarkedClassification.ImpureClass n → CodeClass n :=
  Quotient.lift (fun x => Quotient.mk _ ⟨x.val, x.property.1⟩) (fun _ _ h => Quotient.sound h)

private theorem pure_injective (n : Nat) : Function.Injective (pureClass n) := by
  intro a b
  induction a using Quotient.inductionOn with | _ a =>
  induction b using Quotient.inductionOn with | _ b =>
  intro h
  have he : RowSpan.PhysicalEquiv (a.val.map canonical) (b.val.map canonical) := Quotient.exact h
  have hw := (physical_iff_wedge (realize_pure a.property)).mp he
  rw [canonical_realizes a.property.2.2.1, canonical_realizes b.property.2.2.1] at hw
  exact Quotient.sound hw

private theorem fixed_injective (n : Nat) : Function.Injective (forgetFixed n) := by
  intro a b
  induction a using Quotient.inductionOn with | _ a =>
  induction b using Quotient.inductionOn with | _ b =>
  exact fun h => Quotient.sound (Quotient.exact h : RowSpan.PhysicalEquiv a.val b.val)

private theorem separate (n : Nat) (a : NormalClass n) (b : MarkedClassification.ImpureClass n) :
    pureClass n a ≠ forgetFixed n b := by
  induction a using Quotient.inductionOn with | _ a =>
  induction b using Quotient.inductionOn with | _ b =>
  intro h
  have he : RowSpan.PhysicalEquiv (a.val.map canonical) b.val := Quotient.exact h
  have hw := (physical_iff_wedge (realize_pure a.property)).mp he
  rw [canonical_realizes a.property.2.2.1] at hw
  have nonzero := (preserves_nonzero hw).mp a.property.2.2.1
  obtain ⟨t, ht, hz⟩ := b.property.2
  exact nonzero _ (List.mem_map_of_mem ht) hz

/-- The left summand is the SL(3,3) orbit of a noncollinear zero-sum multiset
of n nonzero normals. The right summand is an index for the fixed-site classes. -/
def classOf {n : Nat} (hn : 4 ≤ n) :
    Sum (NormalClass n) (Fin (GeneralFixed.signClassCount (n-1))) → CodeClass n :=
  Sum.elim (pureClass n) (fun i => forgetFixed n (MarkedClassification.classAt hn i))

theorem classification_bijective {n : Nat} (hn : 4 ≤ n) :
    Function.Injective (classOf hn) ∧ Function.Surjective (classOf hn) := by
  constructor
  · rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (pure_injective n h)
    · exact (separate n a (MarkedClassification.classAt hn b) h).elim
    · exact (separate n b (MarkedClassification.classAt hn a) h.symm).elim
    · exact congrArg Sum.inr ((MarkedClassification.exactly_fixed_classes hn).1 (fixed_injective n h))
  · intro c
    induction c using Quotient.inductionOn with
    | _ x =>
      by_cases impure : ∃ s ∈ x.val, wedge s = Checks.zeroWedge
      · let q : MarkedClassification.ImpureClass n := Quotient.mk _ ⟨x.val,x.property,impure⟩
        obtain ⟨i, hi⟩ := (MarkedClassification.exactly_fixed_classes hn).2 q
        exact ⟨.inr i, congrArg (forgetFixed n) hi⟩
      · have nonzero : Nonzero (x.val.map wedge) := by
          intro w hw
          obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
          exact fun h => impure ⟨s,hs,h⟩
        have pure := (pure_iff_eligible_nonzero n x.val).mpr ⟨x.property,nonzero⟩
        have hw := (pure_iff_admissible n x.val).mp pure
        refine ⟨.inl (Quotient.mk _ ⟨_,hw⟩), Quotient.sound ?_⟩
        apply RowSpan.physical_of_code
        apply CodeEquiv.symm
        apply (pure_equiv_iff nonzero).mpr
        rw [canonical_realizes nonzero]
        exact .refl _

end FiveQutritCodes.GeneralClassification
