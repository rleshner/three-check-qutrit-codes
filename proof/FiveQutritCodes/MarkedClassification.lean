import FiveQutritCodes.MarkedModel

/-! Classification of the physical codes with a fixed qutrit at arbitrary length. -/
namespace FiveQutritCodes.MarkedClassification

open Equivalence Site FixedSite

/-- Maximum multiplicity bounds are unchanged by any simultaneous injective
change of coordinates and by permutations. -/
private def Bounded (ws : List Wedge) (k : Nat) := ∀ w ∈ ws, ws.count w ≤ k

private theorem count_map_inj {f : Wedge → Wedge} (hi : Function.Injective f)
    (xs : List Wedge) (w : Wedge) : (xs.map f).count (f w) = xs.count w := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    by_cases eq : v = w
    · subst v
      simp only [List.map_cons, List.count_cons_self, ih]
    · have ne : f v ≠ f w := fun h => eq (hi h)
      simp [eq, ne, ih]

private theorem bounded_map {f : Wedge → Wedge} (hi : Function.Injective f) (xs) (k) :
    Bounded xs k ↔ Bounded (xs.map f) k := by
  constructor
  · intro h w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    simpa only [count_map_inj hi] using h v hv
  · intro h w hw
    simpa only [count_map_inj hi] using h _ (List.mem_map.mpr ⟨w,hw,rfl⟩)

private theorem bounded_equiv {xs ys : List Wedge} (he : WedgeEquiv xs ys) (k : Nat) :
    Bounded xs k ↔ Bounded ys k := by
  induction he with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | perm p => simp only [Bounded, p.mem_iff, p.count_eq]
  | shear s xs =>
    have cube (w : Wedge) : cofactor s (cofactor s (cofactor s w)) = w := by
      rcases w with ⟨a,b,c⟩
      cases s <;> revert a b c <;> decide
    apply bounded_map
    intro a b heq
    simpa only [cube] using congrArg (fun w => cofactor s (cofactor s w)) heq

private def normals (a b : Nat) : List Wedge :=
  Checks.zeroWedge :: (List.replicate a ⟨1,0,0⟩ ++ List.replicate b ⟨2,0,0⟩)

private theorem major_count (a b : Nat) :
    (normals a b).count ⟨1,0,0⟩ = a := by
  simp [normals, List.count_cons, List.count_replicate,
    show ((⟨2,0,0⟩ : Wedge) == ⟨1,0,0⟩) = false by decide,
    show (Checks.zeroWedge == ⟨1,0,0⟩) = false by decide]

private theorem normals_bounded {a b k : Nat} (hpos : 0 < a) (hs : b ≤ a) :
    Bounded (normals a b) k ↔ a ≤ k := by
  constructor
  · intro h
    have mem : (⟨1,0,0⟩ : Wedge) ∈ normals a b := by simp [normals, Nat.ne_of_gt hpos]
    simpa only [major_count] using h _ mem
  · intro h w hw
    have mem : w = Checks.zeroWedge ∨ w = ⟨1,0,0⟩ ∨ w = ⟨2,0,0⟩ := by
      simp only [normals, List.mem_cons, List.mem_append, List.mem_replicate] at hw
      exact hw.elim Or.inl (fun v => Or.inr (v.elim (fun z => Or.inl z.2) (fun z => Or.inr z.2)))
    rcases mem with rfl | rfl | rfl
    · have c : (normals a b).count Checks.zeroWedge = 1 := by
        simp [normals, List.count_replicate, show ((⟨1,0,0⟩ : Wedge) == Checks.zeroWedge) = false by decide,
          show ((⟨2,0,0⟩ : Wedge) == Checks.zeroWedge) = false by decide]
      omega
    · simpa only [major_count] using h
    · have c : (normals a b).count ⟨2,0,0⟩ = b := by
        simp [normals, List.count_cons, List.count_replicate,
          show ((⟨1,0,0⟩ : Wedge) == ⟨2,0,0⟩) = false by decide,
          show (Checks.zeroWedge == ⟨2,0,0⟩) = false by decide]
      omega

open GeneralFixed MarkedModel Model

/-- Physical representative with one marker site and the minority determinant multiplicity b. -/
def physicalRep {m : Nat} (b : Minority m) : List Site.Site := marked (representative b)

private theorem physical_normals {m} (b : Minority m) :
    (physicalRep b).map wedge = normals (m - b.val) b.val := by
  change (Impure.marker :: (((List.replicate (m-b.val) (1 : Trit) ++
    List.replicate b.val (2 : Trit)).map diagonal).map embedBlock)).map wedge = _
  simp only [List.map_cons, List.map_append, List.map_replicate, normals]
  rfl

private theorem normals_distinct {m : Nat} (hm : 0 < m) {a b : Minority m}
    (hw : WedgeEquiv (normals (m-a.val) a.val) (normals (m-b.val) b.val)) : a = b := by
  have ha := a.property.1
  have hb := b.property.1
  have order (k : Nat) : m - a.val ≤ k ↔ m - b.val ≤ k := by
    simpa only [normals_bounded (a := m - a.val) (b := a.val) (by omega) (by omega),
      normals_bounded (a := m - b.val) (b := b.val) (by omega) (by omega)] using bounded_equiv hw k
  have ab := (order _).mpr (Nat.le_refl _)
  have ba := (order _).mp (Nat.le_refl _)
  exact Subtype.ext (by omega)

theorem marked_distinct {m : Nat} (hm : 0 < m) {a b : Minority m}
    (h : CodeEquiv (physicalRep a) (physicalRep b)) : a = b := by
  apply normals_distinct hm
  simpa only [physical_normals] using project_equiv h

private theorem add_origin {xs ys : List Wedge} (h : WedgeEquiv xs ys) :
    WedgeEquiv (Checks.zeroWedge :: xs) (Checks.zeroWedge :: ys) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | perm p => exact .perm (p.cons _)
  | shear s xs =>
    have h0 : cofactor s Checks.zeroWedge = Checks.zeroWedge := by cases s <;> decide
    simpa only [List.map_cons, h0] using WedgeEquiv.shear s (Checks.zeroWedge :: xs)

/-- Distinct minority multiplicities on a line give inequivalent oriented
multisets, even allowing the full ambient group of determinant-one transformations. -/
theorem line_minorities_eq {m : Nat} (hm : 0 < m) {a b : Minority m}
    (h : WedgeEquiv ((signs (m - a.val) a.val).map (fun x => ⟨x,0,0⟩))
                    ((signs (m - b.val) b.val).map (fun x => ⟨x,0,0⟩))) : a = b := by
  apply normals_distinct hm
  simpa only [signs, List.map_append, List.map_replicate, normals] using add_origin h

/-- An impure physical code has a singular site, equivalently (under the erasure
criterion) a nonidentity stabilizer supported at that one site. -/
def ImpureAt (n : Nat) (ms : List Site.Site) :=
  EligibleAt n ms ∧ ∃ s ∈ ms, wedge s = Checks.zeroWedge

theorem physicalRep_valid {m : Nat} (hm : 0 < m) (b : Minority m) : ImpureAt (m+1) (physicalRep b) :=
  ⟨marked_eligible hm (representative_valid b), ⟨Impure.marker, List.mem_cons_self, rfl⟩⟩

def impureSetoid (n : Nat) : Setoid {ms : List Site.Site // ImpureAt n ms} where
  r a b := RowSpan.PhysicalEquiv a.val b.val
  iseqv := ⟨fun _ => .refl _, .symm, .trans⟩

abbrev ImpureClass (n : Nat) := Quotient (impureSetoid n)

def classAt {n : Nat} (hn : 4 ≤ n) (i : Fin (signClassCount (n-1))) : ImpureClass n := by
  let b := minorityAt (n-1) i
  have hv := physicalRep_valid (m := n-1) (by omega) b
  rw [show n - 1 + 1 = n by omega] at hv
  exact Quotient.mk _ ⟨physicalRep b, hv⟩

/-- Complete physical classification of all impure three-check codes at every
length n ≥ 4, including equivalence under changes of the full three-row basis. -/
theorem exactly_fixed_classes {n : Nat} (hn : 4 ≤ n) :
    Function.Injective (classAt hn) ∧ Function.Surjective (classAt hn) := by
  constructor
  · intro i j eqn
    have hv := (physicalRep_valid (m := n-1) (by omega) (minorityAt _ i)).1
    have he : RowSpan.PhysicalEquiv (physicalRep (minorityAt _ i)) (physicalRep (minorityAt _ j)) :=
      Quotient.exact eqn
    exact (minorityAt_bijective _).1 (marked_distinct (by omega) ((RowSpan.physical_iff hv).mp he))
  · intro q
    induction q using Quotient.inductionOn with
    | _ ms =>
      obtain ⟨hv,hi⟩ := ms.property
      obtain ⟨blocks,valid,he⟩ := extract_valid hn hv hi
      obtain ⟨b, hb⟩ := representative_covers valid
      obtain ⟨i, rfl⟩ := (minorityAt_bijective _).2 b
      exact ⟨i, Quotient.sound (RowSpan.physical_of_code (he.trans (lift_equiv hb)).symm)⟩

end FiveQutritCodes.MarkedClassification
