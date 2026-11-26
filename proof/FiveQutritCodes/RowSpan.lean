import FiveQutritCodes.RowInvariant
import FiveQutritCodes.ModelInvariant

/-! Independent generator triples for the same phase-free Pauli row space
describe equivalent codes. The proof also works when span equality is given as
containment of the three rows of one presentation in the span of the other. -/
namespace FiveQutritCodes.RowSpan

open FixedSite Site RowBasis Model Equivalence

def dot (u v : Wedge) : Trit := u.x*v.x + u.y*v.y + u.z*v.z

def transpose (m : Matrix) : Matrix := fromRows m.first m.second m.third

private theorem pairing_transpose (m : Matrix) (u v : Wedge) :
    dot u (apply m v) = dot (apply (transpose m) u) v := by
  letI : Std.Associative (fun a b : Trit => a+b) := ⟨by decide⟩
  letI : Std.Commutative (fun a b : Trit => a+b) := ⟨by decide⟩
  letI : Std.Associative (fun a b : Trit => a*b) := ⟨by decide⟩
  letI : Std.Commutative (fun a b : Trit => a*b) := ⟨by decide⟩
  have distrib : ∀ a b c : Trit, a*(b+c) = a*b+a*c := by decide
  have distrib' : ∀ a b c : Trit, (a+b)*c = a*c+b*c := by decide
  simp only [dot, apply, form, transpose, fromRows, distrib, distrib']
  ac_rfl

private theorem move_injective (op : Move) : Function.Injective (move op) := by
  intro a b h
  obtain ⟨i,j,k⟩ := a
  obtain ⟨r,s,t⟩ := b
  cases op with
  | shear sh => cases sh <;> revert h i j k r s t <;> decide
  | flip => revert h i j k r s t; decide

private theorem run_injective (ops : List Move) : Function.Injective (run ops) := by
  induction ops with
  | nil => exact fun _ _ h => h
  | cons op ops ih => exact fun _ _ h => move_injective op (ih h)

private theorem nonsingular_surjective (m : Matrix) (h : Nonsingular m) :
    Function.Surjective (apply m) := by
  obtain ⟨w, hw⟩ := normalizing_word m h
  have idn (v : Wedge) : run w (apply m v) = v := by
    rw [← apply_run, hw]
    obtain ⟨a,b,c⟩ := v
    revert a b c
    decide
  exact fun v => ⟨run w v, run_injective w (idn _)⟩

private theorem nonsingular_transpose (m : Matrix) (h : Nonsingular m) :
    Nonsingular (transpose m) := by
  intro v hv
  have z (x : Wedge) : dot v x = 0 := by
    obtain ⟨t, rfl⟩ := nonsingular_surjective m h x
    rw [pairing_transpose, hv]
    simp [dot, Fin.zero_mul]
  have values := And.intro (z e1) (And.intro (z e2) (z e3))
  clear hv z h m
  obtain ⟨a,b,c⟩ := v
  revert values a b c
  decide

/-- A physical row is the list of Pauli labels of a linear combination of the checks. -/
def word (ms : List Site.Site) (u : Wedge) : List Row := ms.map (combine u)

theorem combine_changeBasis (u : Wedge) (m : Matrix) (s : Site.Site) :
    combine u (changeBasis m s) = combine (apply (transpose m) u) s := by
  change (dot u (apply m (columnX s)),dot u (apply m (columnZ s))) =
    (dot (apply (transpose m) u) (columnX s),dot (apply (transpose m) u) (columnZ s))
  rw [pairing_transpose, pairing_transpose]

private theorem combine_zero (s : Site.Site) : combine zeroWedge s = (0,0) := by
  simp [combine, Fin.zero_mul]

private theorem reconstruct {xs ys : List Site.Site} {a b c : Wedge}
    (hx : ys.map Site.Site.first = word xs a)
    (hy : ys.map Site.Site.second = word xs b)
    (hz : ys.map Site.Site.third = word xs c) :
    ys = xs.map (changeBasis (fromRows a b c)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [word]
  | cons s xs ih =>
    cases ys with
    | nil => simp [word] at hx
    | cons t ys =>
      simp only [word, List.map_cons, List.cons.injEq] at hx hy hz
      have head : t = changeBasis (fromRows a b c) s := by
        rw [changeBasis_fromRows, ←hx.1, ←hy.1, ←hz.1]
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨head, ih hx.2 hy.2 hz.2⟩

private theorem check_rows (xs : List Site.Site) :
    word xs e1 = xs.map Site.Site.first ∧
    word xs e2 = xs.map Site.Site.second ∧
    word xs e3 = xs.map Site.Site.third := by
  have laws : ∀ s : Site.Site,
      combine e1 s = s.first ∧ combine e2 s = s.second ∧ combine e3 s = s.third := by
    intro s
    simp [e1,e2,e3,combine, Fin.zero_mul, Fin.one_mul, Fin.add_zero, Fin.zero_add]
  exact ⟨List.map_congr_left (fun s _ => (laws s).1),
    List.map_congr_left (fun s _ => (laws s).2.1), List.map_congr_left (fun s _ => (laws s).2.2)⟩

/-- This relation compares actual lists of generated Pauli operators. -/
def SameSpan (xs ys : List Site.Site) : Prop :=
  ∀ p : List Row, (∃ u, word xs u = p) ↔ ∃ v, word ys v = p

theorem same_span_equivalent (xs ys : List Site.Site) (hi : Independent ys)
    (hs : SameSpan xs ys) : CodeEquiv xs ys := by
  have get (u : Wedge) : ∃ v, word ys u = word xs v := by
    obtain ⟨v, hv⟩ := (hs (word ys u)).mpr ⟨u,rfl⟩
    exact ⟨v,hv.symm⟩
  obtain ⟨a,ha⟩ := get e1
  obtain ⟨b,hb⟩ := get e2
  obtain ⟨c,hc⟩ := get e3
  have factor := reconstruct ((check_rows ys).1.symm.trans ha)
    ((check_rows ys).2.1.symm.trans hb) ((check_rows ys).2.2.symm.trans hc)
  let m := fromRows a b c
  have hh : Nonsingular (transpose m) := by
    intro u hu
    apply Classical.byContradiction
    intro h
    apply hi
    refine ⟨u, h, ?_⟩
    rw [factor]
    intro s hs
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
    change combine u (changeBasis m t) = _
    rw [combine_changeBasis, hu, combine_zero]
  have hm : Nonsingular m := nonsingular_transpose (transpose m) hh
  rw [factor]
  exact change_basis_equivalent m hm xs

private theorem move_span (op : Move) (ms : List Site.Site) :
    SameSpan ms (ms.map (mapSite (move op))) := by
  intro p
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨RowInvariant.coefficients op u, by simpa only [word, List.map_map, Function.comp_def,
      RowInvariant.combine_move] using hu⟩
  · rintro ⟨v,hv⟩
    let u := RowInvariant.inverseCoefficients op v
    have eq : RowInvariant.coefficients op u = v := RowInvariant.restored _ _
    rw [←eq] at hv
    exact ⟨u, by simpa only [word, List.map_map, Function.comp_def, RowInvariant.combine_move] using hv⟩

/-- Physical equivalence on Pauli spaces: forget the choice of stabilizer
generators, apply determinant-one local maps, and permute physical sites. -/
inductive PhysicalEquiv : List Site.Site → List Site.Site → Prop
  | refl (xs) : PhysicalEquiv xs xs
  | symm {xs ys} : PhysicalEquiv xs ys → PhysicalEquiv ys xs
  | trans {xs ys zs} : PhysicalEquiv xs ys → PhysicalEquiv ys zs → PhysicalEquiv xs zs
  | span {xs ys} : SameSpan xs ys → PhysicalEquiv xs ys
  | sites {xs ys} : xs.Perm ys → PhysicalEquiv xs ys
  | localOps {xs ys} : LocalChanges xs ys → PhysicalEquiv xs ys

theorem physical_of_code {xs ys} (h : CodeEquiv xs ys) : PhysicalEquiv xs ys := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | localOps h => exact .localOps h
  | perm h => exact .sites h
  | shear s xs =>
    have e : mapSite (move (.shear s)) = changeRows s := by cases s <;> rfl
    exact .span (e ▸ move_span (.shear s) xs)
  | neg xs => exact .span (move_span .flip xs)

theorem eligible_equiv {n : Nat} {xs ys} (p : CodeEquiv xs ys) : EligibleAt n xs ↔ EligibleAt n ys := by
  induction p with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | localOps h => exact eligible_local h
  | perm h => exact eligible_perm h
  | shear s xs =>
    have eq : mapSite (move (.shear s)) = changeRows s := by cases s <;> rfl
    exact eq ▸ RowInvariant.eligible_move_iff (.shear s) xs
  | neg xs => exact RowInvariant.eligible_move_iff .flip xs

private theorem reflect_physical {n : Nat} {xs ys} (p : PhysicalEquiv xs ys) :
    (EligibleAt n xs ∨ EligibleAt n ys) → CodeEquiv xs ys := by
  induction p with
  | refl => exact fun _ => .refl _
  | symm _ ih => exact fun h => (ih h.symm).symm
  | trans _ _ ih₁ ih₂ =>
    rintro (hx | hz)
    · have a := ih₁ (Or.inl hx)
      exact a.trans (ih₂ (Or.inl ((eligible_equiv a).mp hx)))
    · have b := ih₂ (Or.inr hz)
      exact (ih₁ (Or.inr ((eligible_equiv b).mpr hz))).trans b
  | localOps h => exact fun _ => .localOps h
  | sites h => exact fun _ => .perm h
  | span h =>
    rintro (hx | hy)
    · exact (same_span_equivalent _ _ hx.2.2.1 (fun p => (h p).symm)).symm
    · exact same_span_equivalent _ _ hy.2.2.1 h

/-- On valid stabilizer presentations the generated relation is exactly the
physical equivalence that identifies equal Pauli row spaces. -/
theorem physical_iff {n : Nat} {xs ys} (hx : EligibleAt n xs) : PhysicalEquiv xs ys ↔ CodeEquiv xs ys :=
  ⟨fun h => reflect_physical h (.inl hx), physical_of_code⟩

end FiveQutritCodes.RowSpan
