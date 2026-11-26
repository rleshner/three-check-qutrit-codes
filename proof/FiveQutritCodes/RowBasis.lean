import FiveQutritCodes.Equivalence

/-! Elementary row additions and simultaneous negation generate every change of
three independent checks over the three-element field. -/
namespace FiveQutritCodes.RowBasis

open FixedSite Site Equivalence

/-- A three-by-three matrix stored by columns. -/
structure Matrix where
  first : Wedge
  second : Wedge
  third : Wedge
  deriving DecidableEq

def e1 : Wedge := ⟨1,0,0⟩
def e2 : Wedge := ⟨0,1,0⟩
def e3 : Wedge := ⟨0,0,1⟩

def form (v : Wedge) (a b c : Trit) : Trit := v.x*a + v.y*b + v.z*c
def apply (m : Matrix) (v : Wedge) : Wedge :=
  ⟨form v m.first.x m.second.x m.third.x,
   form v m.first.y m.second.y m.third.y,
   form v m.first.z m.second.z m.third.z⟩

/-- A square matrix is nonsingular if its only kernel vector is zero. -/
def Nonsingular (m : Matrix) := ∀ v, apply m v = zeroWedge → v = zeroWedge

inductive Move where
  | shear (s : Shear)
  | flip

def move : Move → Wedge → Wedge
  | .shear .add12, v => ⟨v.x+v.y,v.y,v.z⟩
  | .shear .add13, v => ⟨v.x+v.z,v.y,v.z⟩
  | .shear .add21, v => ⟨v.x,v.y+v.x,v.z⟩
  | .shear .add23, v => ⟨v.x,v.y+v.z,v.z⟩
  | .shear .add31, v => ⟨v.x,v.y,v.z+v.x⟩
  | .shear .add32, v => ⟨v.x,v.y,v.z+v.y⟩
  | .flip, v => minus v

def onColumns (f : Wedge → Wedge) (m : Matrix) : Matrix :=
  ⟨f m.first, f m.second, f m.third⟩

private theorem form_add (v : Wedge) (a b c d e f : Trit) :
    form v (a+d) (b+e) (c+f) = form v a b c + form v d e f := by
  have mul_add : ∀ x y z : Trit, x*(y+z) = x*y + x*z := by decide
  have rearrange : ∀ i j k l o p : Trit, (i+l)+(j+o)+(k+p) = i+j+k+(l+o+p) := by decide
  simp only [form, mul_add, rearrange]

private theorem form_neg (v : Wedge) (a b c : Trit) :
    form v (0-a) (0-b) (0-c) = 0 - form v a b c := by
  have mul_neg : ∀ x y : Trit, x*(0-y) = 0 - x*y := by decide
  have neg_add : ∀ x y z : Trit, (0-x)+(0-y)+(0-z) = 0 - (x+y+z) := by decide
  simp only [form, mul_neg, neg_add]

theorem apply_move (u : Move) (m : Matrix) (v : Wedge) :
    apply (onColumns (move u) m) v = move u (apply m v) := by
  cases u with
  | shear s => cases s <;> simp [apply, onColumns, move, form_add]
  | flip => simp [apply, onColumns, move, minus, form_neg]

def run : List Move → Wedge → Wedge
  | [], v => v
  | h :: t, v => run t (move h v)

private theorem run_append (a b : List Move) (v : Wedge) :
    run (a ++ b) v = run b (run a v) := by
  induction a generalizing v with
  | nil => rfl
  | cons h t ih => exact ih (move h v)

private theorem move_kernel (u : Move) (v : Wedge) :
    move u v = zeroWedge ↔ v = zeroWedge := by
  obtain ⟨x,y,z⟩ := v
  cases u with
  | shear s => cases s <;> revert x y z <;> decide
  | flip => revert x y z; decide

private theorem run_kernel (w : List Move) (v : Wedge) :
    run w v = zeroWedge ↔ v = zeroWedge := by
  induction w generalizing v with
  | nil => rfl
  | cons h t ih => exact (ih _).trans (move_kernel _ _)

theorem apply_run (w : List Move) (m : Matrix) (v : Wedge) :
    apply (onColumns (run w) m) v = run w (apply m v) := by
  induction w generalizing m with
  | nil => rfl
  | cons h t ih => exact (ih (onColumns (move h) m)).trans (congrArg (run t) (apply_move h m v))

private theorem nonsingular_run (h : Nonsingular m) (w : List Move) :
    Nonsingular (onColumns (run w) m) := by
  intro v hv
  exact h v ((run_kernel _ _).mp ((apply_run w m v) ▸ hv))

/-- A signed quarter-turn squared flips both selected coordinates. -/
private def flipPair (i j : Shear) : List Move :=
  let turn := [Move.shear i, .shear j, .shear j, .shear i]
  turn ++ turn

/-- Clear a coordinate using a pivot equal to one. -/
private def clear (s : Shear) (v : Trit) : List Move :=
  List.replicate (if v = 0 then 0 else if v = 1 then 2 else 1) (.shear s)

def firstWord (v : Wedge) : List Move :=
  let pivot := if v.x != 0 then [] else if v.y != 0 then [.shear .add12] else [.shear .add13]
  let sign := if (run pivot v).x == 2 then [.flip] else []
  let w := pivot ++ sign
  let u := run w v
  w ++ clear .add21 u.y ++ clear .add31 u.z

def secondWord (v : Wedge) : List Move :=
  let pivot := if v.y != 0 then [] else [.shear .add23]
  let sign := if (run pivot v).y == 2 then flipPair .add23 .add32 else []
  let w := pivot ++ sign
  let u := run w v
  w ++ clear .add12 u.x ++ clear .add32 u.z

def thirdWord (v : Wedge) : List Move :=
  let w := if v.z == 2 then .flip :: flipPair .add12 .add21 else []
  let u := run w v
  w ++ clear .add13 u.x ++ clear .add23 u.y

theorem first_scaled (v : Wedge) (h : v ≠ zeroWedge) : run (firstWord v) v = e1 := by
  obtain ⟨x,y,z⟩ := v
  revert h x y z
  decide

theorem second_scaled (v : Wedge) (h : v.y ≠ 0 ∨ v.z ≠ 0) :
    run (secondWord v) v = e2 ∧ run (secondWord v) e1 = e1 := by
  obtain ⟨x,y,z⟩ := v
  revert h x y z
  decide

theorem third_scaled (v : Wedge) (h : v.z ≠ 0) :
    run (thirdWord v) v = e3 ∧ run (thirdWord v) e1 = e1 ∧ run (thirdWord v) e2 = e2 := by
  obtain ⟨x,y,z⟩ := v
  revert h x y z
  decide

private theorem first_nonzero (m : Matrix) (h : Nonsingular m) : m.first ≠ zeroWedge := by
  intro hz
  have law : apply m e1 = m.first := by
    have tab : ∀ a b c : Trit, form e1 a b c = a := by decide
    simp [apply, tab]
  have bad := h e1 (law.trans hz)
  exact (by decide : e1 ≠ zeroWedge) bad

private theorem second_off_axis (m : Matrix) (h : Nonsingular m) (ha : m.first = e1) :
    m.second.y ≠ 0 ∨ m.second.z ≠ 0 := by
  by_cases hy : m.second.y = 0
  · right
    intro hz
    let v : Wedge := ⟨0-m.second.x,1,0⟩
    have law : ∀ a b : Trit, form ⟨0-a,1,0⟩ 1 a b = 0 := by decide
    have triv : ∀ a b : Trit, form ⟨0-a,1,0⟩ 0 0 b = 0 := by decide
    have hv : apply m v = zeroWedge := by simp [apply, v, ha, e1, hy, hz, law, triv, zeroWedge]
    have bad := congrArg Wedge.y (h v hv)
    exact (by decide : (1 : Trit) ≠ 0) bad
  · exact Or.inl hy

private theorem third_off_plane (m : Matrix) (h : Nonsingular m)
    (ha : m.first = e1) (hb : m.second = e2) : m.third.z ≠ 0 := by
  intro hz
  let v : Wedge := ⟨0-m.third.x, 0-m.third.y, 1⟩
  have lawX : ∀ a b : Trit, form ⟨0-a,0-b,1⟩ 1 0 a = 0 := by decide
  have lawY : ∀ a b : Trit, form ⟨0-a,0-b,1⟩ 0 1 b = 0 := by decide
  have lawZ : ∀ a b : Trit, form ⟨0-a,0-b,1⟩ 0 0 0 = 0 := by decide
  have hv : apply m v = zeroWedge := by
    simp [apply, v, ha, hb, e1, e2, hz, lawX, lawY, lawZ, zeroWedge]
  exact (by decide : (1 : Trit) ≠ 0) (congrArg Wedge.z (h v hv))

/-- Reduce the columns of any nonsingular matrix to the coordinate frame. -/
theorem normalizing_word (m : Matrix) (h : Nonsingular m) :
    ∃ w, onColumns (run w) m = ⟨e1,e2,e3⟩ := by
  let a := firstWord m.first
  let p := onColumns (run a) m
  have p1 : p.first = e1 := first_scaled _ (first_nonzero m h)
  have hp := nonsingular_run h a
  let b := secondWord p.second
  let q := onColumns (run b) p
  have bs := second_scaled p.second (second_off_axis p hp p1)
  have q1 : q.first = e1 := (congrArg (run b) p1).trans bs.2
  have q2 : q.second = e2 := bs.1
  let c := thirdWord q.third
  have cs := third_scaled q.third (third_off_plane q (nonsingular_run hp b) q1 q2)
  have r1 : run c q.first = e1 := (congrArg (run c) q1).trans cs.2.1
  have r2 : run c q.second = e2 := (congrArg (run c) q2).trans cs.2.2
  refine ⟨(a ++ b) ++ c, ?_⟩
  simp only [onColumns, run_append, Matrix.mk.injEq]
  exact ⟨r1, r2, cs.1⟩

def columnX (m : Site) : Wedge := ⟨m.first.1, m.second.1, m.third.1⟩
def columnZ (m : Site) : Wedge := ⟨m.first.2, m.second.2, m.third.2⟩
def fromColumns (x z : Wedge) : Site := ⟨(x.x,z.x), (x.y,z.y), (x.z,z.z)⟩

def mapSite (f : Wedge → Wedge) (m : Site) : Site := fromColumns (f (columnX m)) (f (columnZ m))

/-- Left multiplication of all generator blocks by a single change of row basis. -/
def changeBasis (m : Matrix) := mapSite (apply m)

private theorem move_equiv (u : Move) (xs : List Site) : CodeEquiv xs (xs.map (mapSite (move u))) := by
  cases u with
  | flip => exact .neg _
  | shear s =>
    have ident : mapSite (move (.shear s)) = changeRows s := by cases s <;> rfl
    rw [ident]
    exact .shear s xs

private theorem run_equiv (w : List Move) (xs : List Site) :
    CodeEquiv xs (xs.map (mapSite (run w))) := by
  induction w generalizing xs with
  | nil =>
    have e : mapSite (run []) = id := rfl
    rw [e, List.map_id_fun]
    exact .refl _
  | cons h t ih =>
    have h₁ := move_equiv h xs
    have h₂ := ih (xs.map (mapSite (move h)))
    exact h₁.trans (by simpa only [List.map_map] using h₂)

private theorem identity_apply (v : Wedge) : apply ⟨e1,e2,e3⟩ v = v := by
  obtain ⟨x,y,z⟩ := v
  revert x y z
  decide

/-- The generated equivalence allows every invertible change of check basis. -/
theorem change_basis_equivalent (m : Matrix) (h : Nonsingular m) (xs : List Site) :
    CodeEquiv xs (xs.map (changeBasis m)) := by
  obtain ⟨w, hw⟩ := normalizing_word m h
  have acts (v : Wedge) : run w (apply m v) = v := by
    rw [← apply_run, hw, identity_apply]
  have inv (s : Site) : mapSite (run w) (changeBasis m s) = s := by
    change fromColumns (run w (apply m (columnX s))) (run w (apply m (columnZ s))) = s
    rw [acts, acts]
    rfl
  have hrev := run_equiv w (xs.map (changeBasis m))
  have eq : (xs.map (changeBasis m)).map (mapSite (run w)) = xs := by
    simp only [List.map_map]
    exact (List.map_congr_left (g := id) (fun s _ => inv s)).trans (by simp)
  rw [eq] at hrev
  exact hrev.symm

/-- Build a change of basis from the three new check coefficient rows. -/
def fromRows (a b c : Wedge) : Matrix :=
  ⟨⟨a.x,b.x,c.x⟩, ⟨a.y,b.y,c.y⟩, ⟨a.z,b.z,c.z⟩⟩

theorem changeBasis_fromRows (a b c : Wedge) (s : Site) :
    changeBasis (fromRows a b c) s = ⟨combine a s, combine b s, combine c s⟩ := by
  have comm : ∀ x y : Trit, x * y = y * x := by decide
  simp [changeBasis, fromRows, mapSite, fromColumns, columnX, columnZ, apply, form, combine, comm]

/-- Complete a specified nonzero first coefficient row with two coordinate rows. -/
def completeFirst (u : Wedge) : Matrix :=
  if u.x ≠ 0 then fromRows u e2 e3
  else if u.y ≠ 0 then fromRows u e1 e3
  else fromRows u e1 e2

theorem completeFirst_nonsingular (u : Wedge) (hu : u ≠ zeroWedge) : Nonsingular (completeFirst u) := by
  have table : ∀ a b c x y z : Trit,
      let u : Wedge := ⟨a,b,c⟩; let v : Wedge := ⟨x,y,z⟩;
      u ≠ zeroWedge → apply (completeFirst u) v = zeroWedge → v = zeroWedge := by decide
  intro v
  exact table u.x u.y u.z v.x v.y v.z hu

theorem completeFirst_first (u : Wedge) (s : Site) :
    (changeBasis (completeFirst u) s).first = combine u s := by
  unfold completeFirst
  split <;> first | rw [changeBasis_fromRows] | (split <;> rw [changeBasis_fromRows])

end FiveQutritCodes.RowBasis
