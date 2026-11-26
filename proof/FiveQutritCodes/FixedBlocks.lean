import FiveQutritCodes.Checks
import FiveQutritCodes.RowBasis

/-! Normalize a marked one-site check and the four remaining two-check blocks. -/
namespace FiveQutritCodes.Impure

open Site FixedSite Equivalence Checks
open RowBasis (changeBasis fromRows e1 e2 e3 Nonsingular)

/-- The first generator is X on the marked site. -/
def marker : Site := ⟨(1,0),(0,0),(0,0)⟩

/-- The seven local orbits of a two-row block: zero, four possible column
lines, and the two nonzero determinants. The first check vanishes off the marker. -/
def active (t : Fin 7) : Site :=
  match t.val with
  | 0 => ⟨(0,0),(0,0),(0,0)⟩
  | 1 => ⟨(0,0),(1,0),(0,0)⟩
  | 2 => ⟨(0,0),(0,0),(1,0)⟩
  | 3 => ⟨(0,0),(1,0),(1,0)⟩
  | 4 => ⟨(0,0),(1,0),(2,0)⟩
  | 5 => ⟨(0,0),(1,0),(0,1)⟩
  | _ => ⟨(0,0),(1,0),(0,2)⟩

def fixedRep : List Site := [marker, active 5, active 5, active 6, active 6]

theorem local_marker (p : Row) (hp : p ≠ (0,0)) :
    ∃ g : Block, det g = 1 ∧ act ⟨p,(0,0),(0,0)⟩ g = marker := by
  have tab : ∀ x z : Trit, (x,z) ≠ (0,0) → ∃ a b c d : Trit,
      let g : Block := ⟨a,b,c,d⟩
      det g = 1 ∧ act ⟨(x,z),(0,0),(0,0)⟩ g = marker := by decide
  rcases tab p.1 p.2 hp with ⟨a,b,c,d,h⟩
  exact ⟨_,h⟩

set_option maxHeartbeats 3000000 in
theorem local_active (s : Site) (h : s.first = (0,0)) :
    ∃ t : Fin 7, ∃ g : Block, det g = 1 ∧ act s g = active t := by
  have table : ∀ a b c d : Trit, ∃ t : Fin 7, ∃ p q r v : Trit,
      let g : Block := ⟨p,q,r,v⟩
      det g = 1 ∧ act ⟨(0,0),(a,b),(c,d)⟩ g = active t := by decide
  obtain ⟨f,⟨a,b⟩,⟨c,d⟩⟩ := s
  change f = (0,0) at h
  subst f
  obtain ⟨t,p,q,r,v,hg⟩ := table a b c d
  exact ⟨t,_,hg⟩

theorem local_active_list (ms : List Site) (h : ∀ s ∈ ms, s.first = (0,0)) :
    ∃ ts : List (Fin 7), LocalChanges ms (ts.map active) := by
  induction ms with
  | nil => exact ⟨[], .nil⟩
  | cons m ms ih =>
    obtain ⟨t,g,hg,eq⟩ := local_active m (h m (by simp))
    obtain ⟨ts,hrest⟩ := ih (fun s hs => h s (by simp [hs]))
    exact ⟨t::ts, by simpa only [List.map_cons, eq] using LocalChanges.cons m g hg hrest⟩

private def coefficient (p q : Row) : Trit :=
  if p.1 ≠ 0 then p.1*q.1 else p.2*q.2

/-- Subtract the suitable multiples of the first check from the other two. -/
def clear (s : Site) : RowBasis.Matrix :=
  fromRows e1 ⟨0 - coefficient s.first s.second,1,0⟩
              ⟨0 - coefficient s.first s.third,0,1⟩

theorem clear_valid (s : Site) : Nonsingular (clear s) := by
  have tab : ∀ a b x y z : Trit,
      RowBasis.apply (fromRows e1 ⟨0-a,1,0⟩ ⟨0-b,0,1⟩) ⟨x,y,z⟩ = Checks.zeroWedge →
      (⟨x,y,z⟩ : Wedge) = Checks.zeroWedge := by decide
  rintro ⟨x,y,z⟩
  exact tab _ _ x y z

theorem clear_marker (s : Site) (h : s.first ≠ (0,0))
    (h12 : localPairing s.first s.second = 0) (h31 : localPairing s.third s.first = 0) :
    changeBasis (clear s) s = ⟨s.first,(0,0),(0,0)⟩ := by
  have tab : ∀ a b c d e f : Trit, let t : Site := ⟨(a,b),(c,d),(e,f)⟩;
    t.first ≠ (0,0) → localPairing t.first t.second = 0 → localPairing t.third t.first = 0 →
    changeBasis (clear t) t = ⟨t.first,(0,0),(0,0)⟩ := by decide
  exact tab s.first.1 s.first.2 s.second.1 s.second.2 s.third.1 s.third.2 h h12 h31

theorem clear_rest (s t : Site) (h : t.first = (0,0)) :
    (changeBasis (clear s) t).first = (0,0) := by
  rw [clear, RowBasis.changeBasis_fromRows]
  change combine e1 t = (0,0)
  obtain ⟨f,⟨a,b⟩,⟨c,d⟩⟩ := t
  change f = (0,0) at h
  subst f
  revert a b c d
  decide

theorem pairings_at_marker (m : Site) (ms : List Site) (h : ∀ s ∈ ms, s.first = (0,0))
    (hc : PairwiseCommuting (m::ms)) :
    localPairing m.first m.second = 0 ∧ localPairing m.third m.first = 0 := by
  have rest : checkPairing Site.first Site.second ms = 0 ∧
      checkPairing Site.third Site.first ms = 0 := by
    clear hc
    induction ms with
    | nil => exact ⟨rfl, rfl⟩
    | cons s ss ih =>
      have p := h s (by simp)
      have step := ih (fun u hu => h u (by simp [hu]))
      obtain ⟨f,⟨a,b⟩,⟨c,d⟩⟩ := s
      change f = (0,0) at p
      subst f
      have z : ∀ a b : Trit, localPairing (0,0) (a,b) = 0 ∧ localPairing (a,b) (0,0) = 0 := by decide
      simp [checkPairing, z a b, z c d, step]
  simpa only [PairwiseCommuting, checkPairing, rest.1, rest.2, Fin.add_zero] using And.intro hc.1 hc.2.2

def activeCombine (i j : Trit) (a : Fin 7) : Row := combine ⟨0,i,j⟩ (active a)

theorem active_combine (u : Wedge) (a : Fin 7) :
    combine u (active a) = activeCombine u.y u.z a := by
  have tab : ∀ a : Fin 7, ∀ x y z : Trit,
      combine ⟨x,y,z⟩ (active a) = activeCombine y z a := by decide
  exact tab a u.x u.y u.z

/-- A singular site in canonical coordinates always commutes with X. -/
theorem singular_single (a : Fin 7) (ha : a.val < 5) :
    syndrome (active a) (1,0) = Checks.zeroWedge := by
  have h : ∀ t : Fin 7, t.val < 5 → syndrome (active t) (1,0) = Checks.zeroWedge := by decide
  exact h a ha

def Test (a b c d : Fin 7) : Prop :=
  a.val < 5 → ∃ i j : Trit,
    activeCombine i j a = (1,0) ∧ activeCombine i j b = (0,0) ∧
    activeCombine i j c = (0,0) ∧ activeCombine i j d = (0,0)

instance (a b c d : Fin 7) : Decidable (Test a b c d) := by unfold Test; infer_instance

set_option maxHeartbeats 2000000 in
/-- All four active sites must pass their single-site check, while the second
and third checks must commute. These necessary conditions already force normal form. -/
theorem pattern : ∀ a b c d : Fin 7,
    Test a b c d → Test b a c d → Test c a b d → Test d a b c →
    checkPairing Site.second Site.third [marker, active a, active b, active c, active d] = 0 →
    [a,b,c,d].Perm [5,5,6,6] := by decide

end FiveQutritCodes.Impure
