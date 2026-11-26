import FiveQutritCodes.FixedSite

/-! The three signed minors of a rank-two site determine its local Clifford orbit. -/
namespace FiveQutritCodes.Site

open FixedSite

abbrev Row := Trit × Trit

structure Site where
  first : Row
  second : Row
  third : Row
  deriving DecidableEq

def pair (u v : Row) : Block := ⟨u.1, u.2, v.1, v.2⟩

structure Wedge where
  x : Trit
  y : Trit
  z : Trit
  deriving DecidableEq

def wedge (m : Site) : Wedge :=
  ⟨det (pair m.second m.third), det (pair m.third m.first), det (pair m.first m.second)⟩

def actRow (r : Row) (g : Block) : Row :=
  (r.1 * g.a + r.2 * g.c, r.1 * g.b + r.2 * g.d)

def act (m : Site) (g : Block) : Site :=
  ⟨actRow m.first g, actRow m.second g, actRow m.third g⟩

/-- Use a nonzero minor as the pivot for the local change of coordinates. -/
def pivot (m : Site) : Block :=
  let w := wedge m
  if w.z ≠ 0 then pair m.first m.second
  else if w.x ≠ 0 then pair m.second m.third
  else pair m.third m.first

def canonical (w : Wedge) : Site :=
  if w.z ≠ 0 then ⟨(1, 0), (0, w.z), (0 - w.z * w.x, 0 - w.y)⟩
  else if w.x ≠ 0 then ⟨(0 - w.x * w.y, 0 - w.z), (1, 0), (0, w.x)⟩
  else ⟨(0, w.y), (0 - w.y * w.z, 0 - w.x), (1, 0)⟩

/-- Every nonzero signed area actually comes from a site. -/
theorem wedge_canonical (w : Wedge) (h : w ≠ ⟨0,0,0⟩) : wedge (canonical w) = w := by
  have law : ∀ x y z : Trit, let w : Wedge := ⟨x,y,z⟩;
    w ≠ ⟨0,0,0⟩ → wedge (canonical w) = w := by decide
  exact law w.x w.y w.z h

def minus (w : Wedge) : Wedge := ⟨0 - w.x, 0 - w.y, 0 - w.z⟩

/-- Linear combination of the three stabilizer checks at a single physical site. -/
def combine (u : Wedge) (m : Site) : Row :=
  (u.x * m.first.1 + u.y * m.second.1 + u.z * m.third.1,
   u.x * m.first.2 + u.y * m.second.2 + u.z * m.third.2)

set_option maxHeartbeats 1800000 in
theorem relation_at_site (m : Site) (h : wedge m ≠ ⟨0,0,0⟩) (u : Wedge)
    (hu : u ≠ ⟨0,0,0⟩) :
    combine u m = (0,0) ↔ u = wedge m ∨ u = minus (wedge m) := by
  have law : ∀ a b c d e f i j k : Trit,
    let m : Site := ⟨(a,b),(c,d),(e,f)⟩; let u : Wedge := ⟨i,j,k⟩;
    wedge m ≠ ⟨0,0,0⟩ → u ≠ ⟨0,0,0⟩ →
    (combine u m = (0,0) ↔ u = wedge m ∨ u = minus (wedge m)) := by decide
  exact law m.first.1 m.first.2 m.second.1 m.second.2 m.third.1 m.third.2
    u.x u.y u.z h hu

/-- Three check rows are dependent exactly when all their wedges have one common
normal direction. The criterion applies to any number of sites with nonzero wedges. -/
theorem row_dependence_iff (sites : List Site) (full : ∀ m ∈ sites, wedge m ≠ ⟨0,0,0⟩) :
    (∃ u : Wedge, u ≠ ⟨0,0,0⟩ ∧ ∀ m ∈ sites, combine u m = (0,0)) ↔
    (∃ u : Wedge, u ≠ ⟨0,0,0⟩ ∧ ∀ m ∈ sites, u = wedge m ∨ u = minus (wedge m)) := by
  constructor <;> rintro ⟨u, hu, h⟩ <;> refine ⟨u, hu, fun m hm => ?_⟩
  · exact (relation_at_site m (full m hm) u hu).1 (h m hm)
  · exact (relation_at_site m (full m hm) u hu).2 (h m hm)

private theorem pair_invariant (u v : Row) (g : Block) (unit : det g = 1) :
    det (pair (actRow u g) (actRow v g)) = det (pair u v) := by
  set_option maxRecDepth 4096 in
    have law : ∀ a b c d p q r s : Trit, let g : Block := ⟨p,q,r,s⟩;
      det g = 1 → det (pair (actRow (a,b) g) (actRow (c,d) g)) = det (pair (a,b) (c,d)) := by
      decide
    exact law u.1 u.2 v.1 v.2 g.a g.b g.c g.d unit

theorem wedge_invariant (m : Site) (g : Block) (unit : det g = 1) :
    wedge (act m g) = wedge m := by
  simp only [wedge, act, pair_invariant _ _ _ unit]

theorem site_normal_form (m : Site) (h : wedge m ≠ ⟨0,0,0⟩) :
    det (localChange (pivot m)) = 1 ∧ act m (localChange (pivot m)) = canonical (wedge m) := by
  have law : ∀ a b c d e f : Trit, let m : Site := ⟨(a,b),(c,d),(e,f)⟩;
    wedge m ≠ ⟨0,0,0⟩ → det (localChange (pivot m)) = 1 ∧
      act m (localChange (pivot m)) = canonical (wedge m) := by decide
  exact law m.first.1 m.first.2 m.second.1 m.second.2 m.third.1 m.third.2 h

/-- Equal nonzero wedges are equivalent to sharing a representative under independent
local symplectic coordinate changes. -/
theorem same_wedge_iff_common_form (a b : Site) (h : wedge a ≠ ⟨0,0,0⟩) :
    wedge a = wedge b ↔ ∃ g k : Block, det g = 1 ∧ det k = 1 ∧ act a g = act b k := by
  constructor
  · intro eq
    have ha := site_normal_form a h
    have hb := site_normal_form b (eq ▸ h)
    exact ⟨_, _, ha.1, hb.1, ha.2.trans ((congrArg canonical eq).trans hb.2.symm)⟩
  · rintro ⟨g, k, hg, hk, eq⟩
    exact (wedge_invariant a g hg).symm.trans ((congrArg wedge eq).trans (wedge_invariant b k hk))

end FiveQutritCodes.Site
