import FiveQutritCodes.Site

/-! Symplectic commutation and detection of single-site Paulis for three check rows. -/
namespace FiveQutritCodes.Checks

open FixedSite Site

/-- The exponent of the local Pauli commutator. -/
def localPairing (u v : Row) : Trit := u.1 * v.2 - u.2 * v.1

/-- Symplectic pairing of two full checks, given by their rows at each site. -/
def checkPairing (u v : Site.Site → Row) : List Site.Site → Trit
  | [] => 0
  | s :: sites => localPairing (u s) (v s) + checkPairing u v sites

def zeroWedge : Wedge := ⟨0, 0, 0⟩

def add (v w : Wedge) : Wedge := ⟨v.x + w.x, v.y + w.y, v.z + w.z⟩

def wedgeSum : List Wedge → Wedge
  | [] => zeroWedge
  | w :: ws => add w (wedgeSum ws)

theorem signed_minors_eq_check_pairings (sites : List Site.Site) :
    wedgeSum (sites.map wedge) =
      ⟨checkPairing Site.Site.second Site.Site.third sites,
       checkPairing Site.Site.third Site.Site.first sites,
       checkPairing Site.Site.first Site.Site.second sites⟩ := by
  induction sites with
  | nil => rfl
  | cons s sites ih => simp only [List.map_cons, wedgeSum, ih, checkPairing]; rfl

/-- The three pairwise commutators, using the cyclic order of signed minors. -/
def PairwiseCommuting (sites : List Site.Site) : Prop :=
  checkPairing Site.Site.first Site.Site.second sites = 0 ∧
  checkPairing Site.Site.second Site.Site.third sites = 0 ∧
  checkPairing Site.Site.third Site.Site.first sites = 0

theorem pairwise_commuting_iff_wedge_sum_zero (sites : List Site.Site) :
    PairwiseCommuting sites ↔ wedgeSum (sites.map wedge) = zeroWedge := by
  rw [signed_minors_eq_check_pairings]
  simp only [PairwiseCommuting, zeroWedge, Wedge.mk.injEq]
  exact ⟨fun ⟨a,b,c⟩ => ⟨b,c,a⟩, fun ⟨b,c,a⟩ => ⟨a,b,c⟩⟩

/-- Syndromes are ordered by check row. Zero means commutation with all three. -/
def syndrome (s : Site.Site) (p : Row) : Wedge :=
  ⟨localPairing s.first p, localPairing s.second p, localPairing s.third p⟩

theorem syndrome_kernel_trivial_iff_wedge_ne_zero (s : Site.Site) :
    (∀ p : Row, syndrome s p = zeroWedge → p = (0, 0)) ↔ wedge s ≠ zeroWedge := by
  have table : ∀ a b c d e f : Trit, let s : Site.Site := ⟨(a,b), (c,d), (e,f)⟩;
      (∀ x z : Trit, syndrome s (x,z) = zeroWedge → (x,z) = (0,0)) ↔
        wedge s ≠ zeroWedge := by decide
  have h := table s.first.1 s.first.2 s.second.1 s.second.2 s.third.1 s.third.2
  exact ⟨fun hp => h.mp (fun x z => hp (x,z)),
    fun hw ⟨x,z⟩ => h.mpr hw x z⟩

/-- The local test must hold at every site of a code of arbitrary length. -/
theorem no_commuting_single_site_iff (sites : List Site.Site) :
    (∀ s ∈ sites, ∀ p : Row, syndrome s p = zeroWedge → p = (0, 0)) ↔
      ∀ s ∈ sites, wedge s ≠ zeroWedge := by
  exact ⟨fun h s hs => (syndrome_kernel_trivial_iff_wedge_ne_zero s).mp (h s hs),
    fun h s hs => (syndrome_kernel_trivial_iff_wedge_ne_zero s).mpr (h s hs)⟩

/-- A full Pauli is specified by a local label paired with each site block. -/
def fullSyndrome : List (Site.Site × Row) → Wedge
  | [] => zeroWedge
  | (s,p) :: others => add (syndrome s p) (fullSyndrome others)

def identityLabels (sites : List Site.Site) : List (Site.Site × Row) :=
  sites.map fun s => (s, (0,0))

private theorem syndrome_zero (s : Site.Site) : syndrome s (0,0) = zeroWedge := by
  have h : ∀ a b : Trit, a * 0 - b * 0 = 0 := by decide
  simp only [syndrome, localPairing, zeroWedge, h]

private theorem zero_add (v : Wedge) : add zeroWedge v = v := by
  have h : ∀ a : Trit, 0+a = a := by decide
  simp only [add, zeroWedge, h]

private theorem add_zero (v : Wedge) : add v zeroWedge = v := by
  have h : ∀ a : Trit, a+0 = a := by decide
  simp only [add, zeroWedge, h]

private theorem identity_syndrome (sites : List Site.Site) :
    fullSyndrome (identityLabels sites) = zeroWedge := by
  induction sites with
  | nil => rfl
  | cons s sites ih =>
    change add (syndrome s (0,0)) (fullSyndrome (identityLabels sites)) = zeroWedge
    rw [syndrome_zero, zero_add, ih]

theorem single_site_full_syndrome (before after : List Site.Site) (s : Site.Site) (p : Row) :
    fullSyndrome (identityLabels before ++ (s,p) :: identityLabels after) = syndrome s p := by
  induction before with
  | nil =>
    change add (syndrome s p) (fullSyndrome (identityLabels after)) = _
    rw [identity_syndrome, add_zero]
  | cons t before ih =>
    change add (syndrome t (0,0))
      (fullSyndrome (identityLabels before ++ (s,p) :: identityLabels after)) = _
    rw [syndrome_zero, zero_add, ih]

/-- Every full Pauli supported at one site has a nonzero syndrome unless it is the identity
if and only if every site of the code has a nonzero signed minor. -/
theorem single_site_detection_iff (sites : List Site.Site) :
    (∀ left s right, sites = left ++ s :: right → ∀ p : Row,
      fullSyndrome (identityLabels left ++ (s,p) :: identityLabels right) = zeroWedge →
        p = (0,0)) ↔ ∀ s ∈ sites, wedge s ≠ zeroWedge := by
  rw [← no_commuting_single_site_iff]
  constructor
  · intro detect s hs p hp
    obtain ⟨left, right, split⟩ := List.mem_iff_append.mp hs
    exact detect left s right split p ((single_site_full_syndrome left right s p).trans hp)
  · rintro detect left s right rfl p hp
    exact detect s List.mem_append_cons_self p
      ((single_site_full_syndrome left right s p).symm.trans hp)

end FiveQutritCodes.Checks
