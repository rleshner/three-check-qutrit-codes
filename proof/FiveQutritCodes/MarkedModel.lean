import FiveQutritCodes.Impure
import FiveQutritCodes.GeneralFixed

/-! The physical fixed qutrit and its two-check factor at arbitrary length. -/
namespace FiveQutritCodes.MarkedModel

open FixedSite Site Checks Model Impure Equivalence

def embedBlock (b : Block) : Site.Site := ⟨(0,0), (b.a,b.b), (b.c,b.d)⟩

def marked (xs : List Block) : List Site.Site := marker :: xs.map embedBlock

theorem wedge_embed (b : Block) : wedge (embedBlock b) = ⟨det b,0,0⟩ := by
  rcases b with ⟨a,b,c,d⟩; revert a b c d; decide

private theorem tail_sum (xs : List Block) :
    wedgeSum ((xs.map embedBlock).map wedge) = ⟨GeneralFixed.commutator (xs.map det),0,0⟩ := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, wedgeSum, ih, wedge_embed, add, GeneralFixed.commutator]
    rfl

theorem marked_commutes (xs : List Block) :
    PairwiseCommuting (marked xs) ↔ GeneralFixed.commutator (xs.map det) = 0 := by
  rw [pairwise_commuting_iff_wedge_sum_zero]
  simp only [marked, List.map_cons, wedgeSum, tail_sum]
  change (⟨0 + _,0,0⟩ : Wedge) = ⟨0,0,0⟩ ↔ _
  simp [Wedge.mk.injEq, Fin.zero_add]

private theorem first_only (v : Trit) (m : Block) :
    combine ⟨v,0,0⟩ (embedBlock m) = (0,0) := by
  rcases m with ⟨a,b,c,d⟩; revert v a b c d; decide

private theorem zero_combine (s : Site.Site) : combine Checks.zeroWedge s = (0,0) := by
  apply Prod.ext <;> simp [combine, Checks.zeroWedge] <;> grind

theorem marked_eligible {m : Nat} {xs : List Block} (hm : 0 < m) (hv : GeneralFixed.Valid m xs) :
    EligibleAt (m+1) (marked xs) := by
  obtain ⟨len, inv, comm⟩ := hv
  refine ⟨by simp [marked,len], (marked_commutes xs).mpr comm, ?_, ?_⟩
  · rintro ⟨u, ne, kills⟩
    have hx : xs ≠ [] := by rintro rfl; simp at len; omega
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil xs hx
    have killM := kills marker List.mem_cons_self
    have killB := kills (embedBlock b) (List.mem_cons_of_mem marker (List.mem_map_of_mem hb))
    apply ne
    have ends : ∀ a b c d i j k : Trit, let r : Block := ⟨a,b,c,d⟩;
        let u : Wedge := ⟨i,j,k⟩; det r ≠ 0 → combine u marker = (0,0) →
        combine u (embedBlock r) = (0,0) → u = Checks.zeroWedge := by decide
    exact ends b.a b.b b.c b.d u.x u.y u.z (inv b hb) killM killB
  · intro pre s post split p syn
    cases pre with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj split
      have ok : ∀ x z : Trit, syndrome marker (x,z) = Checks.zeroWedge →
          combine ⟨x,0,0⟩ marker = (x,z) := by decide
      refine ⟨⟨p.1,0,0⟩,rfl,ok p.1 p.2 syn,?_⟩
      simp [List.map_map, Function.comp_def, first_only]
    | cons t pre =>
      have tail := (List.cons.inj split).2
      have mem : s ∈ xs.map embedBlock := tail ▸ List.mem_append_cons_self
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
      have nz : wedge (embedBlock b) ≠ Checks.zeroWedge := by
        rw [wedge_embed]; exact fun h => inv b hb (congrArg Wedge.x h)
      have hp := (syndrome_kernel_trivial_iff_wedge_ne_zero _).mpr nz p syn
      exact ⟨Checks.zeroWedge, by simp [zero_combine], (zero_combine _).trans hp.symm,
        by simp [zero_combine]⟩

private theorem embed_mul (b g : Block) : act (embedBlock b) g = embedBlock (mul b g) := by
  simp [act, actRow, embedBlock, mul, Fin.zero_mul]

private theorem embed_local {xs ys : List Block} (h : GeneralFixed.Local xs ys) :
    LocalChanges (xs.map embedBlock) (ys.map embedBlock) := by
  induction h with
  | nil => exact .nil
  | cons b g hg _ ih => simpa only [List.map_cons, embed_mul] using LocalChanges.cons (embedBlock b) g hg ih

private def rowMap (r : Block) : RowBasis.Matrix :=
  RowBasis.fromRows RowBasis.e1 ⟨0,r.a,r.b⟩ ⟨0,r.c,r.d⟩

private theorem rowMap_valid (r : Block) (h : det r ≠ 0) : RowBasis.Nonsingular (rowMap r) := by
  rcases r with ⟨a,b,c,d⟩
  rintro ⟨x,y,z⟩
  revert a b c d x y z
  decide

private theorem rowMap_marker (r : Block) : RowBasis.changeBasis (rowMap r) marker = marker := by
  rcases r with ⟨a,b,c,d⟩; revert a b c d; decide

private theorem rowMap_embed (r b : Block) :
    RowBasis.changeBasis (rowMap r) (embedBlock b) = embedBlock (mul r b) := by
  rw [rowMap, RowBasis.changeBasis_fromRows]
  cases r; cases b
  simp [embedBlock, combine, RowBasis.e1, mul, Fin.zero_mul, Fin.mul_zero,
    Fin.zero_add, Fin.add_zero]

theorem lift_equiv {xs ys : List Block} (he : GeneralFixed.BlockEquiv xs ys) :
    CodeEquiv (marked xs) (marked ys) := by
  induction he with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | perm hp => exact .perm (.cons marker (hp.map embedBlock))
  | localOps h =>
    exact .localOps (.cons marker (diagonal 1) (by decide) (embed_local h))
  | changeRows r hr xs =>
    simpa only [marked, List.map_cons, List.map_map, Function.comp_def, rowMap_marker, rowMap_embed] using
      RowBasis.change_basis_equivalent (rowMap r) (rowMap_valid r hr) (marked xs)

private def activeBlock (t : Fin 7) : Block :=
  let a := active t
  ⟨a.second.1, a.second.2, a.third.1, a.third.2⟩

private theorem embed_active : ∀ t, embedBlock (activeBlock t) = active t := by decide

theorem extract_valid {n : Nat} {ms : List Site.Site} (hn : 4 ≤ n) (h : EligibleAt n ms)
    (impure : ∃ s ∈ ms, wedge s = Checks.zeroWedge) :
    ∃ xs : List Block, GeneralFixed.Valid (n-1) xs ∧ CodeEquiv ms (marked xs) := by
  obtain ⟨ts,he⟩ := split_fixed_site h impure
  let xs := ts.map activeBlock
  have eqn : marked xs = marker :: ts.map active := by simp [xs, marked, List.map_map, Function.comp_def, embed_active]
  have eligible := (RowSpan.eligible_equiv he).mp h
  have nonzero := active_invertible hn eligible
  refine ⟨xs, ⟨?_, ?_, (marked_commutes xs).mp (eqn ▸ eligible.2.1)⟩, eqn ▸ he⟩
  · have size := eligible.1
    simp only [List.length_cons, List.length_map] at size
    simp only [xs, List.length_map]; omega
  · intro b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    have table : ∀ t : Fin 7, 5 ≤ t.val → det (activeBlock t) ≠ 0 := by decide
    exact table t (nonzero t ht)

end FiveQutritCodes.MarkedModel
