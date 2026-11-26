import FiveQutritCodes.MinimumDistance
import FiveQutritCodes.MarkedModel

/-! Exact minimum logical weight for three-check codes of arbitrary length. -/
namespace FiveQutritCodes.GeneralDistance

open FixedSite Site Checks Model Equivalence Distance MinimumDistance

set_option maxHeartbeats 6000000 in
/-- The syndrome planes of two rank-two blocks have a nonzero intersection. -/
private theorem cancelling_labels (a b : Site.Site) (ha : wedge a ≠ Checks.zeroWedge)
    (hb : wedge b ≠ Checks.zeroWedge) :
    ∃ p q : Row, p ≠ (0,0) ∧ q ≠ (0,0) ∧
      add (syndrome a p) (syndrome b q) = Checks.zeroWedge := by
  have normal : ∀ i j k d e f : Trit,
      let w : Wedge := ⟨i,j,k⟩; let v : Wedge := ⟨d,e,f⟩
      w ≠ Checks.zeroWedge → v ≠ Checks.zeroWedge →
      ∃ x z r t : Trit, (x,z) ≠ (0,0) ∧ (r,t) ≠ (0,0) ∧
        add (syndrome (canonical w) (x,z)) (syndrome (canonical v) (r,t)) = Checks.zeroWedge := by
    decide
  obtain ⟨x,z,r,t,hp,hq,hs⟩ := normal _ _ _ _ _ _ ha hb
  have pull (m : Site.Site) (hm : wedge m ≠ Checks.zeroWedge) (p : Row) (hp : p ≠ (0,0)) :
      ∃ p', p' ≠ (0,0) ∧ syndrome m p' = syndrome (canonical (wedge m)) p := by
    let g := localChange (pivot m)
    obtain ⟨hg, he⟩ := site_normal_form m hm
    change act m g = canonical (wedge m) at he
    have onto : ∀ a b c d x z : Trit, let g : Block := ⟨a,b,c,d⟩; det g = 1 →
        ∃ r t : Trit, actRow (r,t) g = (x,z) := by decide
    obtain ⟨r,t,hit⟩ := onto g.a g.b g.c g.d p.1 p.2 hg
    refine ⟨(r,t), ?_, ?_⟩
    · intro hz; rw [hz, Model.zero_act] at hit; exact hp hit.symm
    simpa only [he, hit] using (Model.syndrome_act m (r,t) g hg).symm
  obtain ⟨p, pne, ps⟩ := pull a ha (x,z) hp
  obtain ⟨q, qne, qs⟩ := pull b hb (r,t) hq
  exact ⟨p,q,pne,qne,by rw [ps, qs]; exact hs⟩

private theorem zero_weight (ss : List Site.Site) : weight (identityLabels ss) = 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simpa [identityLabels, weight] using ih

private theorem zero_syndrome (s : Site.Site) : syndrome s (0,0) = Checks.zeroWedge := by
  simp [syndrome,localPairing, Checks.zeroWedge, Fin.mul_zero]

private theorem combine_zero (s : Site.Site) : combine Checks.zeroWedge s = (0,0) := by
  simp [combine, Checks.zeroWedge, Fin.zero_mul]

/-- Two untouched sites prevent every nonzero combination of rows from
producing an error supported on the other two. -/
private theorem protected_pair (g h a b : Site.Site) (rest : List Site.Site)
    (separate : ∀ u, combine u g = (0,0) → combine u h = (0,0) → u = Checks.zeroWedge)
    (ha : wedge a ≠ Checks.zeroWedge) (hb : wedge b ≠ Checks.zeroWedge) :
    HasWeightTwoLogical (g :: h :: a :: b :: rest) := by
  obtain ⟨p,q,hp,hq,hs⟩ := cancelling_labels a b ha hb
  let ps := (g,((0,0) : Row)) :: (h,(0,0)) :: (a,p) :: (b,q) :: identityLabels rest
  refine ⟨ps, by simp [ps, identityLabels, List.map_map, Function.comp_def],
    by simp [ps,weight,hp,hq,zero_weight], ?_, ?_⟩
  · have last := single_site_full_syndrome [] rest b q
    change fullSyndrome ((b,q) :: identityLabels rest) = _ at last
    change add (syndrome g (0,0)) (add (syndrome h (0,0))
      (add (syndrome a p) (fullSyndrome ((b,q)::identityLabels rest)))) = _
    simp only [last, hs, zero_syndrome]
    rfl
  · rintro ⟨u, hu⟩
    have hg := hu _ (List.mem_cons_self (a := (g,(0,0))) (l := _))
    have hh := hu _ (List.mem_cons_of_mem _ (List.mem_cons_self (a := (h,(0,0))) (l := _)))
    have hx := hu _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self (a := (a,p)) (l := _))))
    exact hp (hx.symm.trans (separate u hg hh ▸ combine_zero a))

private theorem minus_kernel (u : Wedge) (s : Site.Site) :
    combine (minus u) s = (0,0) ↔ combine u s = (0,0) := by
  simp only [minus,combine,Prod.mk.injEq]; constructor <;> rintro ⟨hx,hz⟩ <;> constructor <;> grind

private theorem pure_two {n : Nat} {ss : List Site.Site} (hn : 4 ≤ n)
    (eligible : EligibleAt n ss) (full : ∀ s ∈ ss, wedge s ≠ Checks.zeroWedge) :
    HasWeightTwoLogical ss := by
  cases ss with
  | nil => have len := eligible.1; simp at len; omega
  | cons g gs =>
    let w := wedge g
    have hg : w ≠ Checks.zeroWedge := full _ List.mem_cons_self
    have first : combine w g = (0,0) := (relation_at_site g hg w hg).mpr (Or.inl rfl)
    have independent := eligible.2.2.1
    have other : ∃ h ∈ gs, combine w h ≠ (0,0) := by
      apply Classical.byContradiction
      intro none
      exact independent ⟨w,hg,fun m hm => (List.mem_cons.mp hm).elim
        (fun eq => eq ▸ first)
        (fun hm => Classical.byContradiction (fun ne => none ⟨m,hm,ne⟩))⟩
    obtain ⟨h,hh,hsep⟩ := other
    obtain ⟨ls,rs,eq⟩ := List.mem_iff_append.mp hh
    let rest := ls ++ rs
    have perm : (g::gs).Perm (g::h::rest) := .cons _ (eq ▸ List.perm_middle)
    have length : 2 ≤ rest.length := by
      have len := perm.length_eq.symm.trans eligible.1
      simp only [List.length_cons] at len; omega
    have sep (u) (gu : combine u g = (0,0)) (hu : combine u h = (0,0)) : u = Checks.zeroWedge := by
      apply Classical.byContradiction
      intro ne
      obtain (eqn | eqn) := (relation_at_site g hg u ne).mp gu
      · exact hsep (by subst u; exact hu)
      · exact hsep ((minus_kernel w h).mp (by subst u; exact hu))
    apply (weight_two_invariant (.perm perm)).mpr
    match rest with
    | [] => simp at length
    | [_] => simp at length
    | a :: b :: tail =>
      exact protected_pair g h a b tail sep (full a (perm.mem_iff.mpr (by simp)))
        (full b (perm.mem_iff.mpr (by simp)))

private theorem marked_two {m : Nat} {xs : List Block} (hm : 3 ≤ m) (hv : GeneralFixed.Valid m xs) :
    HasWeightTwoLogical (MarkedModel.marked xs) := by
  match xs with
  | [] | [_] | [_,_] => have len := hv.1; simp at len; omega
  | g :: a :: b :: rest =>
    have hg := hv.2.1 g (by simp)
    have full (x : Block) (nz : det x ≠ 0) : wedge (MarkedModel.embedBlock x) ≠ Checks.zeroWedge := by
      rw [MarkedModel.wedge_embed]
      exact fun h => nz (congrArg Wedge.x h)
    have sep : ∀ i j k a b c d : Trit, let s : Block := ⟨a,b,c,d⟩; let u : Wedge := ⟨i,j,k⟩
        det s ≠ 0 → combine u Impure.marker = (0,0) →
        combine u (MarkedModel.embedBlock s) = (0,0) → u = Checks.zeroWedge := by decide
    exact protected_pair Impure.marker (MarkedModel.embedBlock g)
      (MarkedModel.embedBlock a) (MarkedModel.embedBlock b) (rest.map MarkedModel.embedBlock)
      (fun u => sep u.x u.y u.z g.a g.b g.c g.d hg) (full a (hv.2.1 a (by simp)))
      (full b (hv.2.1 b (by simp)))

/-- For every length n ≥ 4, a ternary three-check code correcting every
one-site erasure has minimum logical Pauli weight exactly two. -/
theorem exactly_two {n : Nat} {ms : List Site.Site} (hn : 4 ≤ n) (h : EligibleAt n ms) :
    HasDistance ms 2 := by
  have found : HasWeightTwoLogical ms := by
    by_cases singular : ∃ s ∈ ms, wedge s = Checks.zeroWedge
    · obtain ⟨xs, hv, he⟩ := MarkedModel.extract_valid hn h singular
      exact (weight_two_invariant he).mpr (marked_two (by omega) hv)
    · exact pure_two hn h (fun s hs hz => singular ⟨s,hs,hz⟩)
  obtain ⟨ps,hm,hw,hs,hn⟩ := found
  exact ⟨⟨ps,hm,⟨hs,hn⟩,hw⟩, minimum_ge_two h.2.2.2⟩

/-- For arbitrary length at least four and three commuting independent checks,
one-erasure correction is equivalent to minimum logical distance exactly two. -/
theorem eligibleAt_iff_distance_two {n : Nat} (hn : 4 ≤ n) (ms : List Site.Site)
    (length : ms.length = n) (commuting : PairwiseCommuting ms) (independent : Independent ms) :
    EligibleAt n ms ↔ HasDistance ms 2 :=
  ⟨exactly_two hn, fun hd => ⟨length, commuting, independent, corrects_of_distance_two hd⟩⟩

end FiveQutritCodes.GeneralDistance
