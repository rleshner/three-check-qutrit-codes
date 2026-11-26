import FiveQutritCodes.FixedBlocks
import FiveQutritCodes.ModelInvariant
import FiveQutritCodes.RowSpan

/-! Classification of all eligible matrices with a weight-one stabilizer. -/
namespace FiveQutritCodes.Impure

open FixedSite Site Checks Equivalence Model

private def checkCut (l : List Site) (m : Site) (r : List Site) : Prop :=
  ∀ x z : Trit, syndrome m (x,z) = Checks.zeroWedge → ∃ a b c : Trit,
    let u : Wedge := ⟨a,b,c⟩
    l.map (combine u) = l.map (fun _ => (0,0)) ∧ combine u m = (x,z) ∧
    r.map (combine u) = r.map (fun _ => (0,0))

private instance (l : List Site) (m : Site) (r : List Site) : Decidable (checkCut l m r) := by
  unfold checkCut; infer_instance

private def checkCuts (l : List Site) : List Site → Bool
  | [] => true
  | m::r => decide (checkCut l m r) && checkCuts (l ++ [m]) r

private theorem cut_of_check {l pre : List Site} {m : Site} {post : List Site}
    (h : checkCuts l (pre ++ m :: post) = true) : checkCut (l ++ pre) m post := by
  induction pre generalizing l with
  | nil => simpa [checkCuts] using (Bool.and_eq_true_iff.mp h).1
  | cons hd tl ih =>
    have p := ih (Bool.and_eq_true_iff.mp h).2
    simpa using p

theorem fixed_valid : Eligible fixedRep := by
  refine ⟨rfl, ⟨by decide, by decide, by decide⟩, ?_, ?_⟩
  · rintro ⟨u,ne,h⟩
    have tab : ∀ x y z : Trit, let v : Wedge := ⟨x,y,z⟩;
        combine v marker = (0,0) → combine v (active 5) = (0,0) → v = Checks.zeroWedge := by decide
    exact ne (tab u.x u.y u.z (h _ (by simp [fixedRep])) (h _ (by simp [fixedRep])))
  · intro pre m post eq p hp
    have chk : checkCuts [] fixedRep = true := by decide
    rw [eq] at chk
    have h := cut_of_check chk p.1 p.2 hp
    obtain ⟨x,y,z,ok⟩ := h
    exact ⟨_,ok⟩

private theorem test_head (a b c d : Fin 7)
    (h : Eligible [marker,active a,active b,active c,active d]) : Test a b c d := by
  intro ha
  obtain ⟨u,_,hu,hr⟩ := h.2.2.2 [marker] (active a) [active b,active c,active d] rfl
    (1,0) (singular_single a ha)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, active_combine] at hr
  exact ⟨u.y,u.z,(active_combine u a).symm.trans hu,hr⟩

private theorem four_cases {α : Type} (xs : List α) (h : xs.length = 4) :
    ∃ a b c d : α, xs = [a,b,c,d] := by
  cases xs with | nil => simp at h | cons a xs =>
  cases xs with | nil => simp at h | cons b xs =>
  cases xs with | nil => simp at h | cons c xs =>
  cases xs with | nil => simp at h | cons d xs =>
  cases xs with | nil => exact ⟨a,b,c,d,rfl⟩ | cons => simp at h

private theorem canonical_active_four (ts : List (Fin 7)) (h : Eligible (marker :: ts.map active)) :
    CodeEquiv (marker :: ts.map active) fixedRep := by
  have len : ts.length = 4 := by simpa using h.1
  obtain ⟨a,b,c,d,rfl⟩ := four_cases ts len
  have hb : Eligible [marker,active b,active a,active c,active d] :=
    (eligible_perm (List.Perm.cons marker (List.Perm.swap _ _ _))).mp h
  have hc : Eligible [marker,active c,active a,active b,active d] :=
    (eligible_perm (List.Perm.cons marker
      (List.perm_middle (l₁ := [active a,active b]) (l₂ := [active d]) (a := active c)))).mp h
  have hd : Eligible [marker,active d,active a,active b,active c] :=
    (eligible_perm (List.Perm.cons marker
      (List.perm_middle (l₁ := [active a,active b,active c]) (l₂ := []) (a := active d)))).mp h
  have order := pattern a b c d (test_head _ _ _ _ h) (test_head _ _ _ _ hb)
    (test_head _ _ _ _ hc) (test_head _ _ _ _ hd) h.2.1.2.1
  exact .perm (.cons marker (order.map active))

private theorem normalize_marked {m : Site} {ms : List Site}
    (commuting : PairwiseCommuting (m::ms)) (mark : m.first ≠ (0,0))
    (off : ∀ s ∈ ms, s.first = (0,0)) :
    ∃ ts : List (Fin 7), CodeEquiv (m::ms) (marker :: ts.map active) := by
  have pairs := pairings_at_marker m ms off commuting
  let step := RowBasis.changeBasis (clear m)
  have lead : step m = ⟨m.first,(0,0),(0,0)⟩ := clear_marker m mark pairs.1 pairs.2
  have hre : ∀ t ∈ ms.map step, t.first = (0,0) := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact clear_rest m s (off s hs)
  obtain ⟨ts,locs⟩ := local_active_list (ms.map step) hre
  obtain ⟨g,hg,head⟩ := local_marker _ mark
  have loc : LocalChanges ((m::ms).map step) (marker :: ts.map active) := by
    simpa only [List.map_cons, lead, head] using LocalChanges.cons (step m) g hg locs
  exact ⟨ts, (RowBasis.change_basis_equivalent _ (clear_valid m) _).trans (.localOps loc)⟩

/-- A singular site in any eligible three-check code splits off as a fixed qutrit.
The other sites use only the two remaining generator rows. -/
theorem split_fixed_site {n : Nat} {ms : List Site} (eligible : EligibleAt n ms)
    (impure : ∃ m ∈ ms, wedge m = Checks.zeroWedge) :
    ∃ ts : List (Fin 7), CodeEquiv ms (marker :: ts.map active) := by
  obtain ⟨m,hm,hw⟩ := impure
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp hm
  let others := l ++ r
  have perm : ms.Perm (m::others) := eq ▸ List.perm_middle
  have hfront := (eligible_perm perm).mp eligible
  have failure : ¬ ∀ p : Row, syndrome m p = Checks.zeroWedge → p = (0,0) := by
    intro h; exact (syndrome_kernel_trivial_iff_wedge_ne_zero m).mp h hw
  obtain ⟨p, hp, nz⟩ : ∃ p : Row, syndrome m p = Checks.zeroWedge ∧ p ≠ (0,0) := by
    apply Classical.byContradiction
    intro no
    exact failure fun p hp => Classical.byContradiction (fun hn => no ⟨p,hp,hn⟩)
  obtain ⟨u,_,hu,hother⟩ := hfront.2.2.2 [] m others rfl p hp
  have hu0 : u ≠ Checks.zeroWedge := by
    rintro rfl
    have z : combine Checks.zeroWedge m = (0,0) := by
      apply Prod.ext <;> simp [combine, Checks.zeroWedge] <;> grind
    exact nz (hu.symm.trans z)
  let rot := RowBasis.completeFirst u
  have hrot := RowBasis.completeFirst_nonsingular u hu0
  have next := (RowInvariant.eligible_changeBasis rot hrot (m::others)).mp hfront
  have first : (RowBasis.changeBasis rot m).first ≠ (0,0) := by
    rw [RowBasis.completeFirst_first, hu]; exact nz
  have ofirst : ∀ t ∈ others.map (RowBasis.changeBasis rot), t.first = (0,0) := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact (RowBasis.completeFirst_first u s).trans (List.map_eq_map_iff.mp hother s hs)
  obtain ⟨ts, split⟩ := normalize_marked next.2.1 first ofirst
  exact ⟨ts, (CodeEquiv.perm perm).trans ((RowBasis.change_basis_equivalent rot hrot _).trans split)⟩

private def tripleTest (a b c : Fin 7) : Prop :=
  a.val < 5 → ∃ i j : Trit, activeCombine i j a = (1,0) ∧
    activeCombine i j b = (0,0) ∧ activeCombine i j c = (0,0)

private instance (a b c : Fin 7) : Decidable (tripleTest a b c) := by
  unfold tripleTest; infer_instance

private theorem head_test {n} (a b c : Fin 7) (rest : List Site)
    (h : EligibleAt n (marker :: active a :: active b :: active c :: rest)) : tripleTest a b c := by
  intro ha
  obtain ⟨u, _, hu, hr⟩ := h.2.2.2 [marker] (active a) (active b :: active c :: rest)
    rfl (1,0) (singular_single a ha)
  simp only [List.map_cons, List.cons.injEq, active_combine] at hr
  exact ⟨u.y, u.z, (active_combine u a).symm.trans hu, hr.1, hr.2.1⟩

/-- After one fixed site is removed from an eligible code of length at least four,
every remaining two-row block has nonzero determinant (type 5 or 6). -/
theorem active_invertible {n : Nat} (hn : 4 ≤ n) {ts : List (Fin 7)}
    (eligible : EligibleAt n (marker :: ts.map active)) : ∀ a ∈ ts, 5 ≤ a.val := by
  intro a ha
  obtain ⟨l, r, eq⟩ := List.mem_iff_append.mp ha
  let others := l ++ r
  have perm : ts.Perm (a :: others) := eq ▸ List.perm_middle
  have h := (eligible_perm (List.Perm.cons marker (perm.map active))).mp eligible
  change EligibleAt n (marker :: active a :: others.map active) at h
  have long : 2 ≤ others.length := by
    have len := h.1
    simp only [List.length_cons, List.length_map] at len
    omega
  match others with
  | [] => simp at long
  | [b] => simp at long
  | b :: c :: rest =>
    let tail := rest.map active
    change EligibleAt n (marker :: active a :: active b :: active c :: tail) at h
    have hb := (eligible_perm (List.Perm.cons marker
      (List.Perm.swap (active b) (active a) (active c :: tail)))).mp h
    have hc := (eligible_perm (List.Perm.cons marker (List.perm_middle
      (l₁ := [active a, active b]) (l₂ := tail) (a := active c)))).mp h
    have triple : ∀ x y z : Fin 7, tripleTest x y z → tripleTest y x z →
        tripleTest z x y → 5 ≤ x.val := by decide
    exact triple a b c (head_test a b c tail h) (head_test b a c tail hb) (head_test c a b tail hc)

theorem impure_to_fixed {ms : List Site} (eligible : Eligible ms)
    (impure : ∃ m ∈ ms, wedge m = Checks.zeroWedge) : CodeEquiv ms fixedRep := by
  obtain ⟨ts, split⟩ := split_fixed_site eligible impure
  exact split.trans (canonical_active_four ts ((RowSpan.eligible_equiv split).mp eligible))

end FiveQutritCodes.Impure
