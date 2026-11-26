import FiveQutritCodes.Model
import FiveQutritCodes.RowBasis

/-! Changing the basis of the three checks preserves the standard one-erasure
criterion, including commuting single-site Paulis that are themselves stabilizers. -/
namespace FiveQutritCodes.RowInvariant

open FixedSite Site Checks RowBasis Model Equivalence

def coefficients : Move → Wedge → Wedge
  | .shear s => cofactor s
  | .flip => minus

def inverseCoefficients : Move → Wedge → Wedge
  | .shear s => fun v => cofactor s (cofactor s v)
  | .flip => minus

theorem restored (u : Move) (v : Wedge) :
    coefficients u (inverseCoefficients u v) = v := by
  obtain ⟨x,y,z⟩ := v
  cases u with
  | shear s => cases s <;> revert x y z <;> decide
  | flip => revert x y z; decide

private theorem coefficient_zero (u : Move) : coefficients u Checks.zeroWedge = Checks.zeroWedge := by
  cases u with
  | shear s => cases s <;> decide
  | flip => decide

private def dot (a b : Wedge) : Trit := a.x*b.x + a.y*b.y + a.z*b.z

private theorem dot_move (u : Move) (a b : Wedge) :
    dot (coefficients u a) (move u b) = dot a b := by
  obtain ⟨x,y,z⟩ := a
  obtain ⟨d,e,f⟩ := b
  cases u with
  | shear s => cases s <;> revert x y z d e f <;> decide
  | flip => revert x y z d e f; decide

theorem combine_move (u : Move) (a : Wedge) (m : Site.Site) :
    combine (coefficients u a) (mapSite (move u) m) = combine a m := by
  change (dot (coefficients u a) (move u (columnX m)), dot (coefficients u a) (move u (columnZ m))) =
    (dot a (columnX m), dot a (columnZ m))
  rw [dot_move, dot_move]

theorem syndrome_move (u : Move) (m : Site.Site) (p : Row) :
    syndrome (mapSite (move u) m) p = move u (syndrome m p) := by
  have add_law : ∀ a b c d x z : Trit,
    localPairing (a+c,b+d) (x,z) = localPairing (a,b) (x,z) + localPairing (c,d) (x,z) := by decide
  have neg_law : ∀ a b x z : Trit,
    localPairing (0-a,0-b) (x,z) = 0 - localPairing (a,b) (x,z) := by decide
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ := m
  obtain ⟨x,z⟩ := p
  cases u with
  | shear s =>
    cases s <;> simp [syndrome, mapSite, fromColumns, columnX, columnZ, move, add_law]
  | flip => simp [syndrome, mapSite, fromColumns, columnX, columnZ, move, minus, neg_law]

theorem move_zero_iff (u : Move) (v : Wedge) :
    move u v = Checks.zeroWedge ↔ v = Checks.zeroWedge := by
  obtain ⟨x,y,z⟩ := v
  cases u with
  | shear s => cases s <;> revert x y z <;> decide
  | flip => revert x y z; decide

private theorem cofactor_add (s : Shear) (u v : Wedge) :
    add (cofactor s u) (cofactor s v) = cofactor s (add u v) := by
  obtain ⟨a,b,c⟩ := u
  obtain ⟨d,e,f⟩ := v
  cases s <;> revert a b c d e f <;> decide

theorem cofactor_sum (s : Shear) (ws : List Wedge) :
    wedgeSum (ws.map (cofactor s)) = cofactor s (wedgeSum ws) := by
  induction ws with
  | nil => cases s <;> decide
  | cons w ws ih => simp only [List.map_cons, wedgeSum, ih, cofactor_add]

private theorem commuting_move (u : Move) (ms : List Site.Site) (hc : PairwiseCommuting ms) :
    PairwiseCommuting (ms.map (mapSite (move u))) := by
  apply (pairwise_commuting_iff_wedge_sum_zero _).2
  have h := (pairwise_commuting_iff_wedge_sum_zero _).1 hc
  cases u with
  | flip =>
    change wedgeSum ((ms.map negateRows).map wedge) = _
    simpa only [List.map_map, Function.comp_def, wedge_negateRows] using h
  | shear s =>
    have same : mapSite (move (.shear s)) = changeRows s := by cases s <;> rfl
    have z : cofactor s Checks.zeroWedge = Checks.zeroWedge := by cases s <;> decide
    rw [same]
    simpa only [List.map_map, Function.comp_def, wedge_changeRows] using
      (cofactor_sum s (ms.map wedge)).trans ((congrArg (cofactor s) h).trans z)

private theorem independent_move (u : Move) (ms : List Site.Site) (h : Independent ms) :
    Independent (ms.map (mapSite (move u))) := by
  rintro ⟨a, ha, hall⟩
  let b := inverseCoefficients u a
  have rest : coefficients u b = a := restored u a
  apply h
  refine ⟨b, fun hb => ha (rest.symm.trans ((congrArg (coefficients u) hb).trans (coefficient_zero _))), ?_⟩
  intro m hm
  have e := hall _ (List.mem_map_of_mem hm)
  rwa [← rest, combine_move] at e

private theorem corrects_move (u : Move) (ms : List Site.Site) (h : CorrectsOne ms) :
    CorrectsOne (ms.map (mapSite (move u))) := by
  intro pre n post heq p hp
  obtain ⟨a,bc,hab,hpre,hbc⟩ := List.map_eq_append_iff.mp heq
  obtain ⟨m,b,hmb,hn,hpost⟩ := List.map_eq_cons_iff.mp hbc
  subst pre; subst n; subst post
  have hs := (move_zero_iff u _).mp ((syndrome_move u m p) ▸ hp)
  obtain ⟨v,hpre,hv,hpost⟩ := h a m b (by rw [hab,hmb]) p hs
  exact ⟨coefficients u v, by simpa only [List.map_map, Function.comp_def, combine_move] using hpre,
    (combine_move u v m).trans hv, by simpa only [List.map_map, Function.comp_def, combine_move] using hpost⟩

theorem eligible_move {n : Nat} (u : Move) (ms : List Site.Site) (h : EligibleAt n ms) :
    EligibleAt n (ms.map (mapSite (move u))) :=
  ⟨(List.length_map ..).trans h.1, commuting_move _ _ h.2.1, independent_move _ _ h.2.2.1,
    corrects_move _ _ h.2.2.2⟩

private theorem eligible_run_forward {n : Nat} (w : List Move) (ms : List Site.Site) (h : EligibleAt n ms) :
    EligibleAt n (ms.map (mapSite (run w))) := by
  induction w generalizing ms with
  | nil => simpa only [show mapSite (run []) = id from rfl, List.map_id_fun] using h
  | cons u rest ih => simpa only [List.map_map] using ih _ (eligible_move u ms h)

def undo : Move → List Move
  | .shear s => [.shear s, .shear s]
  | .flip => [.flip]

theorem undo_move (u : Move) (v : Wedge) : run (undo u) (move u v) = v := by
  obtain ⟨x,y,z⟩ := v
  cases u with
  | shear s => cases s <;> revert x y z <;> decide
  | flip => revert x y z; decide

theorem eligible_move_iff {n : Nat} (u : Move) (ms : List Site.Site) :
    EligibleAt n ms ↔ EligibleAt n (ms.map (mapSite (move u))) := by
  refine ⟨eligible_move _ _, fun h => ?_⟩
  have e (s : Site.Site) : mapSite (run (undo u)) (mapSite (move u) s) = s := by
    change fromColumns (run (undo u) (move u _)) (run (undo u) (move u _)) = s
    rw [undo_move, undo_move]; rfl
  have out := eligible_run_forward (undo u) _ h
  simpa only [List.map_map, Function.comp_def, e, List.map_id_fun', id_eq] using out

theorem eligible_run_iff {n : Nat} (w : List Move) (ms : List Site.Site) :
    EligibleAt n ms ↔ EligibleAt n (ms.map (mapSite (run w))) := by
  induction w generalizing ms with
  | nil => simp only [show mapSite (run []) = id from rfl, List.map_id_fun, id_eq, iff_self]
  | cons u rest ih =>
    simpa only [List.map_map] using (eligible_move_iff u ms).trans (ih _)

theorem eligible_changeBasis {n : Nat} (b : Matrix) (hb : Nonsingular b) (ms : List Site.Site) :
    EligibleAt n ms ↔ EligibleAt n (ms.map (changeBasis b)) := by
  obtain ⟨w, hw⟩ := normalizing_word b hb
  have e (v : Wedge) : run w (apply b v) = v := by
    rw [← apply_run, hw]
    obtain ⟨x,y,z⟩ := v
    revert x y z
    decide
  have back (s : Site.Site) : mapSite (run w) (changeBasis b s) = s := by
    change fromColumns (run w (apply b _)) (run w (apply b _)) = s
    rw [e, e]; rfl
  simpa only [List.map_map, Function.comp_def, back, List.map_id_fun', id_eq] using
    (eligible_run_iff w (ms.map (changeBasis b))).symm

end FiveQutritCodes.RowInvariant
