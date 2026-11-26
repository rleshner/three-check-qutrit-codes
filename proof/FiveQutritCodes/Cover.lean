import FiveQutritCodes.Shared
import FiveQutritCodes.FramePair
import FiveQutritCodes.CoverWitness
import FiveQutritCodes.ModelInvariant
import FiveQutritCodes.RowInvariant

/-! Coverage of arbitrary five-site pure configurations by seven wedge representatives. -/
namespace FiveQutritCodes.Cover

open FixedSite Site Checks Equivalence
open RowBasis (e1 e2)
open FramePair (run)
open Shared (wedgeRep)

private def label (v : Wedge) := 9*v.x.val + 3*v.y.val + v.z.val

/-- Once two entries are the chosen basis pair, the last vector is forced. -/
private def lastVector (a b : Wedge) := minus (add e1 (add e2 (add a b)))

private def witness (a b : Wedge) : Fin 7 × List Shear :=
  let c := label (lastVector a b)
  CoverWitness.certificate (min (label a) (min (label b) c)) (max (label a) (max (label b) c))

private def Checked (a b : Wedge) : Prop :=
  a ≠ Checks.zeroWedge → b ≠ Checks.zeroWedge → lastVector a b ≠ Checks.zeroWedge →
    (([e1, e2, a, b, lastVector a b] : List Wedge).map (run (witness a b).2)).Perm
      (wedgeRep (witness a b).1)

private instance (a b : Wedge) : Decidable (Checked a b) := by unfold Checked; infer_instance

set_option maxHeartbeats 2000000 in
/-- Each table entry supplies an actual sequence of elementary operations and
a permutation; the entire normalized search ranges over only two free vectors. -/
private theorem checked (a b : Wedge) : Checked a b := by
  have all : ∀ x y z i j k : Trit, Checked ⟨x,y,z⟩ ⟨i,j,k⟩ := by decide
  exact all a.x a.y a.z b.x b.y b.z

private theorem forced_last (a b c : Wedge)
    (h : wedgeSum [e1,e2,a,b,c] = Checks.zeroWedge) : c = lastVector a b := by
  have law : ∀ i j a b c : Trit, i + (j + (a + (b + (c + 0)))) = 0 →
    c = 0 - (i + (j + (a + b))) := by decide
  cases c with
  | mk x y z =>
    change ⟨x,y,z⟩ = Wedge.mk _ _ _
    rw [law 1 0 a.x b.x x (congrArg Wedge.x h), law 0 1 a.y b.y y (congrArg Wedge.y h),
      law 0 0 a.z b.z z (congrArg Wedge.z h)]
    rfl

private theorem normalized_cover (a b c : Wedge)
    (ha : a ≠ Checks.zeroWedge) (hb : b ≠ Checks.zeroWedge) (hc : c ≠ Checks.zeroWedge)
    (hs : wedgeSum [e1,e2,a,b,c] = Checks.zeroWedge) :
    ∃ i : Fin 7, WedgeEquiv [e1,e2,a,b,c] (wedgeRep i) := by
  obtain rfl := forced_last _ _ _ hs
  refine ⟨(witness a b).1, (FramePair.run_equiv (witness a b).2 _).trans (.perm (checked a b ha hb hc))⟩

private theorem cofactor_zero (s : Shear) : cofactor s Checks.zeroWedge = Checks.zeroWedge := by
  cases s <;> decide

private theorem run_sum_zero (w : List Shear) (xs : List Wedge) (h : wedgeSum xs = Checks.zeroWedge) :
    wedgeSum (xs.map (run w)) = Checks.zeroWedge := by
  induction w generalizing xs with
  | nil => simpa [run] using h
  | cons s w ih =>
    simpa [run, List.map_map] using ih (xs.map (cofactor s))
      (by rw [RowInvariant.cofactor_sum, h, cofactor_zero])

private theorem run_nonzero (w : List Shear) (a : Wedge) (h : a ≠ Checks.zeroWedge) :
    run w a ≠ Checks.zeroWedge := by
  induction w generalizing a with
  | nil => exact h
  | cons s w ih => exact ih _ ((cofactor_nonzero s a).mpr h)

private theorem minus_minus (a : Wedge) : minus (minus a) = a := by
  have law : ∀ x : Trit, 0-(0-x) = x := by decide
  simp [minus, law]

/-- An admissible list contains a pair of independent entries. Reorder it so
these are first and expose the three remaining sites. -/
private theorem independent_pair (xs : List Wedge) (h : Pure.Admissible xs) :
    ∃ a b c d e : Wedge, xs.Perm [a,b,c,d,e] ∧ b ≠ a ∧ b ≠ minus a := by
  classical
  cases xs with
  | nil => have := h.1; contradiction
  | cons a tail =>
    have ha := h.2.2.1 a (by simp)
    have exists_b : ∃ b ∈ tail, b ≠ a ∧ b ≠ minus a := by
      apply Classical.byContradiction
      intro none
      apply h.2.2.2
      refine ⟨a, ha, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl rfl
      by_cases eq : b = a
      · exact Or.inl eq.symm
      by_cases op : b = minus a
      · exact Or.inr (by rw [op, minus_minus])
      exact False.elim (none ⟨b, hb, eq, op⟩)
    obtain ⟨b, hb, hba, hneg⟩ := exists_b
    obtain ⟨pre, post, eq⟩ := List.mem_iff_append.mp hb
    have p : (a :: tail).Perm (a :: b :: (pre ++ post)) := by
      rw [eq]
      exact .cons _ (List.perm_middle)
    have len : (pre ++ post).length = 3 := by
      have z := p.length_eq
      have lim := h.1
      simp only [List.length_cons] at z lim
      omega
    have decompose : ∀ rest : List Wedge, rest.length = 3 →
        ∃ c d e : Wedge, rest = [c,d,e] := by
      intro rest hlen
      cases rest with
      | nil => simp at hlen
      | cons c rest =>
        cases rest with
        | nil => simp at hlen
        | cons d rest =>
          cases rest with
          | nil => simp at hlen
          | cons e rest =>
            cases rest with
            | nil => exact ⟨c,d,e,rfl⟩
            | cons f rest => simp at hlen
    obtain ⟨c,d,e,he⟩ := decompose _ len
    exact ⟨a,b,c,d,e,he ▸ p,hba,hneg⟩

theorem covers {ws : List Wedge} (h : Pure.Admissible ws) :
    ∃ i : Fin 7, WedgeEquiv ws (wedgeRep i) := by
  obtain ⟨a,b,c,d,e,p,hba,hneg⟩ := independent_pair ws h
  have valid (v) (hmem : v ∈ [a,b,c,d,e]) := h.2.2.1 v (p.mem_iff.mpr hmem)
  obtain ⟨g, ga, gb⟩ := FramePair.normalize_pair a b (valid a (by simp)) (valid b (by simp)) hba hneg
  have eq := FramePair.run_equiv g [a,b,c,d,e]
  have hs := run_sum_zero g [a,b,c,d,e] ((Model.sum_perm p).symm.trans h.2.1)
  simp only [List.map_cons, List.map_nil, ga, gb] at eq hs
  obtain ⟨i, hi⟩ := normalized_cover _ _ _ (run_nonzero g c (valid c (by simp)))
    (run_nonzero g d (valid d (by simp))) (run_nonzero g e (valid e (by simp))) hs
  exact ⟨i, (WedgeEquiv.perm p).trans (eq.trans hi)⟩

end FiveQutritCodes.Cover
