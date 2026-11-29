import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1_H3_R1
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-! The four-anchor pencil has a nonzero conic even in the degenerate fibers. -/

namespace OMA.PencilCrossRatio
open EuclideanGeometry MvPolynomial Finset
open scoped Classical

def bracket (a b w : ℝ²) : ℝ :=
  (b 0 - a 0) * (w 1 - a 1) - (b 1 - a 1) * (w 0 - a 0)

noncomputable def chord (a b : ℝ²) : MvPolynomial (Fin 2) ℝ :=
  C (b 0 - a 0) * (X 1 - C (a 1)) - C (b 1 - a 1) * (X 0 - C (a 0))

lemma eval_chord (a b w : ℝ²) :
    eval (fun i => w i) (chord a b) = bracket a b w := by
  simp [chord, bracket]

lemma chord_degree (a b : ℝ²) : (chord a b).totalDegree ≤ 1 := by
  apply (totalDegree_sub _ _).trans
  apply max_le <;> apply (totalDegree_mul _ _).trans <;>
    simp only [totalDegree_C, zero_add] <;> apply (totalDegree_sub _ _).trans <;> simp

noncomputable def ratioCurve (a b c d : ℝ²) (h : ℝ) : MvPolynomial (Fin 2) ℝ :=
  chord a b * chord c d - C h * (chord a c * chord b d)

lemma ratioCurve_degree (a b c d : ℝ²) (h : ℝ) :
    (ratioCurve a b c d h).totalDegree ≤ 2 := by
  have hprod (a b c d : ℝ²) : (chord a b * chord c d).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (Nat.add_le_add (chord_degree a b) (chord_degree c d))
  apply (totalDegree_sub _ _).trans
  refine max_le (hprod _ _ _ _) ((totalDegree_mul _ _).trans ?_)
  simpa using hprod a c b d

lemma eval_ratioCurve (a b c d w : ℝ²) (h : ℝ) :
    eval (fun i => w i) (ratioCurve a b c d h) =
      bracket a b w * bracket c d w - h * (bracket a c w * bracket b d w) := by
  simp [ratioCurve,eval_chord]

lemma ratioCurve_ne_zero (a b c d : ℝ²) (h : ℝ) (hh : h ≠ 0)
    (hframe : (bracket a b c ≠ 0 ∧ bracket a b d ≠ 0) ∨
      (bracket c d a ≠ 0 ∧ bracket c d b ≠ 0)) :
    ratioCurve a b c d h ≠ 0 := by
  intro hz
  have hz' (w : ℝ²) : bracket a b w * bracket c d w -
      h * (bracket a c w * bracket b d w) = 0 := by
    rw [← eval_ratioCurve, hz, map_zero]
  rcases hframe with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have eq := hz' (2 • b - a)
    have hab : bracket a b (2 • b - a) = 0 := by simp [bracket]; ring
    have hac : bracket a c (2 • b - a) = -2 * bracket a b c := by simp [bracket]; ring
    have hbd : bracket b d (2 • b - a) = -bracket a b d := by simp [bracket]; ring
    rw [hab,hac,hbd,zero_mul,zero_sub,neg_eq_zero] at eq
    exact (mul_ne_zero hh (mul_ne_zero (mul_ne_zero (by norm_num) hx) (neg_ne_zero.mpr hy))) eq
  · have eq := hz' (2 • d - c)
    have hcd : bracket c d (2 • d - c) = 0 := by simp [bracket]; ring
    have hac : bracket a c (2 • d - c) = 2 * bracket c d a := by simp [bracket]; ring
    have hbd : bracket b d (2 • d - c) = bracket c d b := by simp [bracket]; ring
    rw [hcd,hac,hbd,mul_zero,zero_sub,neg_eq_zero] at eq
    exact (mul_ne_zero hh (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy)) eq

lemma chord_ne_zero {a b : ℝ²} (hne : a ≠ b) : chord a b ≠ 0 := by
  intro hz
  have hx := congrArg (eval (fun i => (!₂[a 0, a 1 + 1] : ℝ²) i)) hz
  have hy := congrArg (eval (fun i => (!₂[a 0 + 1, a 1] : ℝ²) i)) hz
  rw [eval_chord, map_zero] at hx hy
  simp [bracket] at hx hy
  apply hne
  ext i
  fin_cases i <;> simp_all <;> linarith

noncomputable def ratio (a b c d w : ℝ²) : Option ℝ :=
  if bracket a c w * bracket b d w = 0 then none
  else some ((bracket a b w * bracket c d w) / (bracket a c w * bracket b d w))

lemma ratio_fiber_curve (a b c d : ℝ²)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (hbd : b ≠ d)
    (hframe : (bracket a b c ≠ 0 ∧ bracket a b d ≠ 0) ∨
      (bracket c d a ≠ 0 ∧ bracket c d b ≠ 0)) (k : Option ℝ) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 2 ∧
      ∀ w, ratio a b c d w = k → eval (fun i => w i) F = 0 := by
  cases k with
  | none =>
    refine ⟨chord a c * chord b d, mul_ne_zero (chord_ne_zero hac) (chord_ne_zero hbd),
      (totalDegree_mul _ _).trans (Nat.add_le_add (chord_degree a c) (chord_degree b d)), ?_⟩
    intro w hw
    simp only [map_mul, eval_chord]
    by_contra h
    simp [ratio,h] at hw
  | some h =>
    refine ⟨ratioCurve a b c d h, ?_, ratioCurve_degree _ _ _ _ _, ?_⟩
    · by_cases hz : h = 0
      · simp [ratioCurve,hz,chord_ne_zero hab,chord_ne_zero hcd]
      · exact ratioCurve_ne_zero _ _ _ _ _ hz hframe
    · intro w hw
      by_cases hd : bracket a c w * bracket b d w = 0
      · simp [ratio,hd] at hw
      · simp only [ratio, if_neg hd,Option.some.injEq] at hw
        rw [eval_ratioCurve, (div_eq_iff hd).mp hw,sub_self]

end OMA.PencilCrossRatio

namespace OMA.PencilCrossRatio
open EuclideanGeometry Finset
open scoped Classical

lemma mem_chord_iff {a b p : ℝ²} (hab : a ≠ b) :
    p ∈ line[ℝ,a,b] ↔ bracket a b p = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,rfl⟩
    simp [bracket,AffineMap.lineMap_apply_module]
    ring
  · intro h
    dsimp [bracket] at h
    by_cases hx : b 0 - a 0 = 0
    · have hy : b 1 - a 1 ≠ 0 := by
        intro hy
        apply hab
        ext i
        fin_cases i <;> dsimp <;> linarith
      have hc : p 0 - a 0 = 0 := (mul_eq_zero.mp (show (b 1 - a 1) * (p 0-a 0) = 0 by rw [hx] at h; linarith)).resolve_left hy
      refine ⟨(p 1-a 1)/(b 1-a 1), ?_⟩
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module,show b 0 = a 0 by linarith, show p 0 = a 0 by linarith] <;> field_simp [hy] <;> ring
    · refine ⟨(p 0-a 0)/(b 0-a 0), ?_⟩
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> field_simp <;> nlinarith

lemma ordinary_frame_of_points (p : Fin 4 → ℝ²)
    (pinj : Function.Injective p) (hnc : ¬ ∀ i, p i ∈ line[ℝ,p 0,p 1]) :
    (bracket (p 0) (p 1) (p 2) ≠ 0 ∧ bracket (p 0) (p 1) (p 3) ≠ 0) ∨
    (bracket (p 2) (p 3) (p 0) ≠ 0 ∧ bracket (p 2) (p 3) (p 1) ≠ 0) := by
  have ab : p 0 ≠ p 1 := pinj.ne (by decide)
  have cd : p 2 ≠ p 3 := pinj.ne (by decide)
  have impossible {i j : Fin 4} (hij : i ≠ j)
      (hi1 : p i ∈ line[ℝ,p 0,p 1]) (hi2 : p i ∈ line[ℝ,p 2,p 3])
      (hj1 : p j ∈ line[ℝ,p 0,p 1]) (hj2 : p j ∈ line[ℝ,p 2,p 3]) : False := by
    have hL := (affineSpan_pair_eq_of_mem_of_mem_of_ne hi1 hj1 (pinj.ne hij)).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hi2 hj2 (pinj.ne hij))
    apply hnc
    intro k
    fin_cases k
    · exact left_mem_affineSpan_pair _ _ _
    · exact right_mem_affineSpan_pair _ _ _
    · rw [hL]; exact left_mem_affineSpan_pair _ _ _
    · rw [hL]; exact right_mem_affineSpan_pair _ _ _
  by_contra hn
  simp only [not_or, not_and_or, not_not] at hn
  rcases hn with ⟨ha|ha,hb|hb⟩
  all_goals
    have hx := (mem_chord_iff ab).mpr ha
    have hy := (mem_chord_iff cd).mpr hb
    first
    | exact impossible (by decide) (left_mem_affineSpan_pair _ _ _) hy hx (left_mem_affineSpan_pair _ _ _)
    | exact impossible (by decide) (right_mem_affineSpan_pair _ _ _) hy hx (left_mem_affineSpan_pair _ _ _)
    | exact impossible (by decide) (left_mem_affineSpan_pair _ _ _) hy hx (right_mem_affineSpan_pair _ _ _)
    | exact impossible (by decide) (right_mem_affineSpan_pair _ _ _) hy hx (right_mem_affineSpan_pair _ _ _)

end OMA.PencilCrossRatio

open OMA.PencilCrossRatio EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1_H3_R1.H2 := by
  intro a hi k
  exact ratio_fiber_curve (a 0) (a 1) (a 2) (a 3) (hi.1.ne (by decide)) (hi.1.ne (by decide))
    (hi.1.ne (by decide)) (hi.1.ne (by decide)) (ordinary_frame_of_points a hi.1 hi.2) k
