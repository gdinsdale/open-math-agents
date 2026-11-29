import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-! Count ambient sextuples by their marked common neighbors. Three other points per four-rich spoke permit interpolation of the quadratic restriction. After setting aside the vertical direction, three distinct complete spoke directions would force every coefficient of the quadratic to vanish. This gives six independent choices at every marked center. A heavy fiber of any eligible four-ray pencil is covered by a nonzero conic. The remaining inverse step assumes uniform dispersion of all marked fibers. -/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1_H3_R1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ) (τ : ℝ), 0 < τ → 8 ≤ τ*n → ∀ (U M : Finset ℝ²), U.card ≤ n → M ⊆ U →
    0 < M.card → (∀ p ∈ M, ∃ D : Finset (AffineSubspace ℝ ℝ²), τ*n ≤ D.card ∧
      ∀ L ∈ D, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    let ρ : ℝ := (τ/2)^6/2
    let A := (Fintype.piFinset fun _ : Fin 6 => U).filter fun a => LinearIndependent ℝ (fun i => (![1,a i 0,a i 1,a i 0*a i 1,(a i 0)^2,(a i 1)^2] : Fin 6 → ℝ))
    ρ*n^6 ≤ (A.filter fun a => ρ*M.card ≤ (M.filter fun p => ∀ i, p ≠ a i ∧ line[ℝ,p,a i] ∈ linesWithPointsFor 4 (U : Set ℝ²)).card).card

def H2 : Prop :=
  let b := fun a c w : ℝ² => (c 0-a 0)*(w 1-a 1)-(c 1-a 1)*(w 0-a 0)
  let R := fun (a : Fin 4 → ℝ²) (w : ℝ²) =>
    let D := b (a 0) (a 2) w * b (a 1) (a 3) w
    if D=0 then none else some (b (a 0) (a 1) w * b (a 2) (a 3) w / D)
  ∀ a : Fin 4 → ℝ², (Function.Injective a ∧ ¬ (∀ i, a i ∈ line[ℝ,a 0,a 1])) →
    ∀ k : Option ℝ, ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 2 ∧
      ∀ w, R a w = k → eval (fun i => w i) F = 0

def H3 : Prop :=
  let b := fun a c w : ℝ² => (c 0-a 0)*(w 1-a 1)-(c 1-a 1)*(w 0-a 0)
  let R := fun (a : Fin 4 → ℝ²) (w : ℝ²) =>
    let D := b (a 0) (a 2) w * b (a 1) (a 3) w
    if D=0 then none else some (b (a 0) (a 1) w * b (a 2) (a 3) w / D)
  ∀ τ δ ρ : ℝ, 0 < τ → 0 < δ → 0 < ρ → ∃ d : ℕ, ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∃ N : ℕ,
  ∀ (n : ℕ) (U M K V : Finset ℝ²), N ≤ n → U.card ≤ n → M ⊆ U → K ⊆ M → V ⊆ U → K.card = 4 →
    NonCollinearFor 5 (U : Set ℝ²) →
    (∀ r s t u : ℝ, (∀ a ∈ K, r+s*a 0+t*a 1+u*a 0*a 1=0) → r=0 ∧ s=0 ∧ t=0 ∧ u=0) →
    (∀ i : Fin 2, ∀ x : ℝ, (U.filter (fun z => z i = x)).card ≤ 3) → (∀ w ∈ V, ∀ i : Fin 2, (U.filter (fun z => z i = w i)).card = 3) →
    (∀ a ∈ K, ∀ w ∈ V, a ≠ w ∧ line[ℝ,a,w] ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    τ*n ≤ M.card → δ*n ≤ V.card → (∀ p ∈ M, ∃ D : Finset (AffineSubspace ℝ ℝ²), τ*n ≤ D.card ∧
      ∀ L ∈ D, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    let A := (Fintype.piFinset fun _ : Fin 6 => U).filter fun a => LinearIndependent ℝ (fun i => (![1,a i 0,a i 1,a i 0*a i 1,(a i 0)^2,(a i 1)^2] : Fin 6 → ℝ))
    ρ*n^6 ≤ (A.filter fun a => ρ*M.card ≤ (M.filter fun p => ∀ i, p ≠ a i ∧ line[ℝ,p,a i] ∈ linesWithPointsFor 4 (U : Set ℝ²)).card).card →
    (∀ a ∈ ((Fintype.piFinset fun _ : Fin 4 => U).filter fun a => (Function.Injective a ∧ ¬ (∀ i, a i ∈ line[ℝ,a 0,a 1]))), ∀ k : Option ℝ, ((M.filter fun w => R a w = k).card : ℝ) < η*n) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧ c*n ≤ (M.filter fun p => eval (fun i => p i) F = 0).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1.H3 := by
  classical
  intro hextract hfiber hinverse τ δ hτ hδ
  let ρ : ℝ := (τ/2)^6/2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨d,c,η,hc,hη,N,hI⟩ := hinverse τ δ ρ hτ hδ hρ
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge (8/τ)
  refine ⟨max 2 d,min η c,lt_min hη hc,max N₀ N,?_⟩
  intro n U M K V hn hU hM hK hV h4 hnc hk haxis hsat hKV hm hv hdeg
  have hn₀ : 8 ≤ τ*n := by
    have hh : (N₀ : ℝ) ≤ n := by exact_mod_cast (le_max_left N₀ N).trans hn
    have h := (div_le_iff₀ hτ).mp (hN₀.trans hh)
    linarith
  have hMpos : 0 < M.card := by have h := Finset.card_le_card hK; omega
  have hA := hextract n τ hτ hn₀ U M hU hM hMpos hdeg
  let A := (Fintype.piFinset fun _ : Fin 4 => U).filter fun a => (Function.Injective a ∧ ¬ (∀ i, a i ∈ line[ℝ,a 0,a 1]))
  let b := fun a c w : ℝ² => (c 0-a 0)*(w 1-a 1)-(c 1-a 1)*(w 0-a 0)
  let R := fun (a : Fin 4 → ℝ²) (w : ℝ²) =>
    let D := b (a 0) (a 2) w * b (a 1) (a 3) w
    if D=0 then none else some (b (a 0) (a 1) w * b (a 2) (a 3) w / D)
  by_cases hthin : ∀ a ∈ A, ∀ k : Option ℝ, ((M.filter fun w => R a w = k).card : ℝ) < η*n
  · obtain ⟨F,hF,hd,hcap⟩ := hI n U M K V ((le_max_right N₀ N).trans hn) hU hM hK hV h4
      hnc hk haxis hsat hKV hm hv hdeg hA hthin
    exact ⟨F,hF,hd.trans (le_max_right _ _), (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hcap⟩
  · push Not at hthin
    obtain ⟨a,ha,k,hheavy⟩ := hthin
    obtain ⟨F,hF,hd,hf⟩ := hfiber a (Finset.mem_filter.mp ha).2 k
    have sub : (M.filter fun w => R a w = k) ⊆ M.filter (fun w => eval (fun i => w i) F = 0) := by
      intro w hw
      obtain ⟨hw,hh⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hw,hf w hh⟩
    exact ⟨F,hF,hd.trans (le_max_left _ _),(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (hheavy.trans (by exact_mod_cast Finset.card_le_card sub))⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1_H3_R1
