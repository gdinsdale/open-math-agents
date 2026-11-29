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
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Positivity

/-! Count independent ambient sextuples by their common marked neighbors. -/

namespace OMA.MarkedConicCoordinates
open EuclideanGeometry Finset
open scoped Classical

def bracket (a b w : ℝ²) : ℝ :=
  (b 0 - a 0) * (w 1 - a 1) - (b 1 - a 1) * (w 0 - a 0)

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

lemma leading_zero_of_three_roots (r s t a b c : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : r+s*a+t*a^2=0) (hb : r+s*b+t*b^2=0) (hc : r+s*c+t*c^2=0) :
    t = 0 := by
  have hz : t * ((a-b)*(a-c)*(b-c)) = 0 := by
    linear_combination (b-c)*ha + (c-a)*hb + (a-b)*hc
  exact (mul_eq_zero.mp hz).resolve_right
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)) (sub_ne_zero.mpr hbc))

lemma coefficients_zero_of_three (r s t a b c : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : r+s*a+t*a^2=0) (hb : r+s*b+t*b^2=0) (hc : r+s*c+t*c^2=0) :
    r=0 ∧ s=0 ∧ t=0 := by
  have ht := leading_zero_of_three_roots r s t a b c hab hac hbc ha hb hc
  rw [ht] at ha hb
  have hx : s*(a-b) = 0 := by linear_combination ha-hb
  have hs := (mul_eq_zero.mp hx).resolve_right (sub_ne_zero.mpr hab)
  exact ⟨by simpa [hs] using ha,hs,ht⟩

end OMA.MarkedConicCoordinates

namespace OMA.MarkedPencilExtraction
open EuclideanGeometry Finset
open scoped Classical
open OMA.MarkedConicCoordinates

def spoke (U : Finset ℝ²) (w p : ℝ²) : Prop :=
  p ≠ w ∧ line[ℝ,p,w] ∈ linesWithPointsFor 4 (U : Set ℝ²)

noncomputable def quad (r s t u v z : ℝ) (p : ℝ²) : ℝ :=
  r+s*p 0+t*p 1+u*p 0*p 1+v*(p 0)^2+z*(p 1)^2

noncomputable def slope (p a : ℝ²) : ℝ := (a 1-p 1)/(a 0-p 0)

lemma choose_spoke_direction (U : Finset ℝ²) (p : ℝ²) (hp : p ∈ U)
    (L : AffineSubspace ℝ ℝ²) (hpL : p ∈ L) (h4 : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    ∃ a ∈ U, p ≠ a ∧ a ∈ L := by
  classical
  have num : ((U.filter fun w => w ∈ L).erase p).card = 3 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hp,hpL⟩),OMA.R_Erdos101_erdos_101_R1.four_points h4]
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((U.filter fun w => w ∈ L).erase p).card by omega)
  obtain ⟨hpa,hmem⟩ := mem_erase.mp ha
  exact ⟨a,(mem_filter.mp hmem).1,hpa.symm,(mem_filter.mp hmem).2⟩

lemma neighbors_cover (U : Finset ℝ²) (p : ℝ²) (D : Finset (AffineSubspace ℝ ℝ²))
    (hD : ∀ L ∈ D, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (P : ℝ² → Prop) (h : ∀ L ∈ D, ∃ a ∈ U, p ≠ a ∧ a ∈ L ∧ P a) :
    D.card ≤ (U.filter fun a => spoke U a p ∧ P a).card := by
  classical
  let N := U.filter fun a => spoke U a p ∧ P a
  have hs : D ⊆ N.image (fun a => line[ℝ,p,a]) := by
    intro L hL
    obtain ⟨a,ha,hpa,haL,hP⟩ := h L hL
    obtain ⟨hpL,h4⟩ := hD L hL
    have eqL := OMA.R_Erdos101_erdos_101_R1.line_through h4 hpL haL hpa
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,⟨hpa,eqL ▸ h4⟩,hP⟩,eqL⟩
  exact (card_le_card hs).trans card_image_le

lemma different_lines_different_slopes (p a b : ℝ²) (hpa : p ≠ a) (hpb : p ≠ b)
    (ha : a 0 ≠ p 0) (hb : b 0 ≠ p 0) (hL : line[ℝ,p,a] ≠ line[ℝ,p,b]) : slope p a ≠ slope p b := by
  intro h
  have hcross := (div_eq_div_iff (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)).mp h
  have hmem : b ∈ line[ℝ,p,a] := (mem_chord_iff hpa).mpr (by
    dsimp [bracket]
    linear_combination -hcross)
  apply hL
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p a) hmem hpb).symm

lemma root_of_contained_spoke (U : Finset ℝ²) (p a : ℝ²) (hp : p ∈ U)
    (haxne : a 0 ≠ p 0)
    (L : AffineSubspace ℝ ℝ²) (hpL : p ∈ L) (haL : a ∈ L) (hpa : p ≠ a)
    (h4 : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) (r s t u v z : ℝ)
    (hbad : ∀ w ∈ U, p ≠ w → w ∈ L → quad r s t u v z w = 0) :
    quad r s t u v z p=0 ∧ (s+u*p 1+2*v*p 0)+(t+u*p 0+2*z*p 1)*(slope p a)=0 ∧ v+u*(slope p a)+z*(slope p a)^2=0 := by
  classical
  let B := (U.filter fun w => w ∈ L).erase p
  have hB : B.card = 3 := by
    change ((U.filter fun w => w ∈ L).erase p).card = 3
    rw [card_erase_of_mem (mem_filter.mpr ⟨hp,hpL⟩),OMA.R_Erdos101_erdos_101_R1.four_points h4]
  obtain ⟨x,y,g,hx,hy,hg,hxy,hxg,hyg⟩ := Finset.two_lt_card_iff.mp (show 2 < B.card by omega)
  have hLine := OMA.R_Erdos101_erdos_101_R1.line_through h4 hpL haL hpa
  have data (w : ℝ²) (hw : w ∈ B) : ∃ e : ℝ, AffineMap.lineMap p a e = w ∧ quad r s t u v z w = 0 := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hw
    obtain ⟨hwU,hwL⟩ := mem_filter.mp hm
    obtain ⟨e,he⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hLine.symm ▸ hwL)
    exact ⟨e,he,hbad w hwU hne.symm hwL⟩
  obtain ⟨A,hA,ha0⟩ := data x hx
  obtain ⟨B',hB',hb0⟩ := data y hy
  obtain ⟨C,hC,hc0⟩ := data g hg
  let dx := a 0-p 0
  let dy := a 1-p 1
  have root (w : ℝ²) (e : ℝ) (he : AffineMap.lineMap p a e = w) (hz : quad r s t u v z w=0) :
      quad r s t u v z p +
      (s*dx+t*dy+u*(p 0*dy+p 1*dx)+2*v*p 0*dx+2*z*p 1*dy)*e +
      (v*dx^2+u*dx*dy+z*dy^2)*e^2=0 := by
    rw [← he] at hz
    simp only [quad,AffineMap.lineMap_apply_module,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hz
    dsimp [quad,dx,dy]
    linear_combination hz
  obtain ⟨hconst,hfirst,hlead⟩ := coefficients_zero_of_three _ _ _ A B' C
    (fun h => hxy (hA.symm.trans ((congrArg (AffineMap.lineMap p a) h).trans hB')))
    (fun h => hxg (hA.symm.trans ((congrArg (AffineMap.lineMap p a) h).trans hC)))
    (fun h => hyg (hB'.symm.trans ((congrArg (AffineMap.lineMap p a) h).trans hC)))
    (root x A hA ha0) (root y B' hB' hb0) (root g C hC hc0)
  have hdx : dx ≠ 0 := sub_ne_zero.mpr haxne
  refine ⟨hconst,?_,?_⟩
  · change (s+u*p 1+2*v*p 0)+(t+u*p 0+2*z*p 1)*(dy/dx)=0
    field_simp [hdx]
    linear_combination hfirst
  · change v+u*(dy/dx)+z*(dy/dx)^2=0
    field_simp [hdx]
    linear_combination hlead

lemma conic_escape (U : Finset ℝ²) (p : ℝ²) (hp : p ∈ U)
    (D : Finset (AffineSubspace ℝ ℝ²))
    (hD : ∀ L ∈ D, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (r s t u v z : ℝ) (hne : ¬ (r=0 ∧ s=0 ∧ t=0 ∧ u=0 ∧ v=0 ∧ z=0)) :
    D.card ≤ (U.filter fun a => spoke U a p ∧ quad r s t u v z a≠0).card + 4 := by
  classical
  let e : ℝ² := !₂[p 0,p 1+1]
  let vert := line[ℝ,p,e]
  let D' := D.erase vert
  have hpe : p ≠ e := by
    intro he
    have h := congrArg (fun z : ℝ² => z 1) he
    simp [e] at h
  have hD' (L : AffineSubspace ℝ ℝ²) (hL : L ∈ D') := hD L (mem_erase.mp hL).2
  have nonvert (L : AffineSubspace ℝ ℝ²) (hL : L ∈ D') (a : ℝ²)
      (hpa : p ≠ a) (haL : a ∈ L) : a 0 ≠ p 0 := by
    intro ha0
    have ham : a ∈ vert := (mem_chord_iff hpe).mpr (by simp [bracket,e,ha0])
    have eqL := OMA.R_Erdos101_erdos_101_R1.line_through (hD' L hL).2 (hD' L hL).1 haL hpa
    have eqv : line[ℝ,p,a] = vert :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p e) ham hpa
    exact (mem_erase.mp hL).1 (eqL.symm.trans eqv)
  let P := fun L : AffineSubspace ℝ ℝ² => ∃ a ∈ U, p ≠ a ∧ a ∈ L ∧ quad r s t u v z a ≠ 0
  let G := D'.filter P
  let B := D'.filter (fun L => ¬ P L)
  have bad : B.card ≤ 2 := by
    by_contra! hc
    obtain ⟨I,J,K,hI,hJ,hK,hIJ,hIK,hJK⟩ := two_lt_card_iff.mp hc
    have chooseDir (L : AffineSubspace ℝ ℝ²) (hL : L ∈ B) :
        ∃ a : ℝ², p ≠ a ∧ a 0 ≠ p 0 ∧ line[ℝ,p,a] = L ∧ quad r s t u v z p=0 ∧ (s+u*p 1+2*v*p 0)+(t+u*p 0+2*z*p 1)*(slope p a)=0 ∧ v+u*(slope p a)+z*(slope p a)^2=0 := by
      obtain ⟨hLD,hbad⟩ := mem_filter.mp hL
      obtain ⟨hpL,h4⟩ := hD' L hLD
      obtain ⟨a,ha,hpa,haL⟩ := choose_spoke_direction U p hp L hpL h4
      have eqL := OMA.R_Erdos101_erdos_101_R1.line_through h4 hpL haL hpa
      have diff := nonvert L hLD a hpa haL
      refine ⟨a,hpa,diff,eqL,root_of_contained_spoke U p a hp diff L hpL haL hpa h4 r s t u v z ?_⟩
      intro w hw hwne hwL
      exact by_contra (fun hnz => hbad ⟨w,hw,hwne,hwL,hnz⟩)
    obtain ⟨a,ha,ha0,eI,zeroI⟩ := chooseDir I hI
    obtain ⟨b,hb,hb0,eJ,zeroJ⟩ := chooseDir J hJ
    obtain ⟨c,hc,hc0,eK,zeroK⟩ := chooseDir K hK
    have hab := different_lines_different_slopes p a b ha hb ha0 hb0 (by simpa [eI,eJ] using hIJ)
    have hac := different_lines_different_slopes p a c ha hc ha0 hc0 (by simpa [eI,eK] using hIK)
    have hbc := different_lines_different_slopes p b c hb hc hb0 hc0 (by simpa [eJ,eK] using hJK)
    obtain ⟨hv,hu,hz⟩ := coefficients_zero_of_three v u z _ _ _ hab hac hbc zeroI.2.2 zeroJ.2.2 zeroK.2.2
    have firstA : s+t*slope p a=0 := by simpa [hu,hv,hz] using zeroI.2.1
    have firstB : s+t*slope p b=0 := by simpa [hu,hv,hz] using zeroJ.2.1
    have hprod : t*(slope p a-slope p b)=0 := by linear_combination firstA-firstB
    have ht := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hab)
    have hs : s=0 := by simpa [ht] using firstA
    have hr : r=0 := by simpa [quad,hs,ht,hu,hv,hz] using zeroI.1
    exact hne ⟨hr,hs,ht,hu,hv,hz⟩
  have hg := neighbors_cover U p G (fun L hL => hD' L (mem_filter.mp hL).1)
    (fun a => quad r s t u v z a≠0) (fun L hL => (mem_filter.mp hL).2)
  have hcard : G.card+B.card=D'.card := card_filter_add_card_filter_not (s := D') P
  have hh : D'.card ≤ (U.filter fun a => spoke U a p ∧ quad r s t u v z a≠0).card + 2 := by
    refine hcard.symm.le.trans (Nat.add_le_add ?_ bad)
    apply hg.trans
    apply card_le_card
    intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ha
  have erased : D.card ≤ D'.card+1 := by
    by_cases h : vert ∈ D
    · have eq : D'.card = D.card-1 := card_erase_of_mem h
      omega
    · simp [D',erase_eq_of_notMem h]
  omega

end OMA.MarkedPencilExtraction


namespace OMA.MarkedPencilExtraction
open EuclideanGeometry Finset
open scoped Classical

noncomputable def quadraticLift (p : ℝ²) : Fin 6 → ℝ := ![1,p 0,p 1,p 0*p 1,(p 0)^2,(p 1)^2]

lemma quadratic_span_escape (U : Finset ℝ²) (p : ℝ²) (hp : p ∈ U)
    (D : Finset (AffineSubspace ℝ ℝ²))
    (hD : ∀ L ∈ D, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (W : Submodule ℝ (Fin 6 → ℝ)) (hW : W < ⊤) :
    D.card ≤ (U.filter fun a => spoke U a p ∧ quadraticLift a ∉ W).card + 4 := by
  classical
  obtain ⟨f,hf,hw⟩ := W.exists_le_ker_of_lt_top hW
  let c (i : Fin 6) := f (Pi.single i 1)
  have expand (x : Fin 6 → ℝ) : f x = ∑ i, x i * c i := by
    have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
    conv_lhs => rw [hx]
    simp [c]
  have hnz : ¬ (c 0=0 ∧ c 1=0 ∧ c 2=0 ∧ c 3=0 ∧ c 4=0 ∧ c 5=0) := by
    rintro ⟨h0,h1,h2,h3,h4,h5⟩
    apply hf
    apply LinearMap.ext
    intro z
    rw [expand]
    simp [Fin.sum_univ_six,h0,h1,h2,h3,h4,h5]
  have bound := conic_escape U p hp D hD (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) hnz
  apply bound.trans
  apply Nat.add_le_add_right
  apply card_le_card
  intro a ha
  obtain ⟨ha,hs,hv⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha,hs,?_⟩
  intro ham
  apply hv
  have hx : f (quadraticLift a) = 0 := hw ham
  rw [expand] at hx
  simp [Fin.sum_univ_six,quadraticLift] at hx
  dsimp [quad]
  linear_combination hx

end OMA.MarkedPencilExtraction


namespace OMA.MarkedPencilExtraction
open Finset
open scoped Classical BigOperators

noncomputable def independentTuples {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : X → V) (T : Finset X) (k : ℕ) : Finset (Fin k → X) :=
  (Fintype.piFinset fun _ : Fin k => T).filter fun a => LinearIndependent ℝ (v ∘ a)

lemma greedy_tuples_bound {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : X → V) (T : Finset X) (d : ℝ) (hd : 0 ≤ d) (m : ℕ)
    (away : ∀ k < m, ∀ a : Fin k → X,
      d ≤ (T.filter fun x => v x ∉ Submodule.span ℝ (Set.range (v ∘ a))).card) :
    ∀ k ≤ m, d^k ≤ (independentTuples v T k).card := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    have h : (independentTuples v T 0).Nonempty := by
      refine ⟨Fin.elim0,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => Fin.elim0 i),?_⟩⟩
      exact linearIndependent_empty_type
    simpa using (show 1 ≤ ((independentTuples v T 0).card : ℝ) by exact_mod_cast card_pos.mpr h)
  | succ k ih =>
    intro hk
    let A := independentTuples v T k
    let E (a : Fin k → X) := T.filter fun x => v x ∉ Submodule.span ℝ (Set.range (v ∘ a))
    let extns (a : Fin k → X) : Finset (Fin (k+1) → X) := (E a).image (fun x => Fin.cons (α := fun _ => X) x a)
    have disj : (A : Set (Fin k → X)).PairwiseDisjoint extns := by
      intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      obtain ⟨y,_,he⟩ := mem_image.mp hz'
      exact hab (Fin.cons_injective2 he).2.symm
    have sub : A.biUnion extns ⊆ independentTuples v T (k+1) := by
      intro a ha
      obtain ⟨b,hb,hab⟩ := mem_biUnion.mp ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hab
      obtain ⟨hx,hn⟩ := mem_filter.mp hx
      obtain ⟨hb,hi⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,?_⟩
      · exact Fin.cases (by simpa using hx) (fun i => by simpa using Fintype.mem_piFinset.mp hb i)
      · have eq : v ∘ Fin.cons x b = Fin.cons (v x) (v ∘ b) := by
          ext i
          exact Fin.cases (by simp) (fun i => by simp) i
        rw [eq,linearIndependent_finCons]
        exact ⟨hi,hn⟩
    have hcard (a : Fin k → X) : (extns a).card = (E a).card :=
      card_image_of_injective _ (fun x y h => by simpa using congrFun h 0)
    have hc : (∑ a ∈ A, (E a).card) ≤ (independentTuples v T (k+1)).card := by
      have h := card_le_card sub
      rwa [card_biUnion disj,Finset.sum_congr rfl (fun a _ => hcard a)] at h
    calc
      d^(k+1) = d^k*d := pow_succ _ _
      _ ≤ (A.card : ℝ)*d := mul_le_mul_of_nonneg_right (ih (by omega)) hd
      _ = ∑ _a ∈ A, d := by simp
      _ ≤ ∑ a ∈ A, ((E a).card : ℝ) := sum_le_sum (fun a _ => away k (by omega) a)
      _ ≤ _ := by exact_mod_cast hc

end OMA.MarkedPencilExtraction


namespace OMA.MarkedPencilExtraction
open Finset EuclideanGeometry
open scoped Classical BigOperators

noncomputable def common (U M : Finset ℝ²) (q : Fin 6 → ℝ²) :=
  M.filter fun p => ∀ i, spoke U (q i) p

noncomputable def abundant (U M : Finset ℝ²) (ρ : ℝ) :=
  (independentTuples quadraticLift U 6).filter fun q => ρ * M.card ≤ (common U M q).card

lemma local_sextuples (n : ℕ) (τ : ℝ) (ht : 0 < τ) (hn : 8 ≤ τ*n)
    (U : Finset ℝ²) (p : ℝ²) (hp : p ∈ U)
    (D : Finset (AffineSubspace ℝ ℝ²)) (hcount : τ*n ≤ D.card)
    (hD : ∀ L ∈ D, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    (τ*n/2)^6 ≤ ((independentTuples quadraticLift U 6).filter fun q => ∀ i, spoke U (q i) p).card := by
  classical
  let T := U.filter (fun q => spoke U q p)
  have away (k : ℕ) (hk : k < 6) (q : Fin k → ℝ²) :
      τ*n/2 ≤ (T.filter fun x => quadraticLift x ∉ Submodule.span ℝ (Set.range (quadraticLift ∘ q))).card := by
    let W := Submodule.span ℝ (Set.range (quadraticLift ∘ q))
    have hW : W < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      intro he
      have ha := finrank_le_of_span_eq_top he
      simp at ha
      omega
    have a := quadratic_span_escape U p hp D hD W hW
    have eq : (U.filter fun x => spoke U x p ∧ quadraticLift x ∉ W) = T.filter fun x => quadraticLift x ∉ W := by
      ext x
      simp [T,and_assoc]
    rw [eq] at a
    have a' : (D.card : ℝ) ≤ (T.filter fun x => quadraticLift x ∉ W).card + (4 : ℝ) := by exact_mod_cast a
    change τ*n/2 ≤ ((T.filter fun x => quadraticLift x ∉ W).card : ℝ)
    linarith
  have hc := greedy_tuples_bound quadraticLift T (τ*n/2) (by positivity) 6 away 6 (by decide)
  have sub : independentTuples quadraticLift T 6 ⊆
      (independentTuples quadraticLift U 6).filter (fun q => ∀ i, spoke U (q i) p) := by
    intro q hq
    obtain ⟨hT,hi⟩ := mem_filter.mp hq
    have hd (i) : q i ∈ U ∧ spoke U (q i) p := mem_filter.mp (Fintype.mem_piFinset.mp hT i)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => (hd i).1),hi⟩,
      fun i => (hd i).2⟩
  exact hc.trans (by exact_mod_cast card_le_card sub)

lemma abundant_sextuples (n : ℕ) (τ : ℝ) (ht : 0 < τ) (hn : 8 ≤ τ*n)
    (U M : Finset ℝ²) (hU : U.card ≤ n) (hM : M ⊆ U) (hm : 0 < M.card)
    (hdeg : ∀ p ∈ M, ∃ D : Finset (AffineSubspace ℝ ℝ²), τ*n ≤ D.card ∧
      ∀ L ∈ D, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    let ρ := (τ/2)^6/2
    ρ * n^6 ≤ (abundant U M ρ).card := by
  classical
  intro ρ
  let A := independentTuples quadraticLift U 6
  let G := abundant U M ρ
  let e := fun q : Fin 6 → ℝ² => ((common U M q).card : ℝ)
  have hM' : (0 : ℝ) < M.card := by exact_mod_cast hm
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have lb : (τ*n/2)^6*M.card ≤ ∑ q ∈ A, e q := by
    calc
      _ = ∑ _p ∈ M, (τ*n/2)^6 := by simp; ring
      _ ≤ ∑ p ∈ M, ((A.filter fun q => ∀ i, spoke U (q i) p).card : ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨D,hD,hL⟩ := hdeg p hp
        exact local_sextuples n τ ht hn U p (hM hp) D hD hL
      _ = _ := by
        have eq : (∑ p ∈ M, (A.filter fun q => ∀ i, spoke U (q i) p).card) =
            ∑ q ∈ A, (M.filter fun p => ∀ i, spoke U (q i) p).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p (q : Fin 6 → ℝ²) => ∀ i, spoke U (q i) p)
        dsimp [e,common]
        exact_mod_cast eq
  have capA : A.card ≤ n^6 := by
    calc
      _ ≤ (Fintype.piFinset fun _ : Fin 6 => U).card := card_le_card (filter_subset _ _)
      _ = U.card^6 := Fintype.card_piFinset_const _ _
      _ ≤ _ := Nat.pow_le_pow_left hU _
  have cap (q : Fin 6 → ℝ²) : e q ≤ M.card := by
    dsimp [e,common]
    exact_mod_cast card_le_card (filter_subset _ _)
  have heq : A.filter (· ∈ G) = G := by
    ext q
    exact mem_filter.trans ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  have hub : ∑ q ∈ A, e q ≤ G.card*M.card + (n:ℝ)^6*(ρ*M.card) := by
    calc
      _ ≤ ∑ q ∈ A, ((if q ∈ G then 1 else 0 : ℝ)*M.card + ρ*M.card) := by
        apply sum_le_sum
        intro q hq
        by_cases hg : q ∈ G
        · simpa [hg] using (cap q).trans (le_add_of_nonneg_right (mul_nonneg hρ.le hM'.le))
        · have hl : ¬ ρ*M.card ≤ e q := fun hh => hg (mem_filter.mpr ⟨hq,hh⟩)
          simpa [hg] using (lt_of_not_ge hl).le
      _ = (G.card:ℝ)*M.card + (A.card:ℝ)*(ρ*M.card) := by
        simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_boole,heq,Finset.sum_const,nsmul_eq_mul]
        ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (show (A.card:ℝ) ≤ (n:ℝ)^6 by exact_mod_cast capA) (mul_nonneg hρ.le hM'.le))
  apply (mul_le_mul_iff_left₀ hM').mp
  have he : (τ*n/2)^6 = 2*ρ*(n:ℝ)^6 := by dsimp [ρ]; ring
  rw [he] at lb
  change ρ * (n:ℝ)^6 * M.card ≤ (G.card:ℝ)*M.card
  linarith

end OMA.MarkedPencilExtraction


open OMA.MarkedPencilExtraction

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1_H3_R1.H1 := by
  classical
  intro n τ ht hn U M hU hM hm hdeg
  have e := abundant_sextuples n τ ht hn U M hU hM hm hdeg
  apply e.trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro a ha
  obtain ⟨ha,hh⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha,hi⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha,hi⟩,?_⟩
  apply hh.trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  simp only [common,Finset.mem_filter] at hp ⊢
  exact hp
