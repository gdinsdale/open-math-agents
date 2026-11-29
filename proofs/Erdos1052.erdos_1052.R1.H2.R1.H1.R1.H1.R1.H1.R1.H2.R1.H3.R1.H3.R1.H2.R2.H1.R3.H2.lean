import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2_H1_R3
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Int.NatAbs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.FieldTheory.Finite.Basic

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R2.H1.R3.H2
-- Credit: @gdinsdale

namespace Erdos1052.Ternary

private noncomputable def layer (d : ℕ) : ℕ :=
  ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs

private theorem layer_product {n : ℕ} (ho : Odd n) :
    ∏ d ∈ n.divisors, layer d = 2^n+1 := by
  have hn : 0<n := by have := Nat.odd_iff.mp ho; omega
  have h := congrArg (Polynomial.eval (-2 : ℤ)) (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  rw [Polynomial.eval_prod] at h
  have h' := congrArg Int.natAbsHom h
  rw [map_prod] at h'
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,
    ho.neg_pow] at h'
  have hneg : (-(2:ℤ)^n - 1) = -((2:ℤ)^n+1) := by ring
  change (∏ d ∈ n.divisors, layer d) = ((-(2:ℤ)^n)-1).natAbs at h'
  rw [hneg,Int.natAbs_neg] at h'
  rw [show (2:ℤ)^n+1 = ((2^n+1:ℕ):ℤ) by push_cast; rfl] at h'
  exact h'

private theorem sqdiv_card {n : ℕ} (hn : n≠0) :
    (n.divisors.filter Squarefree).card = 2^n.primeFactors.card := by
  have h := Nat.sum_divisors_filter_squarefree (α:=ℕ) (f:=fun _ => 1) hn
  simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_powerset] at h
  rw [Nat.factors_eq] at h
  exact h

private theorem layer_mod {n : ℕ} (ho : Odd n) (hs : Squarefree n) :
    (layer n : ZMod 8) = 3 := by
  induction n using Nat.strong_induction_on with
  | h n IH =>
    have hn : n≠0 := by have := Nat.odd_iff.mp ho; omega
    have hprod := layer_product ho
    by_cases hn1 : n=1
    · subst n
      simp at hprod
      norm_num [hprod]
    have hn3 : 3≤n := by have := Nat.odd_iff.mp ho; omega
    have hf : n.primeFactors.card ≠ 0 := by
      simp [hn,hn1]
    have hcard := sqdiv_card hn
    rw [Nat.divisors_filter_squarefree_of_squarefree hs,←Nat.insert_self_properDivisors hn,
      Finset.card_insert_of_notMem Nat.self_notMem_properDivisors] at hcard
    have he : Even (2^n.primeFactors.card) := Nat.even_pow.mpr ⟨by decide, hf⟩
    have hodd : Odd n.properDivisors.card := by
      have := Nat.even_iff.mp he
      rw [Nat.odd_iff]
      omega
    have hp3 : (∏ d ∈ n.properDivisors, (layer d : ZMod 8)) = 3 := by
      calc
        _ = ∏ _ ∈ n.properDivisors, (3:ZMod 8) := Finset.prod_congr rfl (by
          intro d hd
          obtain ⟨hd,hlt⟩ := Nat.mem_properDivisors.mp hd
          exact IH d hlt (ho.of_dvd_nat hd) (hs.squarefree_of_dvd hd))
        _ = _ := by
          rw [Finset.prod_const]
          obtain ⟨k,hk⟩ := hodd
          rw [hk,pow_succ,pow_mul]
          rw [show (3:ZMod 8)^2 = 1 by decide,one_pow,one_mul]
    have h8 : (8:ℕ) ∣ 2^n := pow_dvd_pow 2 hn3
    have hzero := (ZMod.natCast_eq_zero_iff (2^n) 8).mpr h8
    have hmod := congrArg (fun j : ℕ => (j : ZMod 8)) hprod
    rw [←Nat.insert_self_properDivisors hn,Finset.prod_insert Nat.self_notMem_properDivisors] at hmod
    push_cast at hmod hzero
    rw [hp3,hzero,zero_add] at hmod
    calc
      (layer n:ZMod 8) = (layer n:ZMod 8) * (3*3) := by rw [show (3:ZMod 8)*3=1 by decide, mul_one]
      _ = 3 := by rw [←mul_assoc,hmod,one_mul]
private theorem weight_le {w : ℕ → ℕ}
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y)=w x+w y)
    {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hd : x ∣ y) : w x ≤ w y := by
  obtain ⟨a, rfl⟩ := hd
  have h : a ≠ 0 := fun h => by simp [h] at hy
  rw [mul x a hx h]
  omega

private theorem has_factor {n m : ℕ} (hn : n ≠ 0) (hm : 1 < m) (hnm : n % m ≠ 1) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p % m ≠ 1 := by
  by_contra! h
  have all (l : List ℕ) (hl : ∀ p ∈ l, p%m = 1) : l.prod % m = 1 := by
    induction l with
    | nil => exact Nat.mod_eq_of_lt hm
    | cons p l ih =>
      rw [List.prod_cons, Nat.mul_mod, hl p (by simp), ih (by intro q hq; exact hl q (by simp [hq]))]
      simpa using Nat.mod_eq_of_lt hm
  apply hnm
  rw [← Nat.prod_primeFactorsList hn]
  exact all _ (fun p hp => h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))

private theorem odd_residue_weight {w : ℕ → ℕ} (h3 : w 3=1)
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y)=w x+w y)
    (step : ∀ p : ℕ, p.Prime → 3<p → w p=w (p+1))
    {c : ℕ} (hc : Odd c) (hres : c%3 ≠ 1) : 1 ≤ w c := by
  have hcmod := Nat.odd_iff.mp hc
  have hc0 : c ≠ 0 := by omega
  obtain ⟨s,hs,hsd,hsmod⟩ := has_factor hc0 (by decide : 1<3) hres
  have hmon := weight_le mul hs.ne_zero hc0 hsd
  by_cases hs3 : s=3
  · simpa [hs3,h3] using hmon
  have hs2 : s ≠ 2 := by rintro rfl; omega
  have hsp := hs.two_le
  have hbig : 3 < s := by omega
  have ns : ¬3∣s := fun hh => hs3 ((Nat.prime_dvd_prime_iff_eq (by decide) hs).mp hh).symm
  have hd : 3 ∣ s+1 := by omega
  have h := weight_le mul (by decide : 3≠0) (Nat.succ_ne_zero _) hd
  rw [h3, ← step s hs hbig] at h
  omega

private theorem three_mod_eight_weight {w : ℕ → ℕ} (h3 : w 3=1)
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y)=w x+w y)
    (step : ∀ p : ℕ, p.Prime → 3<p → w p=w (p+1))
    {r : ℕ} (hr : r.Prime) (hmod : r%8=3) : 1 ≤ w r := by
  by_cases hres : r%3=1
  · let c := (r+1)/4
    have hc : r+1 = 4*c := by dsimp [c]; omega
    have hcodd : Odd c := by rw [Nat.odd_iff]; dsimp [c]; omega
    have hcbad : c%3 ≠ 1 := by omega
    have hpos := odd_residue_weight h3 mul step hcodd hcbad
    have hm := weight_le mul (x:=c) (by dsimp [c]; omega) (Nat.succ_ne_zero r) (show c∣r+1 by rw [hc]; exact dvd_mul_left _ _)
    have hs := step r hr (by omega)
    simpa [hs] using hpos.trans hm
  · exact odd_residue_weight h3 mul step (by rw [Nat.odd_iff]; omega) hres

private theorem divisor_mod_eight {q r : ℕ} (hq : Odd q) (hr : r.Prime) (hr2 : r≠2)
    (hd : r∣2^q+1) : r%8=1 ∨ r%8=3 := by
  let : Fact r.Prime := ⟨hr⟩
  have hzero := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast at hzero
  obtain ⟨b,hb⟩ := hq
  apply (ZMod.exists_sq_eq_neg_two_iff hr2).mp
  refine ⟨(2:ZMod r)^(b+1),?_⟩
  have hneg : (2:ZMod r)^q = -1 := eq_neg_of_add_eq_zero_left hzero
  calc
    (-2 : ZMod r) = 2*(2:ZMod r)^q := by rw [hneg]; ring
    _ = _ := by rw [←pow_succ',←pow_add]; congr 1; omega


private theorem weight_prod_sum {w : ℕ → ℕ}
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x+w y)
    {S : Finset ℕ} {f : ℕ → ℕ} (hn : ∀ d∈S, f d ≠ 0) :
    w (∏ d ∈ S, f d) = ∑ d ∈ S, w (f d) := by
  induction S using Finset.induction_on with
  | empty =>
    have h := mul 1 1 (by decide) (by decide)
    simp at *
    omega
  | @insert a S ha IH =>
    have hn' : ∀ d∈S, f d ≠ 0 := fun d hd => hn d (Finset.mem_insert_of_mem hd)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      mul _ _ (hn a (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hn'), IH hn']

/-- Every squarefree divisor of an odd index supplies a cyclotomic factor with
positive ternary weight. This counts all layers with their multiplicity. -/
theorem two_pow_card_primeFactors_le {w : ℕ → ℕ} (h3 : w 3 = 1)
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x+w y)
    (step : ∀ p : ℕ, p.Prime → 3<p → w p=w (p+1))
    {n : ℕ} (ho : Odd n) : 2^n.primeFactors.card ≤ w (2^n+1) := by
  classical
  have hn : n≠0 := by have := Nat.odd_iff.mp ho; omega
  have eqn := layer_product ho
  have hdvd (d) (hd : d∈n.divisors) : layer d ∣ 2^n+1 := eqn ▸ Finset.dvd_prod_of_mem _ hd
  have hnon (d) (hd : d∈n.divisors) : layer d ≠ 0 := by
    have := hdvd d hd
    rintro heq
    simp [heq] at this
  have hcharge (d) (hd : d∈n.divisors) (hs : Squarefree d) : 1 ≤ w (layer d) := by
    have hm := layer_mod (ho.of_dvd_nat (Nat.dvd_of_mem_divisors hd)) hs
    have hm' := (ZMod.natCast_eq_natCast_iff (layer d) 3 8).mp hm
    change layer d % 8 = 3 % 8 at hm'
    obtain ⟨r,hr,hrd,hrm⟩ := has_factor (hnon _ hd) (by decide : 1<8) (by omega)
    have hrf := hrd.trans (hdvd _ hd)
    have hne2 : r≠2 := by
      rintro rfl
      have he := Nat.even_iff.mp (Nat.even_pow.mpr ⟨by decide,hn⟩ : Even (2^n))
      omega
    have h8 := (divisor_mod_eight ho hr hne2 hrf).resolve_left hrm
    exact (three_mod_eight_weight h3 mul step hr h8).trans (weight_le mul hr.ne_zero (hnon _ hd) hrd)
  rw [←eqn,weight_prod_sum mul hnon, ←sqdiv_card hn]
  calc
    _ = ∑ _ ∈ n.divisors.filter Squarefree, (1:ℕ) := by simp
    _ ≤ ∑ d ∈ n.divisors.filter Squarefree, w (layer d) := Finset.sum_le_sum (by
      intro d hd
      exact hcharge d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end Erdos1052.Ternary

open Finset

/-- Each prime-power layer of the Mersenne number contributes a new prime divisor. -/
theorem mersenne_prime_power_support (p k : ℕ) (hp : p.Prime) :
    k ≤ (2^(p^k)-1).primeFactors.card := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      let x : ℕ := 2^(p^k)
      let g : ℕ := ∑ i ∈ range p, x^i
      have expPos : 0 < p^k := pow_pos hp.pos _
      have xLarge : 2 ≤ x := by
        dsimp [x]
        exact Nat.succ_le_of_lt (Nat.one_lt_pow expPos.ne' (by decide))
      have xOne : 1 ≤ x := by omega
      have gLower : p ≤ g := calc
        p = ∑ _i ∈ range p, (1:ℕ) := by simp
        _ ≤ g := sum_le_sum fun i _ => Nat.succ_le_of_lt (pow_pos (by omega : 0 < x) i)
      have key : g * (x-1) + 1 = x^p := by
        simpa only [g, Nat.sub_add_cancel xOne] using geom_sum_mul_add (x-1) p
      have product : 2^(p^(k+1))-1 = (x-1)*g := by
        rw [pow_succ p k, pow_mul]
        change x^p-1 = _
        rw [← key, Nat.add_sub_cancel_right, mul_comm]
      have pFresh : ¬ p ∣ x-1 := by
        intro h
        let : Fact p.Prime := ⟨hp⟩
        have hx : (x : ZMod p) = 2 := by simp [x, Nat.cast_pow]
        have hz := (ZMod.natCast_eq_zero_iff (x-1) p).mpr h
        rw [Nat.cast_sub xOne, Nat.cast_one, hx, show (2 : ZMod p)-1=1 by ring] at hz
        exact one_ne_zero hz
      have separate : Disjoint (x-1).primeFactors g.primeFactors := by
        refine Finset.disjoint_left.mpr ?_
        intro q hqA hqG
        have hq := Nat.prime_of_mem_primeFactors hqA
        have haz := (ZMod.natCast_eq_zero_iff (x-1) q).mpr (Nat.dvd_of_mem_primeFactors hqA)
        rw [Nat.cast_sub xOne, Nat.cast_one] at haz
        have hxq : (x : ZMod q) = 1 := sub_eq_zero.mp haz
        have hgq : (g : ZMod q) = p := by simp [g, Nat.cast_sum, Nat.cast_pow, hxq]
        have hgz := (ZMod.natCast_eq_zero_iff g q).mpr (Nat.dvd_of_mem_primeFactors hqG)
        have hqp := (ZMod.natCast_eq_zero_iff p q).mp (hgq.symm.trans hgz)
        have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        exact pFresh (eq ▸ Nat.dvd_of_mem_primeFactors hqA)
      have gLarge : 1 < g := lt_of_lt_of_le hp.one_lt gLower
      have gPositive := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr gLarge)
      rw [product, Nat.primeFactors_mul (by omega) (by omega), Finset.card_union_of_disjoint separate]
      exact Nat.add_le_add ih gPositive

/-- The Mersenne number of index n has at least Ω(n) distinct prime factors. -/
theorem mersenne_prime_factor_multiplicities (n : ℕ) :
    n.primeFactorsList.length ≤ (2^n-1).primeFactors.card := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    simpa [hp.primeFactorsList_pow] using mersenne_prime_power_support p k hp
  | coprime a b ha hb hc ia ib =>
    have pos : 0 < a*b := Nat.mul_pos (by omega) (by omega)
    have hn : 2^(a*b)-1 ≠ 0 := by have := Nat.one_lt_pow pos.ne' (by decide : 1<2); omega
    have ca : (2^a-1).primeFactors ⊆ (2^(a*b)-1).primeFactors :=
      Nat.primeFactors_mono (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right _ _)) hn
    have cb : (2^b-1).primeFactors ⊆ (2^(a*b)-1).primeFactors :=
      Nat.primeFactors_mono (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left _ _)) hn
    have cop : (2^a-1).Coprime (2^b-1) := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.pow_sub_one_gcd_pow_sub_one,hc.gcd_eq_one]
      decide
    have hcard := Finset.card_le_card (Finset.union_subset ca cb)
    rw [Finset.card_union_of_disjoint cop.disjoint_primeFactors] at hcard
    have hlen := (Nat.perm_primeFactorsList_mul (a:=a) (b:=b) (by omega) (by omega)).length_eq
    rw [List.length_append] at hlen
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2_H1_R3.H2 := by
  intro t w ht h3 mul step cap
  have ho : Odd (2^t-1) := by
    have he := Nat.even_iff.mp (Nat.even_pow.mpr ⟨by decide,ht.ne'⟩ : Even (2^t))
    have hp := Nat.two_pow_pos t
    rw [Nat.odd_iff]
    omega
  have charge := Erdos1052.Ternary.two_pow_card_primeFactors_le h3 mul step ho
  have card : (2^t-1).primeFactors.card ≤ 2 := by
    by_contra! large
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 3 ≤ (2^t-1).primeFactors.card by omega)
    omega
  exact ⟨(mersenne_prime_factor_multiplicities t).trans card,card⟩
