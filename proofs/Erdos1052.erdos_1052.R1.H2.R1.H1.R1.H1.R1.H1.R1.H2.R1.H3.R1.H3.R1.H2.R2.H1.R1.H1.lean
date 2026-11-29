import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2_H1_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Int.NatAbs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R2.H1.R1.H1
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


private theorem even_mersenne_three {t : ℕ} (ht : 33≤t) (he : Even t)
    (h6 : ¬6∣t) (h8 : ¬8∣t) : 3 ≤ (2^t-1).primeFactors.card := by
  have hpar := Nat.even_iff.mp he
  obtain ⟨k,hk,hodd,hk3,hd⟩ : ∃ k : ℕ, 5≤k ∧ Odd k ∧ ¬3∣k ∧ 2*k∣t := by
    by_cases h4 : 4∣t
    · refine ⟨t/4,by omega, Nat.odd_iff.mpr (by omega),by omega,?_⟩
      exact ⟨2,by omega⟩
    · refine ⟨t/2,by omega, Nat.odd_iff.mpr (by omega),by omega,?_⟩
      exact ⟨1,by omega⟩
  have even_pow := Nat.even_iff.mp (Nat.even_pow.mpr ⟨by decide,by omega⟩ : Even (2^k))
  have h3 : 3 ∣ 2^k+1 := by simpa using hodd.nat_add_dvd_pow_add_pow 2 1
  have h9 : ¬9∣2^k+1 := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff _ 9).mpr h
    push_cast at hz
    have per : (2:ZMod 9)^k = 2^(k%6) := by
      conv_lhs => rw [←Nat.mod_add_div k 6, pow_add,pow_mul]
      simp [show (2:ZMod 9)^6=1 by decide]
    rw [per] at hz
    have hkodd := Nat.odd_iff.mp hodd
    rcases (show k%6=1 ∨ k%6=5 by omega) with hm|hm
    · rw [hm] at hz
      exact (by decide : (2:ZMod 9)^1+1≠0) hz
    · rw [hm] at hz
      exact (by decide : (2:ZMod 9)^5+1≠0) hz
  obtain ⟨v,hv⟩ := h3
  have hx := Nat.pow_le_pow_right (by decide : 0<2) hk
  have hvlarge : 1<v := by norm_num at hx; omega
  have hmlarge : 1<2^k-1 := by norm_num at hx; omega
  obtain ⟨a,ha,hda⟩ := Nat.exists_prime_and_dvd (n:=2^k-1) (by omega)
  obtain ⟨b,hb,hdb⟩ := Nat.exists_prime_and_dvd (n:=v) (by omega)
  have hbf : b∣2^k+1 := hdb.trans (hv ▸ dvd_mul_left _ _)
  have ha3 : a≠3 := by rintro rfl; omega
  have hb3 : b≠3 := by
    rintro rfl
    obtain ⟨c,hc⟩ := hdb
    exact h9 ⟨c,by omega⟩
  have hab : a≠b := by
    rintro rfl
    have h2 := Nat.dvd_sub hbf hda
    rw [show (2^k+1)-(2^k-1)=2 by omega] at h2
    have ha2 := (Nat.prime_dvd_prime_iff_eq ha (by decide : Nat.Prime 2)).mp h2
    subst a
    omega
  have fact : 2^(2*k)-1=(2^k-1)*(2^k+1) := by
    rw [show 2*k=k+k by omega,pow_add]
    have hpos := Nat.two_pow_pos k
    let z := 2^k-1
    have hz : 2^k=z+1 := by dsimp [z]; omega
    change _ = z*_
    rw [hz]
    exact Nat.sub_eq_of_eq_add (by ring)
  have hm := Nat.pow_sub_one_dvd_pow_sub_one 2 hd
  rw [fact] at hm
  have h3f : 3∣2^t-1 := (dvd_mul_of_dvd_right (show 3∣2^k+1 from ⟨v,hv⟩) _).trans hm
  have haf : a∣2^t-1 := (dvd_mul_of_dvd_left hda _).trans hm
  have hbf' : b∣2^t-1 := (dvd_mul_of_dvd_right hbf _).trans hm
  have htpos : 2^t-1≠0 := by have := Nat.one_lt_pow (by omega : t≠0) (by decide : 1<2); omega
  have sub : ({a,b,3}:Finset ℕ) ⊆ (2^t-1).primeFactors := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨ha,haf,htpos⟩
    · exact Nat.mem_primeFactors.mpr ⟨hb,hbf',htpos⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide,h3f,htpos⟩
  simpa [hab,ha3,hb3] using Finset.card_le_card sub


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2_H1_R1.H1 := by
  refine ⟨0,?_⟩
  intro t weight ht hw
  dsimp only
  intro _binary _ternary _visits _prime he prior _new budget
  have support := even_mersenne_three ht he (prior 6 (by decide)) (prior 8 (by decide))
  have ho : Odd (2^t-1) := by
    have hpar := Nat.even_iff.mp (Nat.even_pow.mpr ⟨by decide,by omega⟩ : Even (2^t))
    have hpos := Nat.two_pow_pos t
    rw [Nat.odd_iff]
    omega
  obtain ⟨_,h3,mul,hs⟩ := hw 0 1 (fun _=>0)
  have step : ∀ q : ℕ, q.Prime → 3<q → weight 0 1 (fun _=>0) q=weight 0 1 (fun _=>0) (q+1) := by
    simpa using hs
  have low := Erdos1052.Ternary.two_pow_card_primeFactors_le h3 mul step ho
  have pow := Nat.pow_le_pow_right (by decide : 0<2) support
  have cap := budget (2^t-1) 1 (by simp)
  simp at cap
  omega
