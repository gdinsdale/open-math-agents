import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2_H1_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.PrimeFin
import Mathlib.FieldTheory.Finite.Basic

namespace Erdos1052.Ternary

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

private theorem prime_divisor_at {q : ℕ} (hq : q.Prime) (hq2 : q≠2) (hq3 : q≠3) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 3 ∧ r % 8 = 3 ∧ r ∣ 2^q+1 := by
  have qo : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left hq2)
  have qmod := Nat.odd_iff.mp qo
  have three : 3 ∣ 2^q+1 := by simpa using qo.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨b,hb⟩ := three
  have h8dv : 2^3 ∣ 2^q := pow_dvd_pow _ (by have := hq.two_le; omega)
  have hbmod : b%8=3 := by norm_num at h8dv; omega
  obtain ⟨r,rprime,rd,rm⟩ := has_factor (by omega : b≠0) (by decide : 1<8) (by omega)
  have rd' : r ∣ 2^q+1 := rd.trans (hb ▸ dvd_mul_left b 3)
  have rne2 : r≠2 := by rintro rfl; omega
  have hmod := (divisor_mod_eight qo rprime rne2 rd').resolve_left rm
  refine ⟨r,rprime,?_,hmod,rd'⟩
  rintro rfl
  have h9 : 9 ∣ 2^q+1 := by
    obtain ⟨a,ha⟩ := rd
    exact ⟨a,by omega⟩
  have h0 := (ZMod.natCast_eq_zero_iff _ 9).mpr h9
  push_cast at h0
  have hr3 : ¬3∣q := fun h => hq3 ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h).symm
  have hmodq : q%6=1 ∨ q%6=5 := by omega
  have hper : (2:ZMod 9)^q=(2:ZMod 9)^(q%6) := by
    conv_lhs => rw [←Nat.mod_add_div q 6, pow_add, pow_mul]
    simp [show (2:ZMod 9)^6=1 by decide]
  rw [hper] at h0
  rcases hmodq with h|h
  · rw [h] at h0
    exact (by decide : (2:ZMod 9)^1+1≠0) h0
  · rw [h] at h0
    exact (by decide : (2:ZMod 9)^5+1≠0) h0

private theorem lift_to_four {q r : ℕ} (hd : r ∣ 2^q+1) : r ∣ 4^q-1 := by
  have hzero := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast at hzero
  have hneg : (2:ZMod r)^q = -1 := eq_neg_of_add_eq_zero_left hzero
  apply (ZMod.natCast_eq_zero_iff _ r).mp
  have hpos : 0 < (4:ℕ)^q := pow_pos (by decide) _
  rw [Nat.cast_sub hpos, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (4:ZMod r) = 2*2 by norm_num, mul_pow, hneg]
  ring

private theorem weight_product {w : ℕ → ℕ}
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y)=w x+w y)
    (S : Finset ℕ) (h : ∀ p∈S, 0<p ∧ 1 ≤ w p) :
    S.card ≤ w (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hp' := h p (Finset.mem_insert_self _ _)
    have hs (q) (hq : q∈S) := h q (Finset.mem_insert_of_mem hq)
    have hprod : 0 < ∏ q ∈ S, q := Finset.prod_pos (fun q hq => (hs q hq).1)
    rw [Finset.card_insert_of_notMem hp,Finset.prod_insert hp,mul _ _ hp'.1.ne' hprod.ne']
    have hi := ih hs
    omega

/-- Distinct prime factors of an odd exponent coprime to 3 force distinct,
positively weighted prime factors of its shifted power of 2. -/
theorem card_primeFactors_le {w : ℕ → ℕ} (h3 : w 3 = 1)
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x+w y)
    (step : ∀ p : ℕ, p.Prime → 3<p → w p=w (p+1))
    {D : ℕ} (hD : Odd D) (h3D : ¬3∣D) : D.primeFactors.card ≤ w (2^D+1) := by
  classical
  have hDmod := Nat.odd_iff.mp hD
  let S := D.primeFactors
  have pick : ∀ q : ℕ, ∃ r : ℕ, q∈S → r.Prime ∧ r≠3 ∧ r%8=3 ∧ r ∣ 2^q+1 := by
    intro q
    by_cases hq : q∈S
    · have qd := Nat.dvd_of_mem_primeFactors hq
      have q2 : q≠2 := by rintro rfl; omega
      have q3 : q≠3 := fun he => h3D (he ▸ qd)
      obtain ⟨r,h⟩ := prime_divisor_at (Nat.prime_of_mem_primeFactors hq) q2 q3
      exact ⟨r,fun _=>h⟩
    · exact ⟨0,fun h=>False.elim (hq h)⟩
  choose f hf using pick
  have inj : Set.InjOn f ↑S := by
    intro q hq s hs he
    by_contra hn
    have hqf := hf q hq
    have hsf := hf s hs
    have qr := lift_to_four hqf.2.2.2
    have sr := lift_to_four hsf.2.2.2
    rw [←he] at sr
    have hd := Nat.dvd_gcd qr sr
    have cop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
      (Nat.prime_of_mem_primeFactors hs)).2 hn
    rw [Nat.pow_sub_one_gcd_pow_sub_one, cop.gcd_eq_one] at hd
    exact hqf.2.1 ((Nat.prime_dvd_prime_iff_eq hqf.1 (by decide : Nat.Prime 3)).mp hd)
  let T := S.image f
  have pair (r) (hr : r∈T) : r.Prime ∧ r∣2^D+1 ∧ 1 ≤ w r := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨pr,_,hmod,hd⟩ := hf q hq
    obtain ⟨c,hc⟩ := Nat.dvd_of_mem_primeFactors hq
    have ho : Odd (q*c) := hc ▸ hD
    have hcodd := (Nat.odd_mul.mp ho).2
    refine ⟨pr,hd.trans ?_,three_mod_eight_weight h3 mul step pr hmod⟩
    simpa [hc,pow_mul] using hcodd.nat_add_dvd_pow_add_pow (2^q) 1
  have sub : T ⊆ (2^D+1).primeFactors := by
    intro r hr
    have h := pair r hr
    exact Nat.mem_primeFactors.mpr ⟨h.1,h.2.1,Nat.succ_ne_zero _⟩
  have dvd := (Finset.prod_dvd_prod_of_subset _ _ (id : ℕ → ℕ) sub).trans (Nat.prod_primeFactors_dvd _)
  have hp : 0 < ∏ r ∈ T, r := Finset.prod_pos (fun r hr => (pair r hr).1.pos)
  have hw := weight_product mul T (fun r hr => ⟨(pair r hr).1.pos,(pair r hr).2.2⟩)
  have hcard : T.card = S.card := Finset.card_image_of_injOn inj
  rw [hcard] at hw
  exact hw.trans (weight_le mul hp.ne' (Nat.succ_ne_zero _) dvd)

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
        letI : Fact p.Prime := ⟨hp⟩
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2_H1_R2.H2 := by
  intro p hp hnot
  have hp2 : p ≠ 2 := by rintro rfl; exact hnot (by decide)
  refine ⟨6, ?_⟩
  intro weight hw hbudget
  let D := 2^(p^6)-1
  have hoddExp : Odd (p^6) := (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)).pow
  have hD : Odd D := by
    have pos := Nat.two_pow_pos (p^6)
    have evenD := Nat.even_iff.mp (Nat.even_pow.mpr ⟨by decide, pow_ne_zero _ hp.ne_zero⟩ : Even (2^(p^6)))
    rw [Nat.odd_iff]
    dsimp [D]
    omega
  have h3D : ¬3∣D := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff D 3).mpr hd
    have he : (2:ZMod 3)^(p^6) = -1 := by
      rw [show (2:ZMod 3)=-1 by decide, hoddExp.neg_one_pow]
    rw [show (D : ZMod 3) = (2:ZMod 3)^(p^6)-1 by
      dsimp [D]
      rw [Nat.cast_sub (Nat.two_pow_pos _),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat],he] at hz
    exact (by decide : (-1:ZMod 3)-1≠0) hz
  obtain ⟨_,h3,mul,hs⟩ := hw 0 1 (fun _=>0)
  have hs' : ∀ q : ℕ, q.Prime → 3<q → weight 0 1 (fun _=>0) q=weight 0 1 (fun _=>0) (q+1) := by
    intro q hq hlarge
    simpa using hs q hq hlarge
  have low := Erdos1052.Ternary.card_primeFactors_le h3 mul hs' hD h3D
  have six : 6 ≤ D.primeFactors.card := mersenne_prime_power_support p 6 hp
  have cap := hbudget.2 D 1 (by simp [D])
  simp at cap
  omega
