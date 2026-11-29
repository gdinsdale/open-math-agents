import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Factorization.Basic

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R2.H1.R3
-- Credit: @gdinsdale

/-! Divisibility of indices transfers both local tests. The second hypothesis bounds the number
of prime factors of the original index with multiplicity, so a uniform prime bound yields a square bound. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2_H1_R3

private theorem weight_dvd {w : ℕ → ℕ}
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hdvd : a ∣ b) : w a ≤ w b := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : k ≠ 0 := fun h => by simp [h] at hb
  rw [mul a k ha hk]
  omega

private theorem factor_of_fermat_succ {t k d p : ℕ} (ht : 0 < t) (hk : k ∣ t)
    (hd : d ∣ 2^k - 1) (hp : p ∣ 2^d + 1) : p ∣ (2^2^t+1)+1 := by
  let e := 2^t - 1
  have he : e + 1 = 2^t := Nat.sub_add_cancel (Nat.two_pow_pos t)
  have heOdd : Odd e := by
    have heven := Nat.even_iff.mp (Nat.even_pow.mpr ⟨by decide, ht.ne'⟩ : Even (2^t))
    rw [Nat.odd_iff]
    omega
  obtain ⟨c,hc⟩ := hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hk)
  have hec : e = d*c := hc
  rw [hec] at heOdd
  have hcOdd := (Nat.odd_mul.mp heOdd).2
  have hdiv : p ∣ 2^e+1 := by
    apply hp.trans
    simpa [hec, pow_mul] using (hcOdd.nat_add_dvd_pow_add_pow (2^d) 1)
  have hfinal : (2^2^t+1)+1 = (2^e+1)*2 := by
    rw [←he, pow_succ]
    omega
  exact hfinal ▸ dvd_mul_of_dvd_left hdiv 2

private theorem fermat_large {t : ℕ} (ht : 33 ≤ t) : 3 < 2^2^t+1 := by
  have h2 : 1 < (2:ℕ)^t := Nat.one_lt_pow (by omega) (by decide)
  have h4 := Nat.pow_lt_pow_right (by decide : 1 < 2) h2
  omega

/-- Bound the large prime levels passing both local tests whose Mersenne number has at most two distinct prime factors. -/
def H1 : Prop := ∃ B : ℕ, ∀ (p : ℕ) (weight : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ), p.Prime → 158 < p →
    (2^p-1).primeFactors.card ≤ 2 →
    (∀ (a b : ℕ) (g : ℕ → ℕ), let w := weight a b g
      w 2=a ∧ w 3=b ∧ (∀ x y : ℕ, x≠0 → y≠0 → w (x*y)=w x+w y) ∧
      (∀ q : ℕ, q.Prime → 3<q → w q=w (q+1)+g q)) →
    ((∀ r : ℕ, weight 0 0 (fun q => if r=q then 1 else 0) (2^(2^p-1)+1) ≤
      if r ∈ ({23,137,547} : Finset ℕ) then 0 else 1) ∧
    (∀ d u : ℕ, 2^p-1 = d*u →
      weight 0 1 (fun _ => 0) (2^d+1) +
        (u.primeFactorsList.filter (fun r => r%3 ≠ 1)).length ≤ 5)) → p ≤ B

/-- The ternary cap forces at most two prime factors of the index, counted with
multiplicity, and at most two distinct prime factors of its Mersenne number. -/
def H2 : Prop := ∀ (t : ℕ) (w : ℕ → ℕ), 0<t → w 3=1 →
    (∀ x y : ℕ, x≠0 → y≠0 → w (x*y)=w x+w y) →
    (∀ r : ℕ, r.Prime → 3<r → w r=w (r+1)) →
    w (2^(2^t-1)+1)≤5 →
    t.primeFactorsList.length≤2 ∧ (2^t-1).primeFactors.card≤2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2.H1 := by
  classical
  intro ⟨B,prime_bound⟩ support
  refine ⟨(max 158 B)^2,?_⟩
  intro t weight ht hw
  dsimp only
  intro _binary _ternary visits prime _prior budget
  have inherited (k : ℕ) (hk : k ∣ t) : (∀ r : ℕ, weight 0 0 (fun q => if r=q then 1 else 0) (2^(2^k-1)+1) ≤
      if r ∈ ({23,137,547} : Finset ℕ) then 0 else 1) ∧
    (∀ d u : ℕ, 2^k-1 = d*u →
      weight 0 1 (fun _ => 0) (2^d+1) +
        (u.primeFactorsList.filter (fun r => r%3 ≠ 1)).length ≤ 5) := by
    constructor
    · intro r
      let g := fun q : ℕ => if r=q then 1 else 0
      obtain ⟨_,_,mul,step⟩ := hw 0 0 g
      have hd := factor_of_fermat_succ (t:=t) (k:=k) (d:=2^k-1) (p:=2^(2^k-1)+1)
        (by omega) hk dvd_rfl dvd_rfl
      have hle := weight_dvd mul (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hd
      have hs := step _ prime (fermat_large ht)
      exact hle.trans ((show weight 0 0 g ((2^2^t+1)+1) ≤ weight 0 0 g (2^2^t+1) by omega).trans (visits r))
    · intro d u hdu
      obtain ⟨c,hc⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 hk
      have heq : 2^t-1 = d*(u*c) := by rw [hc,hdu,Nat.mul_assoc]
      have hp : 1 < (2:ℕ)^t := Nat.one_lt_pow (by omega) (by decide)
      have hn : u*c ≠ 0 := by intro h; rw [h,Nat.mul_zero] at heq; omega
      have hsub := Nat.primeFactorsList_sublist_of_dvd (dvd_mul_right u c) hn
      have hlen := (hsub.filter (fun r => decide (r%3 ≠ 1))).length_le
      have hb := budget d (u*c) heq
      omega
  have counts (k : ℕ) (hpos : 0<k) (hd : k∣t) :
      k.primeFactorsList.length≤2 ∧ (2^k-1).primeFactors.card≤2 := by
    have cap := (inherited k hd).2 (2^k-1) 1 (by simp)
    simp at cap
    obtain ⟨_,h3,mul,step⟩ := hw 0 1 (fun _=>0)
    exact support k _ hpos h3 mul (by simpa using step) cap
  have plen := (counts t (by omega) dvd_rfl).1
  have small (p : ℕ) (hp : p∈t.primeFactorsList) : p ≤ max 158 B := by
    have pr := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    by_cases h : 158<p
    · exact (prime_bound p weight pr h (counts p pr.pos hd).2 hw (inherited p hd)).trans (le_max_right _ _)
    · exact (by omega : p≤158).trans (le_max_left _ _)
  calc
    t = t.primeFactorsList.prod := (Nat.prod_primeFactorsList (by omega)).symm
    _ ≤ (max 158 B)^t.primeFactorsList.length := List.prod_le_pow_card _ _ small
    _ ≤ _ := Nat.pow_le_pow_right (by omega) plen

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2_H1_R3
