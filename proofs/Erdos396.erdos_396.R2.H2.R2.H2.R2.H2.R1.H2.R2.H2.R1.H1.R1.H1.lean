import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1
import Mathlib

-- Credit: @gdinsdale

/-! Positive density for the exterior prime ranges in the cofactor carry sieve.
The CRT upper-range construction follows note #366061 by @PianothShaveck.
Low-digit recursion and reciprocal upper bounds are attributed in their source sections. -/

/-!
Finite translated block counts. The low digit recursion is @RGerhardt-Pressmind's
PR #91016. The congruence and sieve lemmas adapt @drdedge's PR #91725 to an
arbitrary starting index. The last lemma includes primes dividing the stride.
-/
namespace TranslatedBlock
open Finset
open scoped Classical

def low (p ℓ q : ℕ) : Prop := ∀ j < ℓ, 2 * ((q / p ^ j) % p) < p

/-- All low digits of a complete block have at most ceil(p/2) choices apiece. -/
theorem low_count (p ℓ M : ℕ) (_hp : 0 < p) :
    ((range (p^ℓ * M)).filter (low p ℓ)).card ≤ ((p+1)/2)^ℓ*M := by
  classical
  induction ℓ with
  | zero => simpa using card_filter_le (range M) (low p 0)
  | succ ℓ ih =>
    let short := (range (p^ℓ*M)).filter (low p ℓ)
    have sub : ((range (p^(ℓ+1)*M)).filter (low p (ℓ+1))).card ≤
        (short ×ˢ range ((p+1)/2)).card := by
      apply card_le_card_of_injOn (fun q => (q/p,q%p))
      · intro q hq
        obtain ⟨hb,hl⟩ := mem_filter.mp hq
        have hr := mem_range.mp hb
        apply mem_product.mpr
        constructor
        · refine mem_filter.mpr ⟨mem_range.mpr (Nat.div_lt_of_lt_mul ?_), ?_⟩
          · simpa only [pow_succ', Nat.mul_assoc] using hr
          · intro j hj
            have hd := hl (j+1) (by omega)
            simpa only [Nat.div_div_eq_div_mul, pow_succ'] using hd
        · apply mem_range.mpr
          change q % p < (p + 1) / 2
          have hh := hl 0 (by omega)
          simp only [pow_zero, Nat.div_one] at hh
          omega
      · intro a _ b _ equ
        have hh : a/p = b/p := congrArg Prod.fst equ
        have hr : a%p = b%p := congrArg Prod.snd equ
        rw [← Nat.div_add_mod a p, hh, hr, Nat.div_add_mod]
    rw [card_product, card_range] at sub
    exact sub.trans (calc
      short.card * ((p+1)/2) ≤ (((p+1)/2)^ℓ*M) * ((p+1)/2) := Nat.mul_le_mul_right _ ih
      _ = ((p+1)/2)^(ℓ+1)*M := by rw [pow_succ]; ac_rfl)


lemma congruence_count (M T z q a : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M * (t + (z + 1)) ≡ a [MOD q])).card ≤ T / q + 1 := by
  rw [← card_range (T / q + 1)]
  apply card_le_card_of_injOn (fun t => t / q)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' (z + 1) he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t / q = u / q at heq
    rw [heq, hmod] at ht'
    omega

lemma digit_mod (p q d r : ℕ) (hr : r < d) :
    ((q % p ^ d) / p ^ r) % p = (q / p ^ r) % p := by
  have hsplit : p ^ d = p ^ r * p ^ (d - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

lemma carry_of_digit_exists {q p r : ℕ} (hd : p ≤ 2 * ((q / p ^ r) % p)) :
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j) := by
  have hquot := Nat.div_mul_le_self (q % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  refine ⟨r + 1, by omega, ?_⟩
  rw [pow_succ]
  calc
    p ^ r * p ≤ p ^ r * (2 * ((q / p ^ r) % p)) := Nat.mul_le_mul_left _ hd
    _ = 2 * (((q / p ^ r) % p) * p ^ r) := by ring
    _ ≤ 2 * (q % (p ^ r * p)) := Nat.mul_le_mul_left _ hquot

lemma sieve_prime_offset {M T z p d i : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) (hiM : i < M)
    (hlow : ((range (p ^ d)).filter (fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p)).card ≤
      ((p + 1) / 2) ^ d) :
    ((range T).filter (fun t =>
      p ∣ M * (t + (z + 1)) - 1 - i ∧
      ∀ r ∈ range d, 2 * ((((M * (t + (z + 1)) - 1 - i) / p) / p ^ r) % p) < p)).card ≤
      (T / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d := by
  have hcop : (p ^ (d + 1)).Coprime M :=
    Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr hpM)
  let low := (range (p ^ d)).filter (fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p)
  have hsub : ((range T).filter (fun t =>
      p ∣ M * (t + (z + 1)) - 1 - i ∧
      ∀ r ∈ range d, 2 * ((((M * (t + (z + 1)) - 1 - i) / p) / p ^ r) % p) < p)) ⊆
      low.biUnion (fun c => (range T).filter (fun t => M * (t + (z + 1)) ≡ p * c + i + 1 [MOD p ^ (d + 1)])) := by
    intro t ht
    obtain ⟨htT, hdvd, hdigits⟩ := mem_filter.mp ht
    let q := (M * (t + (z + 1)) - 1 - i) / p
    let c := q % p ^ d
    have hMle : M ≤ M * (t + (z + 1)) := Nat.le_mul_of_pos_right M (by omega)
    have hpq : p * q = M * (t + (z + 1)) - 1 - i := Nat.mul_div_cancel' hdvd
    have hq_decomp : q = c + p ^ d * (q / p ^ d) := (Nat.mod_add_div q (p ^ d)).symm
    have hMt_eq : M * (t + (z + 1)) = (p * c + i + 1) + p ^ (d + 1) * (q / p ^ d) := by
      have hmul : p * q = p * c + p ^ (d + 1) * (q / p ^ d) := by
        conv_lhs => rw [hq_decomp]
        rw [Nat.mul_add, ← Nat.mul_assoc, ← pow_succ']
      omega
    refine mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos d)), ?_⟩,
      mem_filter.mpr ⟨htT, ?_⟩⟩
    · intro r hr
      rw [digit_mod p q d r (mem_range.mp hr)]
      exact hdigits r hr
    · change M * (t + (z + 1)) % p ^ (d + 1) = (p * c + i + 1) % p ^ (d + 1)
      rw [hMt_eq, Nat.add_mul_mod_self_left]
  calc
    ((range T).filter (fun t =>
        p ∣ M * (t + (z + 1)) - 1 - i ∧
        ∀ r ∈ range d, 2 * ((((M * (t + (z + 1)) - 1 - i) / p) / p ^ r) % p) < p)).card
      ≤ (low.biUnion (fun c =>
          (range T).filter (fun t => M * (t + (z + 1)) ≡ p * c + i + 1 [MOD p ^ (d + 1)]))).card :=
        card_le_card hsub
    _ ≤ ∑ c ∈ low, ((range T).filter (fun t => M * (t + (z + 1)) ≡ p * c + i + 1 [MOD p ^ (d + 1)])).card :=
        card_biUnion_le
    _ ≤ ∑ _c ∈ low, (T / p ^ (d + 1) + 1) :=
        sum_le_sum fun c _ => congruence_count M T z _ (p * c + i + 1) hcop
    _ = low.card * (T / p ^ (d + 1) + 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ ((p + 1) / 2) ^ d * (T / p ^ (d + 1) + 1) := Nat.mul_le_mul_right _ hlow
    _ = (T / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d := Nat.mul_comm _ _


def failure (M z p i t : ℕ) : Prop :=
  let n := M * (t + (z + 1)) - 1
  n % p = i ∧ ¬ ∃ j ≥ 1, p ^ j ≤ 2 * (((n - i) / p) % p ^ j)

theorem failure_count {M T z p d i : ℕ} (hp : p.Prime) (hiM : i < M)
    (hip : i + 1 < p) :
    letI := Classical.propDecidable
    ((range T).filter (failure M z p i)).card ≤
      (T / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d := by
  classical
  by_cases hpM : p ∣ M
  · have he : (range T).filter (failure M z p i) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro t _ h
      obtain ⟨hmod, _⟩ := h
      let n := M * (t + (z + 1)) - 1
      have hMt : M ≤ M * (t + (z + 1)) := Nat.le_mul_of_pos_right _ (by omega)
      have hn : n + 1 = M * (t + (z + 1)) := by dsimp [n]; omega
      have heq := Nat.mod_add_div n p
      change n % p = i at hmod
      rw [hmod] at heq
      have hd : p ∣ i + 1 := by
        have hd₁ : p ∣ n + 1 := hn ▸ dvd_mul_of_dvd_left hpM _
        have hd₂ : p ∣ p * (n / p) := dvd_mul_right _ _
        exact (Nat.dvd_add_iff_right hd₂).mpr
          (show p ∣ p * (n / p) + (i + 1) by simpa only [show p * (n / p) + (i + 1) = n + 1 by omega] using hd₁)
      have := Nat.le_of_dvd (Nat.succ_pos i) hd
      omega
    rw [he, card_empty]
    exact Nat.zero_le _
  · have hlow : ((range (p ^ d)).filter
        (fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p)).card ≤ ((p+1)/2)^d := by
      have he : ((range (p ^ d)).filter
          (fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p)) =
          (range (p ^ d)).filter (low p d) := by
        ext c
        simp [low]
      rw [he]
      simpa only [Nat.mul_one] using low_count p d 1 hp.pos
    apply (card_le_card ?_).trans (sieve_prime_offset (T := T) (z := z) hp hpM hiM hlow)
    intro t ht
    obtain ⟨hrt, hm, hnc⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨hrt, ?_, ?_⟩
    · let n := M * (t + (z + 1)) - 1
      have h := Nat.mod_add_div n p
      change n % p = i at hm
      rw [hm] at h
      exact ⟨n / p, show n - i = p * (n / p) by omega⟩
    · intro r _
      exact Nat.lt_of_not_ge fun h => hnc (carry_of_digit_exists h)

end TranslatedBlock

/-!
The term bound is @Carson1903's PR #70274. The reciprocal-prime estimate is
@Cameron-Lyons's PR #84081; its explicit geometric constant is exposed here.
-/
namespace TranslatedBlock.Band
open Finset

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u : ℕ, 2 ≤ u ∧ ∀ B T Y : ℕ, 3 ≤ B → 1 ≤ T → Y ^ (u + 2) ≤ T →
    (∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
      (2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) ≤ ε


theorem digit_term_le {T p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hT : 1 ≤ T)
    (hlog2 : 2 ≤ Nat.log p T) :
    (((T / p ^ ((Nat.log p T - 2) + 1) + 1) * ((p + 1) / 2) ^ (Nat.log p T - 2) : ℕ) : ℝ) ≤
      2 * (T : ℝ) * ((2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) := by
  set r := Nat.log p T - 2 with hr_def
  have hr2 : r + 2 = Nat.log p T := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hhalf_nat : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
  have hhalf : (((p + 1) / 2 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (p : ℝ) := by
    have hR : (3 : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hhalf_nat
    linarith
  have hpow_half : ((((p + 1) / 2) ^ r : ℕ) : ℝ) ≤ (2 / 3 : ℝ) ^ r * (p : ℝ) ^ r := by
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hhalf r
  have hpow_le_T : p ^ (r + 2) ≤ T := by
    rw [hr2]
    exact Nat.pow_log_le_self p (by omega)
  have hpow_le_TR : (p : ℝ) ^ r * (p : ℝ) ≤ (T : ℝ) := by
    have h1 : p ^ r * p ≤ p ^ (r + 2) := by
      rw [show r + 2 = r + 1 + 1 by omega, pow_succ, pow_succ]
      exact Nat.le_mul_of_pos_right (p ^ r * p) (by omega : 0 < p)
    have h2 : p ^ r * p ≤ T := h1.trans hpow_le_T
    exact_mod_cast h2
  have hdiv_le : ((T / p ^ (r + 1) : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ (r + 1) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self T (p ^ (r + 1))
  have hterm1 : ((T / p ^ (r + 1) : ℕ) : ℝ) * ((((p + 1) / 2) ^ r : ℕ) : ℝ) ≤
      (T : ℝ) * ((2 / 3 : ℝ) ^ r / (p : ℝ)) := by
    calc ((T / p ^ (r + 1) : ℕ) : ℝ) * ((((p + 1) / 2) ^ r : ℕ) : ℝ)
        ≤ ((T : ℝ) / (p : ℝ) ^ (r + 1)) * ((2 / 3 : ℝ) ^ r * (p : ℝ) ^ r) :=
          mul_le_mul hdiv_le hpow_half (by positivity) (by positivity)
      _ = (T : ℝ) * ((2 / 3 : ℝ) ^ r / (p : ℝ)) := by
          rw [pow_succ]
          field_simp [ne_of_gt hp_pos]
  have hterm2 : ((((p + 1) / 2) ^ r : ℕ) : ℝ) ≤ (T : ℝ) * ((2 / 3 : ℝ) ^ r / (p : ℝ)) := by
    have hpr : (p : ℝ) ^ r ≤ (T : ℝ) / (p : ℝ) := (le_div_iff₀ hp_pos).mpr hpow_le_TR
    calc ((((p + 1) / 2) ^ r : ℕ) : ℝ)
        ≤ (2 / 3 : ℝ) ^ r * (p : ℝ) ^ r := hpow_half
      _ ≤ (2 / 3 : ℝ) ^ r * ((T : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hpr (by positivity)
      _ = (T : ℝ) * ((2 / 3 : ℝ) ^ r / (p : ℝ)) := by ring
  have hcast :
      (((T / p ^ (r + 1) + 1) * ((p + 1) / 2) ^ r : ℕ) : ℝ) =
      ((T / p ^ (r + 1) : ℕ) : ℝ) * ((((p + 1) / 2) ^ r : ℕ) : ℝ) +
        ((((p + 1) / 2) ^ r : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast]
  linarith


private lemma prime_dvd_centralBinom {n p : ℕ} (hp : p.Prime) (hgt : n < p) (hle : p ≤ 2 * n) :
    p ∣ n.centralBinom := by
  have h1 : p ∣ (2 * n).factorial := hp.dvd_factorial.mpr hle
  have h2 : ¬ p ∣ n.factorial := fun h => by
    have := hp.dvd_factorial.mp h
    omega
  have hmul : (2 * n).choose n * (n.factorial * n.factorial) = (2 * n).factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hc
    simpa [mul_assoc] using hc
  have hdvd : p ∣ (2 * n).choose n * (n.factorial * n.factorial) := by
    rw [hmul]; exact h1
  rcases hp.dvd_mul.mp hdvd with h | h
  · simpa [Nat.centralBinom] using h
  · rcases hp.dvd_mul.mp h with h' | h' <;> exact absurd h' h2

private lemma dyadic_prime_recip_le (j : ℕ) (hj : 1 ≤ j) :
    (∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      (2 : ℝ) / (j : ℝ) := by
  set Q := (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  set n := 2 ^ j
  have h2n : 2 ^ (j + 1) = 2 * n := by ring
  have hprod_dvd : (∏ p ∈ Q, p) ∣ n.centralBinom := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.prime
    · intro p hp
      have hmem := Finset.mem_filter.mp hp
      have hIoc := Finset.mem_Ioc.mp hmem.1
      rw [h2n] at hIoc
      exact prime_dvd_centralBinom hmem.2 hIoc.1 hIoc.2
  have hcb_pos : 0 < n.centralBinom := Nat.centralBinom_pos n
  have hprod_le : (∏ p ∈ Q, p) ≤ 2 ^ (2 * n) := by
    calc ∏ p ∈ Q, p ≤ n.centralBinom := Nat.le_of_dvd hcb_pos hprod_dvd
      _ ≤ 4 ^ n := Nat.centralBinom_le_four_pow n
      _ = 2 ^ (2 * n) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hpow_le : (2 ^ j) ^ Q.card ≤ ∏ p ∈ Q, p := by
    calc (2 ^ j) ^ Q.card = ∏ _p ∈ Q, (2 ^ j) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ Q, p := by
        apply Finset.prod_le_prod'
        intro p hp
        have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        omega
  have hcard_mul : j * Q.card ≤ 2 * n := by
    have hpow : 2 ^ (j * Q.card) ≤ 2 ^ (2 * n) := by
      rw [pow_mul]
      exact hpow_le.trans hprod_le
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ Q, (1 : ℝ) / (n : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        have hp_gt : (n : ℝ) < (p : ℝ) := by exact_mod_cast hIoc.1
        exact one_div_le_one_div_of_le hn_pos (le_of_lt hp_gt)
    _ = (Q.card : ℝ) / (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 : ℝ) / (j : ℝ) := by
        rw [div_le_div_iff₀ hn_pos hj_pos]
        have hR : (j : ℝ) * (Q.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hcard_mul
        linarith

private lemma band_sum_le_three (L m : ℕ) (hm : 2 ≤ m) :
    (∑ j ∈ (Finset.range (L + 1)).filter (fun j => 2 ≤ j ∧ j * m ≤ L ∧ L < (j + 1) * (m + 1)),
      (2 : ℝ) / (j : ℝ)) ≤ 3 := by
  set S := (Finset.range (L + 1)).filter (fun j => 2 ≤ j ∧ j * m ≤ L ∧ L < (j + 1) * (m + 1))
  by_cases hne : S.Nonempty
  · set a := S.min' hne
    set b := S.max' hne
    have ha_mem : a ∈ S := Finset.min'_mem S hne
    have hb_mem : b ∈ S := Finset.max'_mem S hne
    have ha_prop := (Finset.mem_filter.mp ha_mem).2
    have hb_prop := (Finset.mem_filter.mp hb_mem).2
    set S1 := S.filter (fun j => j ≤ a + 1)
    set S2 := S.filter (fun j => a + 2 ≤ j)
    have hS_split : (∑ j ∈ S, (2 : ℝ) / (j : ℝ)) =
        (∑ j ∈ S1, (2 : ℝ) / (j : ℝ)) + (∑ j ∈ S2, (2 : ℝ) / (j : ℝ)) := by
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2; omega
      have hunion : S1 ∪ S2 = S := by
        ext j
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hle : j ≤ a + 1 <;> [left; right] <;> exact ⟨h, by omega⟩
      rw [← Finset.sum_union hdisj, hunion]
    have hS1_sub : S1 ⊆ {a, a + 1} := by
      intro j hj
      have hjS := (Finset.mem_filter.mp hj).1
      have hjle := (Finset.mem_filter.mp hj).2
      have hja : a ≤ j := Finset.min'_le S j hjS
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hS1_card : S1.card ≤ 2 := (Finset.card_le_card hS1_sub).trans Finset.card_le_two
    have hS1_le : (∑ j ∈ S1, (2 : ℝ) / (j : ℝ)) ≤ 2 := by
      calc ∑ j ∈ S1, (2 : ℝ) / (j : ℝ)
          ≤ ∑ _j ∈ S1, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro j hj
            have hj2 : 2 ≤ j := ((Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2).1
            have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
            rw [div_le_one (by linarith)]
            exact hjR
        _ = (S1.card : ℝ) := by simp
        _ ≤ 2 := by exact_mod_cast hS1_card
    have hS2_le : (∑ j ∈ S2, (2 : ℝ) / (j : ℝ)) ≤ 1 := by
      by_cases hS2ne : S2.Nonempty
      · have hab : a + 2 ≤ b := by
          obtain ⟨j, hj⟩ := hS2ne
          have hjS := (Finset.mem_filter.mp hj).1
          have hj2 := (Finset.mem_filter.mp hj).2
          have hjb : j ≤ b := Finset.le_max' S j hjS
          omega
        have hS2_sub : S2 ⊆ Finset.Icc (a + 2) b := by
          intro j hj
          have hjS := (Finset.mem_filter.mp hj).1
          have hj2 := (Finset.mem_filter.mp hj).2
          exact Finset.mem_Icc.mpr ⟨hj2, Finset.le_max' S j hjS⟩
        have hS2_card : S2.card ≤ b - (a + 1) := by
          have hc := Finset.card_le_card hS2_sub
          rw [Nat.card_Icc] at hc
          omega
        have hL_pos : 0 < L := by
          have := hb_prop.2.1
          have := ha_prop.1
          nlinarith
        have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
        have hdiff_mul : (b - (a + 1)) * (m * (m + 1)) ≤ L := by
          have h1 : (a + 1) * (m + 1) ≥ L + 1 := ha_prop.2.2
          have h2 : b * m ≤ L := hb_prop.2.1
          have h3 : (b - (a + 1)) * (m * (m + 1)) + (a + 1) * (m + 1) * m = b * m * (m + 1) := by
            zify [show a + 1 ≤ b by omega]
            ring
          nlinarith
        have hterm : ∀ j ∈ S2, (2 : ℝ) / (j : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) / (L : ℝ) := by
          intro j hj
          have hj_ge : a + 2 ≤ j := (Finset.mem_filter.mp hj).2
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
          rw [div_le_div_iff₀ hj_pos hL_posR]
          have hnat : L ≤ j * (m + 1) := by
            have := ha_prop.2.2
            nlinarith
          have hR : (L : ℝ) ≤ (j : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        calc ∑ j ∈ S2, (2 : ℝ) / (j : ℝ)
            ≤ ∑ _j ∈ S2, 2 * ((m + 1 : ℕ) : ℝ) / (L : ℝ) := Finset.sum_le_sum hterm
          _ = (S2.card : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) / (L : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((b - (a + 1) : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) / (L : ℝ)) := by
              apply mul_le_mul_of_nonneg_right
              · exact_mod_cast hS2_card
              · positivity
          _ ≤ 1 := by
              rw [mul_div_assoc', div_le_one hL_posR]
              have hR : ((b - (a + 1) : ℕ) : ℝ) * ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤ (L : ℝ) := by
                have := (Nat.cast_le (α := ℝ)).mpr hdiff_mul
                push_cast at this ⊢
                linarith
              have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              have hnonneg : 0 ≤ ((b - (a + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
              nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS2ne, Finset.sum_empty]
        norm_num
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    norm_num

theorem reciprocal_geometric (u : ℕ) (hu : 2 ≤ u) :
    ∀ B T Y : ℕ, 3 ≤ B → 1 ≤ T → Y ^ (u + 2) ≤ T →
      (∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
        (2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) ≤ 9 * (2 / 3 : ℝ) ^ u := by
  intro B T Y hB hT hYT
  set P := (Finset.Ioc B Y).filter Nat.Prime
  set L := Nat.log 2 T
  have h2L_le : 2 ^ L ≤ T := Nat.pow_log_le_self 2 (by omega)
  have hT_lt : T < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) T
  let S : ℕ → Finset ℕ := fun m =>
    (Finset.range (L + 1)).filter (fun j => 2 ≤ j ∧ j * m ≤ L ∧ L < (j + 1) * (m + 1))
  let Q : ℕ → Finset ℕ := fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  have hmaps : ∀ p ∈ P,
      Nat.log p T ∈ Finset.Icc (u + 2) L ∧
      Nat.log 2 (p - 1) ∈ S (Nat.log p T) ∧
      p ∈ Q (Nat.log 2 (p - 1)) := by
    intro p hp
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2
    have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hp5 : 5 ≤ p := by
      have hp4 : 4 ≤ p := by omega
      have hne4 : p ≠ 4 := fun h => by rw [h] at hpP; norm_num at hpP
      omega
    set m := Nat.log p T
    set j := Nat.log 2 (p - 1)
    have hm_ge : u + 2 ≤ m := by
      have hpow : p ^ (u + 2) ≤ T := (Nat.pow_le_pow_left hIoc.2 (u + 2)).trans hYT
      exact Nat.le_log_of_pow_le hpP.one_lt hpow
    have hm_le : m ≤ L := by
      have h2m : 2 ^ m < 2 ^ (L + 1) := by
        calc 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hpP.two_le m
          _ ≤ T := Nat.pow_log_le_self p (by omega)
          _ < 2 ^ (L + 1) := hT_lt
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2m
      omega
    have hj_ge : 2 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 2 ≤ p - 1)
    have h2j_lt : 2 ^ j < p := by
      have h1 : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 (by omega : p - 1 ≠ 0)
      omega
    have hp_le_2j1 : p ≤ 2 ^ (j + 1) := by
      have h1 : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
      omega
    have hjm_le : j * m ≤ L := by
      have hpow : 2 ^ (j * m) < 2 ^ (L + 1) := by
        calc 2 ^ (j * m) = (2 ^ j) ^ m := pow_mul 2 j m
          _ ≤ p ^ m := Nat.pow_le_pow_left (le_of_lt h2j_lt) m
          _ ≤ T := Nat.pow_log_le_self p (by omega)
          _ < 2 ^ (L + 1) := hT_lt
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
      omega
    have hj_le_L : j < L + 1 := by
      have : 2 ≤ m := by omega
      nlinarith
    have hL_lt : L < (j + 1) * (m + 1) := by
      have hpow : 2 ^ L < 2 ^ ((j + 1) * (m + 1)) := by
        calc 2 ^ L ≤ T := h2L_le
          _ < p ^ (m + 1) := Nat.lt_pow_succ_log_self hpP.one_lt T
          _ ≤ (2 ^ (j + 1)) ^ (m + 1) := Nat.pow_le_pow_left hp_le_2j1 (m + 1)
          _ = 2 ^ ((j + 1) * (m + 1)) := (pow_mul 2 (j + 1) (m + 1)).symm
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
    refine ⟨Finset.mem_Icc.mpr ⟨hm_ge, hm_le⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_le_L, hj_ge, hjm_le, hL_lt⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h2j_lt, hp_le_2j1⟩, hpP⟩
  -- Group P by m = Nat.log p T, then by j = Nat.log 2 (p - 1)
  have hstep1 :
      (∑ p ∈ P, (2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) ≤
      ∑ m ∈ Finset.Icc (u + 2) L, (2 / 3 : ℝ) ^ (m - 2) *
        ∑ j ∈ S m, ∑ p ∈ Q j, (1 : ℝ) / (p : ℝ) := by
    have hfiber :
        (∑ p ∈ P, (2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) =
        ∑ m ∈ Finset.Icc (u + 2) L,
          ∑ p ∈ P.filter (fun p => Nat.log p T = m), (2 / 3 : ℝ) ^ (m - 2) / (p : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => Nat.log p T)
        (fun p hp => (hmaps p hp).1)]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [hfiber]
    apply Finset.sum_le_sum
    intro m _
    set Pm := P.filter (fun p => Nat.log p T = m)
    have hfactor :
        (∑ p ∈ Pm, (2 / 3 : ℝ) ^ (m - 2) / (p : ℝ)) =
        (2 / 3 : ℝ) ^ (m - 2) * ∑ p ∈ Pm, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _; ring
    rw [hfactor]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hfiber2 :
        (∑ p ∈ Pm, (1 : ℝ) / (p : ℝ)) =
        ∑ j ∈ S m, ∑ p ∈ Pm.filter (fun p => Nat.log 2 (p - 1) = j), (1 : ℝ) / (p : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => Nat.log 2 (p - 1))]
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hlog := (Finset.mem_filter.mp hp).2
      rw [← hlog]
      exact (hmaps p hpP).2.1
    rw [hfiber2]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have hpPm := (Finset.mem_filter.mp hp).1
      have hj := (Finset.mem_filter.mp hp).2
      have hpP := (Finset.mem_filter.mp hpPm).1
      rw [← hj]
      exact (hmaps p hpP).2.2
    · intro p _ _; positivity
  have hstep2 :
      (∑ m ∈ Finset.Icc (u + 2) L, (2 / 3 : ℝ) ^ (m - 2) *
        ∑ j ∈ S m, ∑ p ∈ Q j, (1 : ℝ) / (p : ℝ)) ≤
      ∑ m ∈ Finset.Icc (u + 2) L, (2 / 3 : ℝ) ^ (m - 2) * 3 := by
    apply Finset.sum_le_sum
    intro m hm
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hm2 : 2 ≤ m := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    calc ∑ j ∈ S m, ∑ p ∈ Q j, (1 : ℝ) / (p : ℝ)
        ≤ ∑ j ∈ S m, (2 : ℝ) / (j : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj1 : 1 ≤ j := by
            have := ((Finset.mem_filter.mp hj).2).1
            omega
          exact dyadic_prime_recip_le j hj1
      _ ≤ 3 := band_sum_le_three L m hm2
  have hstep3 :
      (∑ m ∈ Finset.Icc (u + 2) L, (2 / 3 : ℝ) ^ (m - 2) * 3) ≤ (9 : ℝ) * (2 / 3 : ℝ) ^ u := by
    by_cases hLu : u + 2 ≤ L
    · set K := L - (u + 2) + 1
      have hreindex :
          (∑ m ∈ Finset.Icc (u + 2) L, (2 / 3 : ℝ) ^ (m - 2) * 3) =
          3 * (2 / 3 : ℝ) ^ u * ∑ r ∈ Finset.range K, (2 / 3 : ℝ) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ => m - (u + 2)) ?_ ?_ ?_ ?_
        · intro m hm
          have := Finset.mem_Icc.mp hm
          exact Finset.mem_range.mpr (by omega)
        · intro m1 hm1 m2 hm2 h
          have := Finset.mem_Icc.mp hm1
          have := Finset.mem_Icc.mp hm2
          omega
        · intro r hr
          refine ⟨u + 2 + r, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by omega⟩
          have := Finset.mem_range.mp hr
          omega
        · intro m hm
          have := Finset.mem_Icc.mp hm
          rw [show m - 2 = u + (m - (u + 2)) by omega, pow_add]
          ring
      rw [hreindex]
      have hgeom : (∑ r ∈ Finset.range K, (2 / 3 : ℝ) ^ r) ≤ 3 := by
        rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
        have heq : ((2 / 3 : ℝ) ^ K - 1) / (2 / 3 - 1) = 3 * (1 - (2 / 3 : ℝ) ^ K) := by ring
        rw [heq]
        have hnn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ K := by positivity
        linarith
      nlinarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) ^ u by positivity]
    · have hempty : Finset.Icc (u + 2) L = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      positivity
  linarith



theorem reciprocal_bound : H1 := by
  intro ε hε
  have htend : Filter.Tendsto (fun u : ℕ => (9 : ℝ) * (2 / 3 : ℝ) ^ u) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun u : ℕ => (2 / 3 : ℝ) ^ u) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h0.const_mul 9
  obtain ⟨u0, hu0⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε))
  refine ⟨max u0 2, le_max_right _ _, ?_⟩
  set u := max u0 2
  have h9le : (9 : ℝ) * (2 / 3 : ℝ) ^ u ≤ ε := le_of_lt (hu0 u (le_max_left _ _))
  intro B T Y hB hT hYT
  exact (reciprocal_geometric u (le_max_right _ _) B T Y hB hT hYT).trans h9le

end TranslatedBlock.Band

/-!
# Uniform cofactor carries on translated progression blocks

The threshold for the primes depends only on the length of the block. The
starting index and stride may vary freely, even after the desired error is
specified. This permits removal of small-prime exceptions inside a block whose
position is unknown in advance. The middle and large primes remain uncontrolled.
-/

namespace TranslatedBlock
open Finset

theorem geometric_block_carries (k u B M z T Y : ℕ) (hu : 2 ≤ u)
    (hB : 3 ≤ B) (hkB : k + 1 ≤ B) (hM : k + 1 < M)
    (hT : 1 ≤ T) (hYT : Y ^ (u + 2) ≤ T) :
      ∃ E : Finset ℕ, E ⊆ range T ∧ (E.card : ℝ) ≤ 18 * (k + 1 : ℝ) * (2 / 3 : ℝ) ^ u * T ∧
        ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → p ≤ Y →
          ∀ i ≤ k, (M * (t + (z + 1)) - 1) % p = i →
            ∃ j ≥ 1, p ^ j ≤ 2 * (((M * (t + (z + 1)) - 1 - i) / p) % p ^ j) := by
  classical
  let P := (Ioc B Y).filter Nat.Prime
  let F (p i : ℕ) := (range T).filter (failure M z p i)
  let W (p : ℕ) : ℝ := (2 / 3 : ℝ) ^ (Nat.log p T - 2) / p
  let E := P.biUnion fun p => (range (k + 1)).biUnion (F p)
  have hF (p : ℕ) (hpP : p ∈ P) (i : ℕ) (hi : i ∈ range (k + 1)) :
      ((F p i).card : ℝ) ≤ 2 * (T : ℝ) * W p := by
    obtain ⟨hI, hp⟩ := mem_filter.mp hpP
    obtain ⟨hBp, hpY⟩ := mem_Ioc.mp hI
    have hi' : i < k + 1 := mem_range.mp hi
    have hh := failure_count (M := M) (z := z) (T := T)
      (d := Nat.log p T - 2) hp (show i < M by omega) (show i + 1 < p by omega)
    have hpow : p ^ (u + 2) ≤ T := (Nat.pow_le_pow_left hpY _).trans hYT
    have hu' := Nat.le_log_of_pow_le hp.one_lt hpow
    exact (Nat.cast_le.mpr hh).trans (Band.digit_term_le hp (by omega) hT (by omega))
  refine ⟨E, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp ht
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hi).1
  · have hcount : E.card ≤ ∑ p ∈ P, ∑ i ∈ range (k + 1), (F p i).card :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
    calc
      (E.card : ℝ) ≤ ∑ p ∈ P, ∑ i ∈ range (k + 1), ((F p i).card : ℝ) := by
        exact_mod_cast hcount
      _ ≤ ∑ p ∈ P, ∑ _i ∈ range (k + 1), 2 * (T : ℝ) * W p :=
        sum_le_sum fun p hp => sum_le_sum fun i hi => hF p hp i hi
      _ = (((k : ℝ) + 1) * (2 * T)) * (∑ p ∈ P, W p) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro p _
        simp [mul_assoc]
      _ ≤ (((k : ℝ) + 1) * (2 * T)) * (9 * (2 / 3 : ℝ) ^ u) :=
        mul_le_mul_of_nonneg_left (Band.reciprocal_geometric u hu B T Y hB hT hYT) (by positivity)
      _ = 18 * (k + 1 : ℝ) * (2 / 3 : ℝ) ^ u * T := by ring
  · intro t ht hEt p hp hBp hpY i hi hmod
    by_contra hnc
    apply hEt
    apply mem_biUnion.mpr
    refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hBp,hpY⟩, hp⟩, ?_⟩
    apply mem_biUnion.mpr
    exact ⟨i, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_range.mpr ht, hmod, hnc⟩⟩

end TranslatedBlock

/-! Explicit reciprocal mass for the growing prime intervals in the
medium-divisor construction described in note #366061. -/
namespace TranslatedBlock

open Finset Real

private theorem twenty_mul_le_four_pow {j : ℕ} (hj : 3 ≤ j) : 20 * j ≤ 4 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

private theorem sixteen_pow_square (j : ℕ) : (4 ^ j : ℝ) ^ 2 = 16 ^ j := by
  rw [← pow_mul, Nat.mul_comm j 2, pow_mul]
  norm_num

theorem theta_lower_sixteen_pow {j : ℕ} (hj : 3 ≤ j) :
    (16 : ℝ) ^ j * Real.log 2 / 2 ≤ Chebyshev.theta ((16 : ℕ) ^ j) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  let N := (16 : ℕ) ^ j
  have hNpos : 0 < N := pow_pos (by decide) _
  have hN : (N : ℝ) = 16 ^ j := by dsimp [N]; norm_cast
  have hNge : 1 ≤ (N : ℝ) := by exact_mod_cast hNpos
  have hsqrt : √(N : ℝ) = 4 ^ j := by
    rw [hN, ← sixteen_pow_square, Real.sqrt_sq (by positivity)]
  have hlN : Real.log (N : ℝ) = (4 * j) * Real.log 2 := by
    rw [hN, Real.log_pow, h16]
    ring
  have hadd : Real.log ((N : ℝ) + 1) ≤ (1 + 4 * j) * Real.log 2 := by
    calc
      _ ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ = (1 + 4 * j) * Real.log 2 := by
        rw [Real.log_mul (by norm_num) (by positivity), hlN]
        ring
  have hbound : 20 * (j : ℝ) ≤ 4 ^ j := by exact_mod_cast twenty_mul_le_four_pow hj
  have hj' : (3:ℝ) ≤ j := by exact_mod_cast hj
  have hx : (1:ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  have hpos : (0:ℝ) ≤ 4 ^ j := by positivity
  have herror : 2 * ((1 + 4 * (j:ℝ)) + 8 * j * 4 ^ j) ≤ (16 : ℝ) ^ j := by
    rw [← sixteen_pow_square]
    nlinarith [mul_le_mul_of_nonneg_right hbound hpos,
      mul_le_mul_of_nonneg_left hx (show 0 ≤ 4 * (j:ℝ) by positivity)]
  have hθ := Chebyshev.theta_ge N
  rw [hsqrt, hlN, hN] at hθ
  rw [hN] at hadd
  nlinarith [mul_le_mul_of_nonneg_right herror hlog.le]

theorem reciprocal_sixteen_band (j : ℕ) (hj : 2 ≤ j) :
    3 / (32 * ((j : ℝ) + 1)) ≤
      ∑ p ∈ (Ioc (16 ^ j) (16 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / p := by
  let A := (16 : ℕ) ^ j
  let X := (16 : ℕ) ^ (j + 1)
  let P := (Ioc A X).filter Nat.Prime
  have hA : A ≤ X := Nat.pow_le_pow_right (by decide) (Nat.le_succ j)
  have hApos : 0 < A := pow_pos (by decide) _
  have hXpos : 0 < X := pow_pos (by decide) _
  have hAcast : (A:ℝ) = 16 ^ j := by dsimp [A]; norm_cast
  have hXcast : (X:ℝ) = 16 ^ (j+1) := by dsimp [X]; norm_cast
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlogX : Real.log (X:ℝ) = 4 * ((j:ℝ) + 1) * Real.log 2 := by
    rw [hXcast, Real.log_pow, h16]
    push_cast
    ring
  have hθX := theta_lower_sixteen_pow (j := j+1) (by omega)
  have hθA := Chebyshev.theta_le_log4_mul_x (x := A) (by positivity)
  have hcombine : Chebyshev.theta (A:ℝ) + (∑ p ∈ P, Real.log p) = Chebyshev.theta (X:ℝ) := by
    rw [Chebyshev.theta, Chebyshev.theta]
    simp only [Nat.floor_natCast]
    unfold P
    rw [sum_filter, sum_filter, sum_filter, sum_Ioc_consecutive _ (Nat.zero_le A) hA]
  have hterm (p : ℕ) (hp : p ∈ P) :
      Real.log p ≤ ((X : ℝ) * Real.log (X : ℝ)) * (1 / p : ℝ) := by
    obtain ⟨hI,hpr⟩ := mem_filter.mp hp
    have hple : (p:ℝ) ≤ X := by exact_mod_cast (mem_Ioc.mp hI).2
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    have hlo := Real.log_le_log hp0 hple
    rw [mul_one_div]
    apply (le_div_iff₀ hp0).mpr
    exact (mul_le_mul hlo hple hp0.le (Real.log_nonneg (by exact_mod_cast hXpos))).trans_eq (mul_comm ..)
  have hupper : (∑ p ∈ P, Real.log p) ≤ ((X:ℝ) * Real.log X) * (∑ p ∈ P, (1:ℝ)/p) := by
    rw [mul_sum]
    exact sum_le_sum hterm
  have hlower : 6 * (16:ℝ)^j * Real.log 2 ≤ ∑ p ∈ P, Real.log p := by
    have hθX' : (16:ℝ) ^ (j+1) * Real.log 2 / 2 ≤ Chebyshev.theta (X:ℝ) := by simpa [X] using hθX
    rw [h4, hAcast] at hθA
    rw [hAcast] at hcombine
    rw [pow_succ] at hθX'
    nlinarith
  have hh := hlower.trans hupper
  rw [hlogX, hXcast, pow_succ] at hh
  have hd : 0 < 32 * ((j:ℝ) + 1) := by positivity
  change 3 / _ ≤ ∑ p ∈ P, (1:ℝ)/p
  apply (div_le_iff₀ hd).mpr
  apply (mul_le_mul_iff_right₀ (a := 2 * (16:ℝ)^j * Real.log 2) (by positivity)).mp
  calc
    (2 * (16:ℝ)^j * Real.log 2) * 3 = 6 * (16:ℝ)^j * Real.log 2 := by ring
    _ ≤ _ := hh
    _ = _ := by ring

/-- A subinterval consisting of a adjacent power-of-16 bands, placed within the first
2*r*a exponents. Its mass is at least 3/(64*r), even at the top of the range. -/
theorem reciprocal_subband {a r c : ℕ} (ha : 2 ≤ a) (hr : 1 ≤ r) (hc : 2 ≤ c)
    (hc' : c+a ≤ 2*r*a) :
    3 / (64 * (r:ℝ)) ≤ ∑ p ∈ (Ioc (16 ^ c) (16 ^ (c+a))).filter Nat.Prime, (1 : ℝ) / p := by
  let S (b : ℕ) := ∑ p ∈ (Ioc (16 ^ c) (16 ^ (c+b))).filter Nat.Prime, (1:ℝ)/p
  have ha' : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hS (b : ℕ) (hb : b ≤ a) : (b : ℝ) * (3 / (64 * (r:ℝ) * (a:ℝ))) ≤ S b := by
    induction b with
    | zero => simp [S]
    | succ b ih =>
      specialize ih (by omega)
      have hstep := reciprocal_sixteen_band (c+b) (by omega)
      have hj : (↑(c+b):ℝ) + 1 ≤ 2 * (r:ℝ) * (a:ℝ) := by
        exact_mod_cast (show c+b+1 ≤ 2*r*a by omega)
      have hd : 3 / (64*(r:ℝ)*(a:ℝ)) ≤ 3 / (32*((↑(c+b):ℝ)+1)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        linarith
      have hsplit : S b + (∑ p ∈ (Ioc (16 ^ (c+b)) (16 ^ (c+b+1))).filter Nat.Prime,
          (1:ℝ)/p) = S (b+1) := by
        dsimp [S]
        rw [sum_filter, sum_filter, sum_filter]
        exact sum_Ioc_consecutive _ (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [← hsplit, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hd.trans hstep)
  have hfinal := hS a le_rfl
  convert hfinal using 1
  field_simp

end TranslatedBlock

/-! Quantitative finite CRT incidence bound for the medium-divisor construction
in @PianothShaveck's note #366061. -/
namespace TranslatedBlock

open Finset

/-- A nonzero multiple of M congruent to the desired offset has an index t. -/
theorem local_index {M p j : ℕ} (hc : M.Coprime p) (hj : 0 < j) (hj' : j < p) :
    ∃ t : ℕ, M * (t+1) ≡ j [MOD p] := by
  let a := Nat.chineseRemainder hc 0 j
  have hdvd : M ∣ a.val := Nat.modEq_zero_iff_dvd.mp a.property.1
  obtain ⟨s, hs⟩ := hdvd
  have hz : s ≠ 0 := by
    rintro rfl
    have hz := a.property.2
    change a.val % p = j % p at hz
    rw [hs, Nat.mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt hj'] at hz
    omega
  refine ⟨s-1, ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s), ← hs]
  exact a.property.2

/-- Count solutions in the first T indices to a simultaneously soluble family of moduli. -/
theorem crt_fiber_lower {r M T : ℕ} (q a : Fin r → ℕ)
    (hp : ∀ i, (q i).Prime) (hq : Function.Injective q)
    (localSol : ∀ i, ∃ t, M*(t+1) ≡ a i [MOD q i]) :
    T / (∏ i, q i) ≤ ((range T).filter (fun t => ∀ i, M*(t+1) ≡ a i [MOD q i])).card := by
  classical
  choose b hb using localSol
  have h0 (i : Fin r) (_ : i ∈ (univ : Finset (Fin r))) : q i ≠ 0 := (hp i).ne_zero
  have hc : Set.Pairwise (↑(univ : Finset (Fin r))) (fun i j => (q i).Coprime (q j)) := by
    intro i _ j _ hij
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hij (hq h))
  let w := Nat.chineseRemainderOfFinset b q univ h0 hc
  let Q := ∏ i, q i
  have hw : w.val < Q := Nat.chineseRemainderOfFinset_lt_prod b q h0 hc
  have hQ : 0 < Q := by exact lt_of_le_of_lt (Nat.zero_le _) hw
  rw [← card_range (T / ∏ i, q i)]
  apply card_le_card_of_injOn (fun h : ℕ => w.val+h*Q)
  · intro h hh
    have hh' : h < T/Q := mem_range.mp hh
    have hle := Nat.mul_le_mul_right Q (show h+1 ≤ T / Q by omega)
    have hbound := hle.trans (Nat.div_mul_le_self T Q)
    rw [Nat.add_mul, Nat.one_mul] at hbound
    refine mem_filter.mpr ⟨mem_range.mpr (show w.val+h*Q < T by omega), fun i => ?_⟩
    have hdiv : q i ∣ Q := Finset.dvd_prod_of_mem _ (mem_univ i)
    have hstep : w.val+h*Q ≡ w.val [MOD q i] := by
      apply Nat.left_modEq_add_iff.mpr (dvd_mul_of_dvd_right hdiv _ ) |>.symm
    have hx := hstep.trans (w.property i (mem_univ i))
    exact ((hx.add_right 1).mul_left M).trans (hb i)
  · intro n _ m _ he
    exact Nat.eq_of_mul_eq_mul_right hQ (Nat.add_left_cancel he)

/-- At most L distinct primes exceeding X divide a positive integer at most X^L. -/
theorem prime_divisor_count {X n L : ℕ} (hX : 1 < X) (hn : 0 < n) (hn' : n ≤ X^L)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ X ≤ p) :
    (P.filter (· ∣ n)).card ≤ L := by
  let D := P.filter (· ∣ n)
  have hsub : D ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpP,hpd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hP p hpP).1,hpd,hn.ne'⟩
  have hd : (∏ p ∈ D, p) ∣ n :=
    dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) n.prod_primeFactors_dvd
  have hle : X ^ D.card ≤ ∏ p ∈ D, p := by
    calc
      X ^ D.card = ∏ _p ∈ D, X := by simp
      _ ≤ _ := Finset.prod_le_prod' fun p hp => (hP p (mem_filter.mp hp).1).2
  exact (pow_le_pow_iff_right₀ hX).mp (hle.trans ((Nat.le_of_dvd hn hd).trans hn'))

end TranslatedBlock

namespace TranslatedBlock
open Finset
open scoped Classical

/-- Flooring T/Q loses at most a factor two when the entire period fits. -/
theorem half_period_lower {Q T : ℕ} (hQ : 0 < Q) (hQT : Q ≤ T) :
    (T : ℝ) / (2 * Q) ≤ (T / Q : ℕ) := by
  have hpos := (Nat.le_div_iff_mul_le hQ).mpr (by simpa using hQT : 1*Q ≤ T)
  have hdiv := Nat.mod_add_div T Q
  have hmod := Nat.mod_lt T hQ
  have hmul := Nat.mul_le_mul_left Q hpos
  have hnat : T ≤ 2 * Q * (T/Q) := by nlinarith
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*Q)).mpr
  simpa [mul_comm, mul_left_comm, mul_assoc] using (show (T:ℝ) ≤ 2 * (Q:ℝ) * ((T/Q : ℕ):ℝ) by exact_mod_cast hnat)

/-- Density of indices at which every offset has a prime divisor among its assigned family.
The families may depend on the offset and must give different primes across coordinates. -/
theorem medium_divisor_incidence {r M T X L : ℕ} (P : Fin r → Finset ℕ)
    (hX : 1 < X) (hMr : r < M)
    (hsize : M*T ≤ X^L)
    (hP : ∀ i p, p ∈ P i → p.Prime ∧ X ≤ p ∧ M < p)
    (hdisj : ∀ f ∈ Fintype.piFinset P, Function.Injective f)
    (hprod : ∀ f ∈ Fintype.piFinset P, (∏ i, f i) ≤ T) :
    ∃ G ⊆ range T,
      (T:ℝ) / 2 * (∏ i, ∑ p ∈ P i, (1:ℝ)/p) ≤ G.card * (L:ℝ)^r ∧
      ∀ t ∈ G, ∀ i, ∃ p ∈ P i, p ∣ M*(t+1)-(i.val+1) := by
  classical
  let A (t : ℕ) (i : Fin r) := M*(t+1) - (i.val+1)
  let G := (range T).filter (fun t => ∀ i, ∃ p ∈ P i, p ∣ A t i)
  let F := Fintype.piFinset P
  let R (f : Fin r → ℕ) (t : ℕ) := ∀ i, M*(t+1) ≡ i.val+1 [MOD f i]
  have hge (t : ℕ) (i : Fin r) : i.val+1 < M*(t+1) :=
    lt_of_lt_of_le (by omega : i.val+1 < M) (Nat.le_mul_of_pos_right M (by omega))
  have hiff (t : ℕ) (i : Fin r) (p : ℕ) :
      M*(t+1) ≡ i.val+1 [MOD p] ↔ p ∣ A t i :=
    ⟨fun h => (Nat.modEq_iff_dvd' (hge t i).le).mp h.symm,
      fun h => ((Nat.modEq_iff_dvd' (hge t i).le).mpr h).symm⟩
  have hrow (f : Fin r → ℕ) (hf : f ∈ F) :
      (T:ℝ)/2 * (∏ i, (1:ℝ)/f i) ≤ (G.bipartiteAbove R f).card := by
    have hfi := Fintype.mem_piFinset.mp hf
    have hp (i : Fin r) := (hP i _ (hfi i)).1
    have hlocal (i : Fin r) : ∃ t, M*(t+1) ≡ i.val+1 [MOD f i] := by
      have hMp := (hP i _ (hfi i)).2.2
      exact local_index (Nat.coprime_of_lt_prime (by omega) hMp (hp i)).symm (by omega) (by omega)
    have hc := crt_fiber_lower f (fun i => i.val+1) hp (hdisj f hf) hlocal (T := T)
    have hsubset : ((range T).filter (R f)) ⊆ G.bipartiteAbove R f := by
      intro t ht
      obtain ⟨ht',htR⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht', fun i =>
        ⟨f i, hfi i, (hiff t i _).mp (htR i)⟩⟩, htR⟩
    have hcard := hc.trans (card_le_card hsubset)
    have hQ : 0 < ∏ i, f i := Finset.prod_pos (fun i _ => (hp i).pos)
    calc
      (T:ℝ)/2 * (∏ i, (1:ℝ)/f i) = (T:ℝ) / (2 * ((∏ i, f i : ℕ):ℝ)) := by
        simp [Finset.prod_inv_distrib, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
      _ ≤ _ := half_period_lower hQ (hprod f hf)
      _ ≤ _ := by exact_mod_cast hcard
  have hcol (t : ℕ) (ht : t ∈ G) : (F.bipartiteBelow R t).card ≤ L^r := by
    let D (i : Fin r) := (P i).filter (· ∣ A t i)
    have hsub : F.bipartiteBelow R t ⊆ Fintype.piFinset D := by
      intro f hf
      obtain ⟨hf,hr⟩ := mem_filter.mp hf
      exact Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr
        ⟨Fintype.mem_piFinset.mp hf i, (hiff t i _).mp (hr i)⟩)
    have htT := mem_range.mp (mem_filter.mp ht).1
    have hD (i : Fin r) : (D i).card ≤ L := by
      apply prime_divisor_count (n := A t i) (X := X) hX (by dsimp [A]; have := hge t i; omega)
        ((Nat.sub_le _ _).trans ((Nat.mul_le_mul_left M (by omega : t+1 ≤ T)).trans hsize))
      exact fun p hp => ⟨(hP i p hp).1, (hP i p hp).2.1⟩
    calc
      _ ≤ _ := card_le_card hsub
      _ = ∏ i, (D i).card := Fintype.card_piFinset _
      _ ≤ ∏ _i : Fin r, L := Finset.prod_le_prod' fun i _ => hD i
      _ = _ := by simp
  refine ⟨G, filter_subset _ _, ?_, fun t ht => (mem_filter.mp ht).2⟩
  calc
    _ = ∑ f ∈ F, (T:ℝ)/2 * (∏ i, (1:ℝ)/f i) := by
      rw [Finset.prod_univ_sum, Finset.mul_sum]
    _ ≤ ∑ f ∈ F, ((G.bipartiteAbove R f).card : ℝ) := sum_le_sum hrow
    _ = ∑ t ∈ G, ((F.bipartiteBelow R t).card : ℝ) := by
      exact_mod_cast (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s := F) (t := G))
    _ ≤ ∑ _t ∈ G, (L:ℝ)^r := sum_le_sum fun t ht => by exact_mod_cast hcol t ht
    _ = _ := by simp

end TranslatedBlock

/-! An explicit polynomial saving at the upper end of the prime range on a
positive fraction of indices. The CRT incidence argument originates in note
#366061 by @PianothShaveck. Splitting one interval of primes into r disjoint
subintervals eliminates collisions, and the factor-two rounding bound permits
the saving given below. -/
namespace TranslatedBlock
open Finset
open scoped Classical

/-- A flexible power saving for every r≥1. With m=max(2,r) and s≥r,
X=16^(sa), T=16^(ma(s+r)), so X=T^(s/(m(s+r))). The exponent
can approach 1/m while the density constant remains independent of M and a. -/
theorem flexible_upper_prime_tail (r M a s : ℕ) (hr : 1 ≤ r) (ha : 2 ≤ a)
    (hs : r ≤ s) (hMr : r < M) (hMX : M ≤ 16 ^ (s*a)) :
    let X := 16 ^ (s*a)
    let m := max 2 r
    let T := (16 ^ ((s+r)*a)) ^ m
    ∃ G ⊆ range T,
      (T:ℝ) / 2 * (3 / (64*((s+r:ℕ):ℝ)))^r ≤ G.card * ((2*m+1 : ℕ):ℝ)^r ∧
      ∀ t ∈ G, ∀ i : Fin r, ∀ p : ℕ, p.Prime → p ∣ M*(t+1)-(i.val+1) → X*p ≤ M*T := by
  classical
  let X := (16:ℕ) ^ (s*a)
  let Y := (16:ℕ) ^ ((s+r)*a)
  let m := max 2 r
  let T := Y^m
  let P (i : Fin r) := (Ioc (16 ^ ((s+i.val)*a)) (16 ^ ((s+i.val+1)*a))).filter Nat.Prime
  have hExp : 1 ≤ s*a := Nat.mul_pos (by omega) (by omega)
  have hX : 1 < X := one_lt_pow₀ (by decide) (by omega)
  have hXY : X ≤ Y := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right a (by omega))
  have hYpos : 0 < Y := by dsimp [Y]; positivity
  have hm : r ≤ m := le_max_right _ _
  have hm2 : 2 ≤ m := le_max_left _ _
  have hlo (i : Fin r) : X ≤ 16 ^ ((s+i.val)*a) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right a (by omega))
  have hhi (i : Fin r) : 16 ^ ((s+i.val+1)*a) ≤ Y :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right a (by omega))
  have hP (i : Fin r) (p : ℕ) (hp : p ∈ P i) : p.Prime ∧ X ≤ p ∧ M < p := by
    obtain ⟨hI, hp'⟩ := mem_filter.mp hp
    have hlt := (hlo i).trans_lt (mem_Ioc.mp hI).1
    exact ⟨hp', hlt.le, hMX.trans_lt hlt⟩
  have hinj (f : Fin r → ℕ) (hf : f ∈ Fintype.piFinset P) : Function.Injective f := by
    have hinc : StrictMono f := by
      intro i j hij
      have hfi := mem_Ioc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hf i)).1
      have hfj := mem_Ioc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hf j)).1
      have hij' : i.val+1 ≤ j.val := hij
      exact hfi.2.trans_lt ((Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right a (by omega : s+i.val+1 ≤ s+j.val))).trans_lt hfj.1)
    exact hinc.injective
  have hprod (f : Fin r → ℕ) (hf : f ∈ Fintype.piFinset P) : (∏ i, f i) ≤ T := by
    calc
      _ ≤ ∏ _i : Fin r, Y := Finset.prod_le_prod' fun i _ =>
        (mem_Ioc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hf i)).1).2.trans (hhi i)
      _ = Y^r := by simp
      _ ≤ T := Nat.pow_le_pow_right hYpos hm
  have hYX : Y ≤ X^2 := by
    dsimp [Y, X]
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ (s+s)*a := Nat.mul_le_mul_right a (by omega)
      _ = _ := by ring
  have hsize : M*T ≤ X^(2*m+1) := by
    calc
      _ ≤ X*((X^2)^m) := Nat.mul_le_mul hMX (Nat.pow_le_pow_left hYX m)
      _ = _ := by rw [← pow_mul, pow_succ']
  obtain ⟨G,hG,hc,hdvd⟩ := medium_divisor_incidence P hX hMr hsize hP hinj hprod
  have hmass (i : Fin r) : 3/(64 * ((s+r:ℕ):ℝ)) ≤ ∑ p ∈ P i, (1:ℝ)/p := by
    have hle : 2 ≤ (s+i.val)*a :=
      le_trans ha (Nat.le_mul_of_pos_left _ (by omega))
    have he : (s+i.val)*a+a ≤ 2*(s+r)*a := by
      rw [← Nat.succ_mul]
      apply Nat.mul_le_mul_right
      omega
    have h := reciprocal_subband ha (show 1 ≤ s+r by omega) hle he
    simpa only [P, Nat.add_mul, Nat.one_mul, Nat.add_assoc] using h
  have hmass' : (3 / (64*((s+r:ℕ):ℝ)))^r ≤ ∏ i, ∑ p ∈ P i, (1:ℝ)/p := by
    calc
      _ = ∏ _i : Fin r, 3 / (64*((s+r:ℕ):ℝ)) := by simp [div_pow]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => hmass i)
  refine ⟨G, hG, (mul_le_mul_of_nonneg_left hmass' (by positivity)).trans hc, ?_⟩
  intro t ht i p hp hpd
  obtain ⟨q,hq,hqd⟩ := hdvd t ht i
  have htT := mem_range.mp (hG ht)
  have hApos : 0 < M*(t+1)-(i.val+1) := by
    have h := Nat.le_mul_of_pos_right M (by omega : 0 < t+1)
    omega
  have hA : M*(t+1)-(i.val+1) ≤ M*T :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_left M (by omega))
  by_cases heq : p = q
  · subst p
    have hqY := (mem_Ioc.mp (mem_filter.mp hq).1).2.trans (hhi i)
    calc
      X*q ≤ Y*Y := Nat.mul_le_mul hXY hqY
      _ = Y^2 := (sq Y).symm
      _ ≤ T := Nat.pow_le_pow_right hYpos hm2
      _ ≤ M*T := Nat.le_mul_of_pos_left T (by omega)
  · have hcop := (Nat.coprime_primes hp (hP i q hq).1).mpr heq
    have hdiv := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
    calc
      X*p ≤ q*p := Nat.mul_le_mul_right p (hP i q hq).2.1
      _ = p*q := Nat.mul_comm _ _
      _ ≤ _ := Nat.le_of_dvd hApos hdiv
      _ ≤ _ := hA

end TranslatedBlock

namespace TranslatedBlock
open Finset
open scoped Classical

/-- On the same positive-density set of indices, a cofactor carry is forced
for every prime outside the remaining middle range T<p^(u+2) and Xp≤MT.
The density denominator and the two powers are independent of the progression
modulus M. The parameter s can be as large as desired. -/
theorem full_two_ended_sieve (k s : ℕ) (hs : k+1 ≤ s) :
    let r := k+1
    let m := max 2 r
    let K := 2*(64*(s+r)*(2*m+1))^r
    ∃ u ≥ 2, ∀ a B M : ℕ, 2 ≤ a → 3 ≤ B → r ≤ B → r < M → M ≤ 16^(s*a) →
      let X := 16^(s*a)
      let T := (16^((s+r)*a))^m
      ∃ V ⊆ range T, T ≤ 2*K*V.card ∧
        ∀ t ∈ V, ∀ p : ℕ, p.Prime → B < p → (p^(u+2) ≤ T ∨ M*T < X*p) →
          ∀ i ≤ k, (M*(t+1)-1)%p = i →
            ∃ j ≥ 1, p^j ≤ 2 * (((M*(t+1)-1-i)/p) % p^j) := by
  classical
  let r := k+1
  let m := max 2 r
  let K := 2*(64*(s+r)*(2*m+1))^r
  have hr : 1 ≤ r := Nat.succ_pos _
  have hK : 0 < K := by
    have h : 0 < s+r := by omega
    dsimp [K]
    positivity
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hlimit : Filter.Tendsto (fun u : ℕ => (18 * ((k:ℝ)+1))*(2/3:ℝ)^u)
      Filter.atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3)
      (by norm_num : (2/3:ℝ) < 1)
    simpa using h.const_mul (18*((k:ℝ)+1))
  obtain ⟨v,hv⟩ := Filter.eventually_atTop.mp (hlimit.eventually
    (Iio_mem_nhds (show (0:ℝ) < 1/(2*K) by positivity)))
  let u := max v 2
  have hu : 2 ≤ u := le_max_right _ _
  refine ⟨u,hu,?_⟩
  intro a B M ha hB hrB hMr hMX
  let X := (16:ℕ)^(s*a)
  let T := ((16:ℕ)^((s+r)*a))^m
  have hTpos : 0 < T := by dsimp [T]; positivity
  obtain ⟨G,hGT,hG,hupper⟩ := flexible_upper_prime_tail r M a s hr ha hs hMr hMX
  have hG' : T ≤ K*G.card := by
    have hsr : (0:ℝ) < ↑(s+r) := by exact_mod_cast (show 0 < s+r by omega)
    have h3 : (1:ℝ) ≤ 3^r := one_le_pow₀ (by norm_num)
    have hpos : (0:ℝ) ≤ T := Nat.cast_nonneg T
    change (T:ℝ)/2 * (3 / (64 * ((s+r:ℕ):ℝ)))^r ≤
      (G.card:ℝ)*((2*m+1:ℕ):ℝ)^r at hG
    rw [div_pow] at hG
    field_simp at hG
    have hreal : (T:ℝ) ≤ ((2*(64*(s+r)*(2*m+1))^r:ℕ):ℝ)*(G.card:ℝ) := by
      push_cast at hG ⊢
      simp only [mul_pow] at hG ⊢
      nlinarith [mul_le_mul_of_nonneg_left h3 hpos]
    exact_mod_cast hreal
  let Y := Nat.nthRoot (u+2) T
  have hYT : Y^(u+2) ≤ T := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by omega))
  obtain ⟨E,_,hE,hsmall⟩ := geometric_block_carries k u B M 0 T Y hu hB hrB hMr hTpos hYT
  have heps : (18*((k:ℝ)+1))*(2/3:ℝ)^u ≤ 1/(2*K) := (hv u (le_max_left _ _)).le
  have hE' : 2*K*E.card ≤ T := by
    have hbound := hE.trans (mul_le_mul_of_nonneg_right heps (Nat.cast_nonneg T))
    have hh : (E.card:ℝ) ≤ T/(2*(K:ℝ)) := by
      simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hbound
    have hh' := (le_div_iff₀ (by positivity : (0:ℝ) < 2*K)).mp hh
    exact_mod_cast (show 2*(K:ℝ)*(E.card:ℝ) ≤ T by linarith)
  refine ⟨G \ E, sdiff_subset.trans hGT, ?_, ?_⟩
  · change T ≤ 2*K*(G \ E).card
    have hcount := Nat.mul_le_mul_left (2*K) (card_le_card_sdiff_add_card (s := G) (t := E))
    nlinarith
  · intro t ht p hp hBp hpRange i hi hmod
    obtain ⟨htG,htE⟩ := mem_sdiff.mp ht
    rcases hpRange with hpow | hlarge
    · have hpY : p ≤ Y := by
        by_contra! hy
        exact (Nat.not_lt_of_ge hpow) ((Nat.nthRoot_lt_iff (by omega)).mp hy)
      exact hsmall t (mem_range.mp (hGT htG)) htE p hp hBp hpY i hi hmod
    · have hi' : i < p := by omega
      have hMle := Nat.le_mul_of_pos_right M (by omega : 0 < t+1)
      have hm : i ≡ M*(t+1)-1 [MOD p] := by
        change i % p = (M*(t+1)-1)%p
        rw [Nat.mod_eq_of_lt hi', hmod]
      have hir : i < r := Nat.lt_succ_of_le hi
      have hd := (Nat.modEq_iff_dvd' (by omega : i ≤ M*(t+1)-1)).mp hm
      have hd' : p ∣ M*(t+1)-(i+1) := by
        rwa [show M*(t+1)-(i+1) = M*(t+1)-1-i by omega]
      have hh := hupper t htG ⟨i,hir⟩ p hp hd'
      exact False.elim ((Nat.not_lt_of_ge hh) hlarge)

end TranslatedBlock

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro k
  obtain ⟨u,hu,hwindow⟩ := TranslatedBlock.full_two_ended_sieve k (9*(k+1)) (by omega)
  refine ⟨u,hu,?_⟩
  intro a B M ha hB hkB hM hMX
  obtain ⟨V,hV,hcount,hgood⟩ := hwindow a B M ha hB hkB hM hMX
  let N := ((16:ℕ)^((9*(k+1)+(k+1))*a)) ^ max 2 (k+1)
  let X := (16:ℕ)^(9*(k+1)*a)
  let D := 4*(64*(9*(k+1)+(k+1))*(2*max 2 (k+1)+1))^(k+1)
  let carry (t p : ℕ) := ∀ i ≤ k, p ∣ M*(t+1)-1-i →
    let q := (M*(t+1)-1-i)/p
    (q < p ∧ p ≤ 2*q) ∨ ∃ j ≥ 1, p^j ≤ 2*(q % p^j)
  let F := (range N).filter (fun t => ∀ p : ℕ, p.Prime → B < p →
    (p^(u+2) ≤ N ∨ M*N < X*p) → carry t p)
  have hsub : V ⊆ F := by
    intro t ht
    refine mem_filter.mpr ⟨hV ht, ?_⟩
    intro p hp hBp hr i hi hdvd
    have hle := Nat.le_mul_of_pos_right M (by omega : 0 < t+1)
    have hi' : i ≤ M*(t+1)-1 := by omega
    have hmod := ((Nat.modEq_iff_dvd' hi').mpr hdvd).symm
    change (M*(t+1)-1)%p = i%p at hmod
    rw [Nat.mod_eq_of_lt (by omega : i < p)] at hmod
    exact Or.inr (hgood t ht p hp hBp hr i hi hmod)
  change N ≤ D*F.card
  have hh : N ≤ D*V.card := by simpa only [D, N, ← Nat.mul_assoc] using hcount
  exact hh.trans (Nat.mul_le_mul_left D (card_le_card hsub))
