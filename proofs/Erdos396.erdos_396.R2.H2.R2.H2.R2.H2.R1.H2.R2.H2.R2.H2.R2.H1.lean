import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2
import Mathlib

-- Credit: @gdinsdale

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

/-- A translated block of tail candidates retains all but the explicit geometric
loss. The estimate holds for every candidate subset in the block without
an independence hypothesis. -/
theorem survivors_inside_block (k u B M z T Y : ℕ) (hu : 2 ≤ u)
    (hB : 3 ≤ B) (hkB : k + 1 ≤ B) (hM : k + 1 < M)
    (hT : 1 ≤ T) (hYT : Y ^ (u + 2) ≤ T) (G : Finset ℕ) (hGT : G ⊆ range T)
    (htail : ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → Y < p →
      ∀ i ≤ k, (M * (t + (z + 1)) - 1) % p = i →
        ∃ j ≥ 1, p ^ j ≤ 2 * (((M * (t + (z + 1)) - 1 - i) / p) % p ^ j)) :
    ∃ V ⊆ G, (G.card : ℝ) - 18 * (k + 1 : ℝ) * (2 / 3 : ℝ) ^ u * T ≤ V.card ∧
      ∀ t ∈ V, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M * (t + (z + 1)) - 1) % p = i →
        ∃ j ≥ 1, p ^ j ≤ 2 * (((M * (t + (z + 1)) - 1 - i) / p) % p ^ j) := by
  classical
  obtain ⟨E, _, hcard, hgood⟩ := geometric_block_carries k u B M z T Y hu hB hkB hM hT hYT
  refine ⟨G \ E, sdiff_subset, ?_, ?_⟩
  · have hn : G.card ≤ (G \ E).card + E.card := card_le_card_sdiff_add_card
    have hreal : (G.card : ℝ) ≤ ((G \ E).card : ℝ) + (E.card : ℝ) := by exact_mod_cast hn
    linarith
  · intro t ht p hp hBp i hi hmod
    obtain ⟨htG,htE⟩ := mem_sdiff.mp ht
    by_cases hpY : p ≤ Y
    · exact hgood t (mem_range.mp (hGT htG)) htE p hp hBp hpY i hi hmod
    · exact htail t htG p hp hBp (by omega) i hi hmod

/-- For the eighteen shifts, the loss is less than two percent when
the prime cutoff has twenty-sixth power at most the block length. -/
theorem eighteen_shift_block (B M z T Y : ℕ) (hB : 18 ≤ B) (hM : 18 < M)
    (hT : 1 ≤ T) (hYT : Y ^ 26 ≤ T) :
    ∃ E : Finset ℕ, E ⊆ range T ∧ 50 * E.card ≤ T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → p ≤ Y →
        ∀ i ≤ 17, (M * (t + (z + 1)) - 1) % p = i →
        ∃ j ≥ 1, p ^ j ≤ 2 * (((M * (t + (z + 1)) - 1 - i) / p) % p ^ j) := by
  obtain ⟨E, hE, hcard, hgood⟩ := geometric_block_carries 17 24 B M z T Y
    (by decide) (by omega) hB hM hT hYT
  refine ⟨E, hE, ?_, hgood⟩
  have hc : (18 : ℝ) * (17 + 1) * (2 / 3 : ℝ) ^ 24 ≤ 1 / 50 := by norm_num
  have h := hcard.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
  have hr : (50 : ℝ) * E.card ≤ T := by linarith
  exact_mod_cast hr

end TranslatedBlock

open Finset

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2.H1 := by
  intro k D hD
  have htend : Filter.Tendsto (fun u : ℕ => (18 * ((k : ℝ) + 1)) * (2 / 3 : ℝ) ^ u)
      Filter.atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2 / 3)
      (by norm_num : (2/3:ℝ) < 1)
    simpa using h.const_mul (18 * ((k : ℝ) + 1))
  have hDR : (0:ℝ) < D := by exact_mod_cast hD
  obtain ⟨v,hv⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds
    (show (0:ℝ) < 1 / D by positivity)))
  let u := max v 2
  have hvu : v ≤ u := le_max_left _ _
  have hu : 2 ≤ u := le_max_right _ _
  refine ⟨u, hu, ?_⟩
  intro B M z T Y hB hk hM hT hYT
  obtain ⟨E,hE,hcard,hgood⟩ := TranslatedBlock.geometric_block_carries
    k u B M z T Y hu hB hk hM hT hYT
  refine ⟨E, hE, ?_, hgood⟩
  apply (Nat.le_div_iff_mul_le hD).mpr
  have hh : (18 * ((k:ℝ) + 1)) * (2/3:ℝ)^u ≤ 1/D := le_of_lt (hv u hvu)
  have hb := hcard.trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg T))
  have hc : (E.card : ℝ) * D ≤ T := by
    apply (le_div_iff₀ hDR).mp
    calc
      _ ≤ (1/(D:ℝ))*T := hb
      _ = T/D := by ring
  exact_mod_cast hc
