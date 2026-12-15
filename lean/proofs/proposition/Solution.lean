import Target
import Erdos1054SmallRatioKovac

open Filter
open scoped BigOperators Topology

private theorem unit_prefix_zero (n : ℕ) : erdos468PrefixSum n 1 = 0 := by
  unfold erdos468PrefixSum
  apply Finset.sum_eq_zero
  intro d hd
  have h := (Finset.mem_filter.mp hd).2
  omega

private theorem full_cutoff_eq_nonunit_add_one {n t : ℕ} (hn : 0 < n) (ht : 1 ≤ t) :
    Represented.Fdiv n t = erdos468PrefixSum n t + 1 := by
  have hunit : 1 ∈ n.divisors.filter (· ≤ t) :=
    Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hn.ne', ht⟩
  have herase : (n.divisors.filter (· ≤ t)).erase 1 =
      n.divisors.filter (fun d => 1 < d ∧ d ≤ t) := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hd, hdt⟩
      have hdpos := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn
      exact ⟨hd, by omega, hdt⟩
    · rintro ⟨hd, hd1, hdt⟩
      exact ⟨by omega, hd, hdt⟩
  unfold Represented.Fdiv erdos468PrefixSum
  rw [← herase]
  exact (Finset.sum_erase_add _ _ hunit).symm

/-- A zero-length full prefix gives the empty nonunit prefix. Positive lengths
use their last genuine divisor, even when the full prefix is zero-padded. -/
private theorem shifted_prefix_cutoff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∃ t ∈ n.divisors, erdos468PrefixSum n t = Erdos1054.OriginalNth.prefixSum n k - 1 := by
  have hnpos : 0 < n := by omega
  by_cases hk : k = 0
  · subst k
    exact ⟨1, Nat.one_mem_divisors.mpr hnpos.ne', by
      simp [unit_prefix_zero, Erdos1054.OriginalNth.prefixSum, Nat.Iio_eq_range]⟩
  · obtain ⟨t, ht, hcut⟩ := Erdos1054.OriginalNth.prefixSum_eq_cutoff hnpos
      (show 1 ≤ k by omega)
    have htpos := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ht) hnpos
    rw [full_cutoff_eq_nonunit_add_one hnpos htpos] at hcut
    exact ⟨t, ht, by omega⟩

/-- Beyond the empty nonunit prefix, the original cutoff and the official
zero-padded witness represent values differing by one. -/
private theorem shifted_witness_iff {n N : ℕ} (hn : 2 ≤ n) (hN : 2 ≤ N) :
    (∃ t ∈ n.divisors, 1 < t ∧ erdos468PrefixSum n t = N) ↔
      Erdos1054.OriginalNth.Witness (N + 1) n := by
  constructor
  · rintro ⟨t, ht, ht1, hsum⟩
    obtain ⟨k, hk, _, hcut⟩ := Represented.Fdiv_eq_prefixSumDivisors n t ht
    refine ⟨k, hk, ?_⟩
    rw [Erdos1054.OriginalNth.prefixSum_eq_sorted, ← hcut,
      full_cutoff_eq_nonunit_add_one (show 0 < n by omega) (show 1 ≤ t by omega), hsum]
  · rintro ⟨k, _, hsum⟩
    obtain ⟨t, ht, hcut⟩ := shifted_prefix_cutoff hn k
    have hnpos : 0 < n := by omega
    have htpos := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ht) hnpos
    have ht1 : 1 < t := by
      by_contra h
      have heq : t = 1 := by omega
      rw [heq, unit_prefix_zero, ← hsum] at hcut
      omega
    exact ⟨t, ht, ht1, by omega⟩

private theorem shifted_small_ratio {N : ℕ} {ε : ℝ} (hN : 2 ≤ N) (hε : 0 < ε)
    (h : erdos468SmallWitness N ε) :
    0 < Erdos1054.OriginalNth.f (N + 1) ∧
      (Erdos1054.OriginalNth.f (N + 1) : ℝ) ≤ ε * ((N + 1 : ℕ) : ℝ) := by
  obtain ⟨n, t, hn, ht, ht1, hsum, hle⟩ := h
  have hw := (shifted_witness_iff hn hN).mp ⟨t, ht, ht1, hsum⟩
  obtain ⟨hpos, hmin⟩ :=
    Erdos1054.OriginalNth.f_pos_le_of_witness (show 0 < N + 1 by omega) hw
  have hminR : (Erdos1054.OriginalNth.f (N + 1) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hmin
  have hshift : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ N + 1 by omega)
  exact ⟨hpos, hminR.trans (hle.trans (mul_le_mul_of_nonneg_left hshift hε.le))⟩

private theorem density_count_bound (A : Set ℕ) (N₀ X : ℕ) (ε : ℝ)
    (hN₀ : 2 ≤ N₀) (hε : 0 < ε)
    (hsmall : ∀ N : ℕ, N₀ ≤ N → N ∈ A → erdos468SmallWitness N ε) :
    (A ∩ Set.Iio X).ncard ≤ N₀ +
      ({n : ℕ | n ≤ X ∧ 0 < Erdos1054.OriginalNth.f n ∧
        (Erdos1054.OriginalNth.f n : ℝ) ≤ ε * (n : ℝ)} : Set ℕ).ncard := by
  let B : Set ℕ := {n | n ≤ X ∧ 0 < Erdos1054.OriginalNth.f n ∧
    (Erdos1054.OriginalNth.f n : ℝ) ≤ ε * (n : ℝ)}
  let predShift : ℕ → ℕ := fun n => n - 1
  have hBfin : B.Finite := (Set.finite_Iic X).subset fun _ hn => hn.1
  have hIfin : (Set.Iio N₀).Finite := Set.finite_Iio N₀
  have hsubset : A ∩ Set.Iio X ⊆ Set.Iio N₀ ∪ predShift '' B := by
    rintro N ⟨hNA, hNX⟩
    change N < X at hNX
    by_cases hN : N < N₀
    · exact Or.inl hN
    · have hNge : N₀ ≤ N := by omega
      have hratio := shifted_small_ratio (hN₀.trans hNge) hε (hsmall N hNge hNA)
      exact Or.inr ⟨N + 1, ⟨by omega, hratio⟩, by simp [predShift]⟩
  have hIcard : (Set.Iio N₀).ncard = N₀ := by
    have hI : Set.Iio N₀ = ↑(Finset.range N₀) := by
      ext n
      simp
    rw [hI, Set.ncard_coe_finset, Finset.card_range]
  calc
    (A ∩ Set.Iio X).ncard ≤ (Set.Iio N₀ ∪ predShift '' B).ncard :=
      Set.ncard_le_ncard hsubset (hIfin.union (hBfin.image predShift))
    _ ≤ (Set.Iio N₀).ncard + (predShift '' B).ncard := Set.ncard_union_le _ _
    _ ≤ N₀ + B.ncard := by
      rw [hIcard]
      exact Nat.add_le_add_left (Set.ncard_image_le hBfin) _

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨A, hDensity, hWitness⟩
  obtain ⟨C, hC, hbound⟩ := Erdos1054.SmallRatioKovac.small_ratio_count_le_cubic
  let ε : ℝ := 1 / (2 * (C + 1))
  have hden : 0 < 2 * (C + 1) := by positivity
  have hε : 0 < ε := one_div_pos.mpr hden
  have hεle : ε ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hlinear : C * ε ≤ 1 / 2 := by
    dsimp [ε]
    rw [mul_one_div, div_le_iff₀ hden]
    linarith
  have hεsq : ε ^ 2 ≤ 1 := by
    rw [sq]
    simpa only [one_mul] using mul_le_mul hεle hεle hε.le (zero_le_one : (0 : ℝ) ≤ 1)
  have hcubic : C * ε ^ 3 ≤ 1 / 2 := by
    calc
      C * ε ^ 3 = (C * ε) * ε ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul hlinear hεsq (by positivity) (by norm_num)
      _ = 1 / 2 := by ring
  obtain ⟨N₀, hN₀, hsmall⟩ := hWitness ε hε
  have hlarge : ∀ᶠ X : ℕ in atTop,
      (3 / 4 : ℝ) < ((A ∩ Set.Iio X).ncard : ℝ) / (X : ℝ) :=
    (tendsto_order.1 hDensity).1 _ (by norm_num)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hlarge
  let X : ℕ := max X₀ (4 * N₀ + 1)
  have hXgt : 4 * N₀ < X :=
    (Nat.lt_succ_self (4 * N₀)).trans_le (le_max_right X₀ (4 * N₀ + 1))
  have hXpos : 0 < X := by omega
  have hXposR : 0 < (X : ℝ) := by exact_mod_cast hXpos
  have hXgtR : 4 * (N₀ : ℝ) < (X : ℝ) := by exact_mod_cast hXgt
  have hlower := (lt_div_iff₀ hXposR).mp (hX₀ X (le_max_left _ _))
  have hcardR : ((A ∩ Set.Iio X).ncard : ℝ) ≤ (N₀ : ℝ) +
      (({n : ℕ | n ≤ X ∧ 0 < Erdos1054.OriginalNth.f n ∧
        (Erdos1054.OriginalNth.f n : ℝ) ≤ ε * (n : ℝ)}).ncard : ℝ) := by
    exact_mod_cast density_count_bound A N₀ X ε hN₀ hε hsmall
  have hcount := (hbound ε hε X).trans
    (mul_le_mul_of_nonneg_right hcubic hXposR.le)
  linarith
