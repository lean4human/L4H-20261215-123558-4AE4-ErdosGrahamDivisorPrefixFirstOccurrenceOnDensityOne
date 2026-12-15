import Mathlib

/-
Changes for Lean4Human 4AE4: retain the cutoff, reflection, counting, and gcd/lcm lemmas used by the cubic bound.
Source: linrock/math-proofs at 0917cd01090b52088aa82b09c8c84689047b8171,
erdos-1054/Proofs/Erdos1054Conditional.lean.
Upstream compatibility-port notice: this file adapts erdos1054/Erdos1054Conditional.lean from
https://github.com/antoshashakov/Principia-Math-Solutions at c9910942522fbd3a07c034ac57947f56df6f0f6d
to Lean 4.35.0-rc2. The Apache License, Version 2.0 applies to these adapted portions.

The license text is in LICENSE.Apache-2.0.txt and at https://www.apache.org/licenses/LICENSE-2.0.
-/

open Finset
open scoped BigOperators ENNReal

namespace Represented

/-- The divisor-prefix sum of `e*d` whose final divisor is `d`:
    the sum of all divisors of `e*d` that are `≤ d`. -/
def F (e d : ℕ) : ℕ := ∑ q ∈ (e * d).divisors.filter (· ≤ d), q

/-- `g e n = ∑_{r ∣ n, r ≥ e} 1/r` (as a real number). -/
noncomputable def g (e n : ℕ) : ℝ := ∑ r ∈ n.divisors.filter (e ≤ ·), (1 : ℝ) / r

/-- Reflection identity: `F e d = (e*d) * g e (e*d)`. -/
theorem reflection (e d : ℕ) (he : 1 ≤ e) (hd : 1 ≤ d) :
    (F e d : ℝ) = (e * d : ℝ) * g e (e * d) := by
  set m := e * d with hm
  have hmpos : 0 < m := by rw [hm]; exact Nat.mul_pos he hd
  -- F as a sum over all divisors with an indicator
  have hF : (F e d : ℝ) = ∑ r ∈ m.divisors, (if r ≤ d then (r : ℝ) else 0) := by
    rw [F, ← hm, Nat.cast_sum, Finset.sum_filter]
  -- (m) * g as a sum over all divisors with an indicator
  have hg : (m : ℝ) * g e m = ∑ r ∈ m.divisors, (if e ≤ r then (m : ℝ) / r else 0) := by
    simp only [g, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs with h
    · rw [mul_one_div]
    · rw [mul_zero]
  -- the reflection of the indicator sum
  have hrefl :
      (∑ r ∈ m.divisors, (if (m / r) ≤ d then ((m / r : ℕ) : ℝ) else 0))
        = ∑ r ∈ m.divisors, (if r ≤ d then (r : ℝ) else 0) :=
    Nat.sum_div_divisors m (fun r => if r ≤ d then (r : ℝ) else 0)
  -- termwise: reflected F-indicator = g-indicator
  have hterm : (∑ r ∈ m.divisors, (if (m / r) ≤ d then ((m / r : ℕ) : ℝ) else 0))
        = ∑ r ∈ m.divisors, (if e ≤ r then (m : ℝ) / r else 0) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Nat.mem_divisors] at hr
    obtain ⟨hdvd, _⟩ := hr
    have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hdvd hmpos
    have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast hrpos.ne'
    have hval : ((m / r : ℕ) : ℝ) = (m : ℝ) / r := Nat.cast_div hdvd hrne
    have hmul : m / r * r = m := Nat.div_mul_cancel hdvd
    have hcond : (m / r ≤ d) ↔ (e ≤ r) := by
      constructor
      · intro h
        have h1 : m / r * r ≤ d * r := by gcongr
        rw [hmul] at h1
        have h2 : e * d ≤ r * d := by rw [hm, mul_comm d r] at h1; exact h1
        exact le_of_mul_le_mul_right h2 (by omega)
      · intro h
        have h1 : e * d ≤ r * d := by gcongr
        have h2 : m / r * r ≤ d * r := by rw [hmul, hm, mul_comm d r]; exact h1
        exact le_of_mul_le_mul_right h2 hrpos
    by_cases h : e ≤ r
    · rw [if_pos (hcond.mpr h), if_pos h, hval]
    · rw [if_neg (fun hc => h (hcond.mp hc)), if_neg h]
  rw [hF, ← hrefl, hterm, ← hg, hm]
  push_cast
  ring

/-- Sum of the `k` smallest divisors of `m`. -/
noncomputable def prefixSumDivisors (m k : ℕ) : ℕ :=
  ((m.divisors.sort (· ≤ ·)).take k).sum

/-- Sum of divisors of `m` that are `≤ d`. -/
def Fdiv (m d : ℕ) : ℕ := ∑ q ∈ m.divisors.filter (· ≤ d), q

lemma F_eq_Fdiv {m d : ℕ} (hd : d ∣ m) : F (m / d) d = Fdiv m d := by
  unfold F Fdiv
  rw [Nat.div_mul_cancel hd]

/-- The `toFinset` of the first `k` sorted divisors is exactly the divisors `≤` the `k`-th one. -/
lemma take_sort_toFinset (m k : ℕ) (hidx : k - 1 < (m.divisors.sort (· ≤ ·)).length) (hk1 : 1 ≤ k) :
    ((m.divisors.sort (· ≤ ·)).take k).toFinset
      = m.divisors.filter (· ≤ (m.divisors.sort (· ≤ ·))[k - 1]) := by
  classical
  have hslt : (m.divisors.sort (· ≤ ·)).SortedLT := Finset.sortedLT_sort m.divisors
  ext a
  simp only [List.mem_toFinset, Finset.mem_filter, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hiL : i < (m.divisors.sort (· ≤ ·)).length := lt_of_lt_of_le hi (min_le_right _ _)
    have hik : i ≤ k - 1 := by have := lt_of_lt_of_le hi (min_le_left _ _); omega
    refine ⟨by rw [← Finset.mem_sort (· ≤ ·)]; exact List.getElem_mem hiL, ?_⟩
    rw [hslt.getElem_le_getElem_iff]; exact hik
  · rintro ⟨haD, hale⟩
    have haL : a ∈ m.divisors.sort (· ≤ ·) := by rw [Finset.mem_sort]; exact haD
    obtain ⟨i, hiL, rfl⟩ := List.getElem_of_mem haL
    have hik : i ≤ k - 1 := by rw [← hslt.getElem_le_getElem_iff (hi := hiL) (hj := hidx)]; exact hale
    refine ⟨i, lt_of_le_of_lt hik (by omega), ?_⟩
    simp

/-- For a nodup list, the list sum equals the `Finset` sum over its `toFinset`. -/
lemma list_sum_eq_toFinset_sum : ∀ {l : List ℕ}, l.Nodup → l.sum = ∑ q ∈ l.toFinset, q := by
  classical
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro h
    rw [List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using (List.nodup_cons.1 h).1), ih (List.nodup_cons.1 h).2]

/-- **Sorted-prefix bridge (forward).** -/
lemma prefixSumDivisors_eq_Fdiv (m k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ m.divisors.card) :
    ∃ d, d ∈ m.divisors ∧ prefixSumDivisors m k = Fdiv m d := by
  classical
  have hlen : (m.divisors.sort (· ≤ ·)).length = m.divisors.card := Finset.length_sort _
  have hidx : k - 1 < (m.divisors.sort (· ≤ ·)).length := by rw [hlen]; omega
  refine ⟨(m.divisors.sort (· ≤ ·))[k - 1], ?_, ?_⟩
  · rw [← Finset.mem_sort (· ≤ ·)]; exact List.getElem_mem hidx
  · rw [prefixSumDivisors, Fdiv, ← take_sort_toFinset m k hidx hk1,
      list_sum_eq_toFinset_sum ((m.divisors.sort_nodup (· ≤ ·)).take)]

/-- **Sorted-prefix bridge (backward).** -/
lemma Fdiv_eq_prefixSumDivisors (m d : ℕ) (hd : d ∈ m.divisors) :
    ∃ k, 1 ≤ k ∧ k ≤ m.divisors.card ∧ Fdiv m d = prefixSumDivisors m k := by
  classical
  have hdL : d ∈ m.divisors.sort (· ≤ ·) := by rw [Finset.mem_sort]; exact hd
  obtain ⟨i, hiL, hdi⟩ := List.getElem_of_mem hdL
  have hlen : (m.divisors.sort (· ≤ ·)).length = m.divisors.card := Finset.length_sort _
  refine ⟨i + 1, by omega, by rw [← hlen]; omega, ?_⟩
  have hidx : (i + 1) - 1 < (m.divisors.sort (· ≤ ·)).length := by omega
  have hdeq : (m.divisors.sort (· ≤ ·))[(i + 1) - 1] = d := by simp [hdi]
  rw [prefixSumDivisors, Fdiv, ← hdeq, ← take_sort_toFinset m (i + 1) hidx (by omega),
    list_sum_eq_toFinset_sum ((m.divisors.sort_nodup (· ≤ ·)).take)]

/-- The set of `n ≤ X` satisfying `P`. -/
def setUpTo (P : ℕ → Prop) (X : ℕ) : Set ℕ := {n | n ≤ X ∧ P n}

/-- The number of `n ≤ X` satisfying `P`. -/
noncomputable def countUpTo (P : ℕ → Prop) (X : ℕ) : ℕ := (setUpTo P X).ncard

lemma setUpTo_finite (P : ℕ → Prop) (X : ℕ) : (setUpTo P X).Finite :=
  (Set.finite_Iic X).subset (fun _ hn => hn.1)

/-- Single-variable `p`-series in `ℝ≥0∞`: `Sp p = ∑' n, ofReal (n^{-p})`. -/
noncomputable def Sp (p : ℝ) : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal ((n : ℝ) ^ (-p))

/-- For `1 < p`, the `p`-series is finite. -/
lemma Sp_ne_top {p : ℝ} (hp : 1 < p) : Sp p ≠ ⊤ := by
  have hf : ∀ r : ℕ, (0 : ℝ) ≤ (r : ℝ) ^ (-p) := fun r => Real.rpow_nonneg (by positivity) _
  have hsum : Summable (fun r : ℕ => (r : ℝ) ^ (-p)) := by
    have heq : (fun r : ℕ => (r : ℝ) ^ (-p)) = (fun r : ℕ => 1 / (r : ℝ) ^ p) := by
      funext r; rw [Real.rpow_neg (by positivity), one_div]
    rw [heq]; exact (Real.summable_one_div_nat_rpow).mpr hp
  rw [Sp, ← ENNReal.ofReal_tsum_of_nonneg hf hsum]
  exact ENNReal.ofReal_ne_top

/-- Two-factor product `tsum` factorization. -/
lemma tsum_mul_prod {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' p : α × β, f p.1 * g p.2) = (∑' a, f a) * (∑' b, g b) := by
  rw [ENNReal.tsum_prod']
  rw [show (∑' (a : α) (b : β), f a * g b) = ∑' (a : α), f a * (∑' b, g b) from
    tsum_congr (fun a => ENNReal.tsum_mul_left)]
  rw [ENNReal.tsum_mul_right]

/-- Factorization of a seven-fold `tsum` into a product of single-variable sums
(right-associated). -/
lemma tsum7 (f₁ f₂ f₃ : ℕ → ℝ≥0∞) :
    (∑' p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ,
      f₁ p.1 * f₂ p.2.1 * f₂ p.2.2.1 * f₂ p.2.2.2.1 * f₃ p.2.2.2.2.1
        * f₃ p.2.2.2.2.2.1 * f₃ p.2.2.2.2.2.2)
      = (∑' a, f₁ a) * ((∑' a, f₂ a) * ((∑' a, f₂ a) * ((∑' a, f₂ a)
          * ((∑' a, f₃ a) * ((∑' a, f₃ a) * (∑' a, f₃ a)))))) := by
  have e1 : (∑' p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ,
      f₁ p.1 * f₂ p.2.1 * f₂ p.2.2.1 * f₂ p.2.2.2.1 * f₃ p.2.2.2.2.1
        * f₃ p.2.2.2.2.2.1 * f₃ p.2.2.2.2.2.2)
      = ∑' p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
        f₁ p.1 * (f₂ p.2.1 * f₂ p.2.2.1 * f₂ p.2.2.2.1 * f₃ p.2.2.2.2.1
          * f₃ p.2.2.2.2.2.1 * f₃ p.2.2.2.2.2.2) := tsum_congr (fun p => by ring)
  have e2 : (∑' q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ,
      f₂ q.1 * f₂ q.2.1 * f₂ q.2.2.1 * f₃ q.2.2.2.1 * f₃ q.2.2.2.2.1 * f₃ q.2.2.2.2.2)
      = ∑' q : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ),
        f₂ q.1 * (f₂ q.2.1 * f₂ q.2.2.1 * f₃ q.2.2.2.1 * f₃ q.2.2.2.2.1 * f₃ q.2.2.2.2.2) :=
    tsum_congr (fun q => by ring)
  have e3 : (∑' q : ℕ × ℕ × ℕ × ℕ × ℕ,
      f₂ q.1 * f₂ q.2.1 * f₃ q.2.2.1 * f₃ q.2.2.2.1 * f₃ q.2.2.2.2)
      = ∑' q : ℕ × (ℕ × ℕ × ℕ × ℕ),
        f₂ q.1 * (f₂ q.2.1 * f₃ q.2.2.1 * f₃ q.2.2.2.1 * f₃ q.2.2.2.2) :=
    tsum_congr (fun q => by ring)
  have e4 : (∑' q : ℕ × ℕ × ℕ × ℕ, f₂ q.1 * f₃ q.2.1 * f₃ q.2.2.1 * f₃ q.2.2.2)
      = ∑' q : ℕ × (ℕ × ℕ × ℕ),
        f₂ q.1 * (f₃ q.2.1 * f₃ q.2.2.1 * f₃ q.2.2.2) :=
    tsum_congr (fun q => by ring)
  have e5 : (∑' q : ℕ × ℕ × ℕ, f₃ q.1 * f₃ q.2.1 * f₃ q.2.2)
      = ∑' q : ℕ × (ℕ × ℕ), f₃ q.1 * (f₃ q.2.1 * f₃ q.2.2) :=
    tsum_congr (fun q => by ring)
  rw [e1, tsum_mul_prod f₁ (fun q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
        f₂ q.1 * f₂ q.2.1 * f₂ q.2.2.1 * f₃ q.2.2.2.1 * f₃ q.2.2.2.2.1 * f₃ q.2.2.2.2.2)]
  rw [e2, tsum_mul_prod f₂ (fun q : ℕ × ℕ × ℕ × ℕ × ℕ =>
        f₂ q.1 * f₂ q.2.1 * f₃ q.2.2.1 * f₃ q.2.2.2.1 * f₃ q.2.2.2.2)]
  rw [e3, tsum_mul_prod f₂ (fun q : ℕ × ℕ × ℕ × ℕ =>
        f₂ q.1 * f₃ q.2.1 * f₃ q.2.2.1 * f₃ q.2.2.2)]
  rw [e4, tsum_mul_prod f₂ (fun q : ℕ × ℕ × ℕ => f₃ q.1 * f₃ q.2.1 * f₃ q.2.2)]
  rw [e5, tsum_mul_prod f₃ (fun q : ℕ × ℕ => f₃ q.1 * f₃ q.2)]
  rw [tsum_mul_prod f₃ f₃]

/-- The gcd-decomposition map `(r,s,t) ↦ (h,u,v,w,R,S,T)` recovering the seven-variable
gcd/lcm structure: `h = gcd(r,s,t)`, `u,v,w` the pairwise extra-gcd parts, `R,S,T` the
coprime remainders. -/
noncomputable def decomp (r s t : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let h := Nat.gcd r (Nat.gcd s t)
  let u := Nat.gcd r s / h
  let v := Nat.gcd r t / h
  let w := Nat.gcd s t / h
  (h, u, v, w, r / (h * u * v), s / (h * u * w), t / (h * v * w))

/-- **The seven-variable gcd/lcm decomposition** (paper §6.2, the `7 → 3` injection).
For positive `(r,s,t)`, the components `(h,u,v,w,R,S,T) = decomp r s t` satisfy the
multiplicative identities `r = huvR`, `s = huwS`, `t = hvwT`, are all positive, and
recombine to the lcm: `h·u·v·w·R·S·T = lcm r (lcm s t)`.

This is the prime-by-prime/factorization identity at the heart of the bound, proved by
comparing `p`-adic valuations (`min`/`max` of exponents) via `Nat.eq_of_factorization_eq`. -/
lemma decomp_spec {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    let d := decomp r s t
    1 ≤ d.1 ∧ 1 ≤ d.2.1 ∧ 1 ≤ d.2.2.1 ∧ 1 ≤ d.2.2.2.1 ∧
      1 ≤ d.2.2.2.2.1 ∧ 1 ≤ d.2.2.2.2.2.1 ∧ 1 ≤ d.2.2.2.2.2.2 ∧
      r = d.1 * d.2.1 * d.2.2.1 * d.2.2.2.2.1 ∧
      s = d.1 * d.2.1 * d.2.2.2.1 * d.2.2.2.2.2.1 ∧
      t = d.1 * d.2.2.1 * d.2.2.2.1 * d.2.2.2.2.2.2 ∧
      d.1 * d.2.1 * d.2.2.1 * d.2.2.2.1 * d.2.2.2.2.1 * d.2.2.2.2.2.1 * d.2.2.2.2.2.2
        = Nat.lcm r (Nat.lcm s t) := by
  simp only [decomp]
  have hr0 : r ≠ 0 := by omega
  have hs0 : s ≠ 0 := by omega
  have ht0 : t ≠ 0 := by omega
  have hgw0 : Nat.gcd s t ≠ 0 := by simp only [ne_eq, Nat.gcd_eq_zero_iff]; omega
  have hgu0 : Nat.gcd r s ≠ 0 := by simp only [ne_eq, Nat.gcd_eq_zero_iff]; omega
  have hgv0 : Nat.gcd r t ≠ 0 := by simp only [ne_eq, Nat.gcd_eq_zero_iff]; omega
  set h := Nat.gcd r (Nat.gcd s t) with hh_def
  have hh0 : h ≠ 0 := by rw [hh_def]; simp only [ne_eq, Nat.gcd_eq_zero_iff]; omega
  have hdh_r : h ∣ r := Nat.gcd_dvd_left _ _
  have hdh_gst : h ∣ Nat.gcd s t := Nat.gcd_dvd_right _ _
  have hdh_s : h ∣ s := hdh_gst.trans (Nat.gcd_dvd_left _ _)
  have hdh_t : h ∣ t := hdh_gst.trans (Nat.gcd_dvd_right _ _)
  have hdh_gu : h ∣ Nat.gcd r s := Nat.dvd_gcd hdh_r hdh_s
  have hdh_gv : h ∣ Nat.gcd r t := Nat.dvd_gcd hdh_r hdh_t
  set u := Nat.gcd r s / h with hu_def
  set v := Nat.gcd r t / h with hv_def
  set w := Nat.gcd s t / h with hw_def
  have hu0 : u ≠ 0 := by
    rw [hu_def]
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hgu0) hdh_gu)
      (Nat.pos_of_ne_zero hh0)).ne'
  have hv0 : v ≠ 0 := by
    rw [hv_def]
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hgv0) hdh_gv)
      (Nat.pos_of_ne_zero hh0)).ne'
  have hw0 : w ≠ 0 := by
    rw [hw_def]
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hgw0) hdh_gst)
      (Nat.pos_of_ne_zero hh0)).ne'
  -- per-prime factorizations
  have hfh : ∀ p, h.factorization p
      = min (r.factorization p) (min (s.factorization p) (t.factorization p)) := by
    intro p
    rw [hh_def, Nat.factorization_gcd hr0 hgw0, Finsupp.inf_apply,
      Nat.factorization_gcd hs0 ht0, Finsupp.inf_apply]
  have hfu : ∀ p, u.factorization p = (Nat.gcd r s).factorization p - h.factorization p := by
    intro p; rw [hu_def, Nat.factorization_div hdh_gu, Finsupp.tsub_apply]
  have hfv : ∀ p, v.factorization p = (Nat.gcd r t).factorization p - h.factorization p := by
    intro p; rw [hv_def, Nat.factorization_div hdh_gv, Finsupp.tsub_apply]
  have hfw : ∀ p, w.factorization p = (Nat.gcd s t).factorization p - h.factorization p := by
    intro p; rw [hw_def, Nat.factorization_div hdh_gst, Finsupp.tsub_apply]
  have hfgu : ∀ p, (Nat.gcd r s).factorization p
      = min (r.factorization p) (s.factorization p) := by
    intro p; rw [Nat.factorization_gcd hr0 hs0, Finsupp.inf_apply]
  have hfgv : ∀ p, (Nat.gcd r t).factorization p
      = min (r.factorization p) (t.factorization p) := by
    intro p; rw [Nat.factorization_gcd hr0 ht0, Finsupp.inf_apply]
  have hfgw : ∀ p, (Nat.gcd s t).factorization p
      = min (s.factorization p) (t.factorization p) := by
    intro p; rw [Nat.factorization_gcd hs0 ht0, Finsupp.inf_apply]
  -- the three key divisibilities
  have key_huv : h * u * v ∣ r := by
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero (mul_ne_zero hh0 hu0) hv0) hr0, Finsupp.le_def]
    intro p
    rw [Nat.factorization_mul (mul_ne_zero hh0 hu0) hv0,
      Nat.factorization_mul hh0 hu0, Finsupp.add_apply, Finsupp.add_apply,
      hfu p, hfv p, hfh p, hfgu p, hfgv p]
    omega
  have key_huw : h * u * w ∣ s := by
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero (mul_ne_zero hh0 hu0) hw0) hs0, Finsupp.le_def]
    intro p
    rw [Nat.factorization_mul (mul_ne_zero hh0 hu0) hw0,
      Nat.factorization_mul hh0 hu0, Finsupp.add_apply, Finsupp.add_apply,
      hfu p, hfw p, hfh p, hfgu p, hfgw p]
    omega
  have key_hvw : h * v * w ∣ t := by
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero (mul_ne_zero hh0 hv0) hw0) ht0, Finsupp.le_def]
    intro p
    rw [Nat.factorization_mul (mul_ne_zero hh0 hv0) hw0,
      Nat.factorization_mul hh0 hv0, Finsupp.add_apply, Finsupp.add_apply,
      hfv p, hfw p, hfh p, hfgv p, hfgw p]
    omega
  set R := r / (h * u * v) with hR_def
  set S := s / (h * u * w) with hS_def
  set T := t / (h * v * w) with hT_def
  have hR0 : R ≠ 0 := by
    rw [hR_def]
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) key_huv)
      (Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero hh0 hu0) hv0))).ne'
  have hS0 : S ≠ 0 := by
    rw [hS_def]
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) key_huw)
      (Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero hh0 hu0) hw0))).ne'
  have hT0 : T ≠ 0 := by
    rw [hT_def]
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) key_hvw)
      (Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero hh0 hv0) hw0))).ne'
  -- identities
  have hrid : r = h * u * v * R := by rw [hR_def, Nat.mul_div_cancel' key_huv]
  have hsid : s = h * u * w * S := by rw [hS_def, Nat.mul_div_cancel' key_huw]
  have htid : t = h * v * w * T := by rw [hT_def, Nat.mul_div_cancel' key_hvw]
  -- factorizations of R, S, T
  have hfR : ∀ p, R.factorization p
      = r.factorization p - (h.factorization p + u.factorization p + v.factorization p) := by
    intro p
    rw [hR_def, Nat.factorization_div key_huv, Finsupp.tsub_apply,
      Nat.factorization_mul (mul_ne_zero hh0 hu0) hv0, Nat.factorization_mul hh0 hu0,
      Finsupp.add_apply, Finsupp.add_apply]
  have hfS : ∀ p, S.factorization p
      = s.factorization p - (h.factorization p + u.factorization p + w.factorization p) := by
    intro p
    rw [hS_def, Nat.factorization_div key_huw, Finsupp.tsub_apply,
      Nat.factorization_mul (mul_ne_zero hh0 hu0) hw0, Nat.factorization_mul hh0 hu0,
      Finsupp.add_apply, Finsupp.add_apply]
  have hfT : ∀ p, T.factorization p
      = t.factorization p - (h.factorization p + v.factorization p + w.factorization p) := by
    intro p
    rw [hT_def, Nat.factorization_div key_hvw, Finsupp.tsub_apply,
      Nat.factorization_mul (mul_ne_zero hh0 hv0) hw0, Nat.factorization_mul hh0 hv0,
      Finsupp.add_apply, Finsupp.add_apply]
  -- the lcm identity
  have hlcm : h * u * v * w * R * S * T = Nat.lcm r (Nat.lcm s t) := by
    apply Nat.eq_of_factorization_eq
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        hh0 hu0) hv0) hw0) hR0) hS0) hT0)
      (by simp only [ne_eq, Nat.lcm_eq_zero_iff]; omega)
    intro p
    rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        hh0 hu0) hv0) hw0) hR0) hS0) hT0,
      Nat.factorization_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        hh0 hu0) hv0) hw0) hR0) hS0,
      Nat.factorization_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero
        hh0 hu0) hv0) hw0) hR0,
      Nat.factorization_mul (mul_ne_zero (mul_ne_zero hh0 hu0) hv0) hw0,
      Nat.factorization_mul (mul_ne_zero hh0 hu0) hv0,
      Nat.factorization_mul hh0 hu0]
    simp only [Finsupp.add_apply]
    rw [hfR p, hfS p, hfT p, hfu p, hfv p, hfw p, hfh p, hfgu p, hfgv p, hfgw p,
      Nat.factorization_lcm hr0 (by simp only [ne_eq, Nat.lcm_eq_zero_iff]; omega),
      Finsupp.sup_apply, Nat.factorization_lcm hs0 ht0, Finsupp.sup_apply]
    omega
  -- positivity in the final shape
  refine ⟨Nat.one_le_iff_ne_zero.mpr hh0, Nat.one_le_iff_ne_zero.mpr hu0,
    Nat.one_le_iff_ne_zero.mpr hv0, Nat.one_le_iff_ne_zero.mpr hw0,
    Nat.one_le_iff_ne_zero.mpr hR0, Nat.one_le_iff_ne_zero.mpr hS0,
    Nat.one_le_iff_ne_zero.mpr hT0, hrid, hsid, htid, hlcm⟩

/-- The pointwise power-saving estimate, given the seven-variable decomposition data. -/
lemma decomp_pointwise {e r s t h u v w R S T : ℕ}
    (he : 1 ≤ e) (hre : e ≤ r) (hse : e ≤ s) (hte : e ≤ t)
    (hh : 1 ≤ h) (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hT : 1 ≤ T)
    (hrid : r = h * u * v * R) (hsid : s = h * u * w * S) (htid : t = h * v * w * T)
    (hlcm : h * u * v * w * R * S * T = Nat.lcm r (Nat.lcm s t)) :
    (1 : ℝ) / ((r * s * t * Nat.lcm r (Nat.lcm s t) : ℕ) : ℝ)
      ≤ (e : ℝ) ^ (-(5 / 2 : ℝ)) *
          ((h : ℝ) ^ (-(3 / 2 : ℝ)) * (u : ℝ) ^ (-(4 / 3 : ℝ)) * (v : ℝ) ^ (-(4 / 3 : ℝ))
            * (w : ℝ) ^ (-(4 / 3 : ℝ)) * (R : ℝ) ^ (-(7 / 6 : ℝ)) * (S : ℝ) ^ (-(7 / 6 : ℝ))
            * (T : ℝ) ^ (-(7 / 6 : ℝ))) := by
  -- real positivity facts
  have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hvR : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hwR : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hRR : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hSR : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hTR : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have he0 : (0 : ℝ) < (e : ℝ) := by linarith
  have hh0 : (0 : ℝ) < (h : ℝ) := by linarith
  have hu0 : (0 : ℝ) < (u : ℝ) := by linarith
  have hv0 : (0 : ℝ) < (v : ℝ) := by linarith
  have hw0 : (0 : ℝ) < (w : ℝ) := by linarith
  have hR0 : (0 : ℝ) < (R : ℝ) := by linarith
  have hS0 : (0 : ℝ) < (S : ℝ) := by linarith
  have hT0 : (0 : ℝ) < (T : ℝ) := by linarith
  -- the lcm is positive
  have hLpos : 0 < Nat.lcm r (Nat.lcm s t) :=
    Nat.pos_of_ne_zero (by simp only [ne_eq, Nat.lcm_eq_zero_iff]; omega)
  have hL0 : (0 : ℝ) < (Nat.lcm r (Nat.lcm s t) : ℝ) := by exact_mod_cast hLpos
  -- `r*s*t = Q := h^3 u^2 v^2 w^2 R S T`
  set Q : ℝ := (h : ℝ) ^ 3 * (u : ℝ) ^ 2 * (v : ℝ) ^ 2 * (w : ℝ) ^ 2 * R * S * T with hQdef
  have hrstQ : (r : ℝ) * s * t = Q := by
    have : (r : ℝ) = (h : ℝ) * u * v * R := by exact_mod_cast hrid
    have hs' : (s : ℝ) = (h : ℝ) * u * w * S := by exact_mod_cast hsid
    have ht' : (t : ℝ) = (h : ℝ) * v * w * T := by exact_mod_cast htid
    rw [this, hs', ht', hQdef]; ring
  -- `e^3 ≤ r*s*t = Q`
  have hrste3 : (e : ℝ) ^ 3 ≤ Q := by
    rw [← hrstQ]
    have : (e : ℝ) ^ 3 = (e : ℝ) * e * e := by ring
    rw [this]
    have h1 : (e : ℝ) * e ≤ (r : ℝ) * s := by
      apply mul_le_mul (by exact_mod_cast hre) (by exact_mod_cast hse) he0.le
      linarith [(by exact_mod_cast hre : (e:ℝ) ≤ r)]
    apply mul_le_mul h1 (by exact_mod_cast hte) he0.le
    nlinarith [(by exact_mod_cast hre : (e:ℝ) ≤ r), (by exact_mod_cast hse : (e:ℝ) ≤ s)]
  -- `G := h^4 u^3 v^3 w^3 R^2 S^2 T^2 ≤ r*s*t*lcm`
  set G : ℝ := (h : ℝ) ^ 4 * (u : ℝ) ^ 3 * (v : ℝ) ^ 3 * (w : ℝ) ^ 3
      * (R : ℝ) ^ 2 * (S : ℝ) ^ 2 * (T : ℝ) ^ 2 with hGdef
  have hLeq : (Nat.lcm r (Nat.lcm s t) : ℝ)
      = (h : ℝ) * u * v * w * R * S * T := by
    have : ((h * u * v * w * R * S * T : ℕ) : ℝ) = (Nat.lcm r (Nat.lcm s t) : ℝ) := by
      exact_mod_cast hlcm
    rw [← this]; push_cast; ring
  have hGle : G ≤ (r : ℝ) * s * t * (Nat.lcm r (Nat.lcm s t) : ℝ) := by
    rw [hrstQ, hLeq, hGdef, hQdef]; apply le_of_eq; ring
  -- `B := e^{5/2}·P_pos`, the denominator we compare against; `B ≤ G`
  set Ppos : ℝ := (h : ℝ) ^ (3 / 2 : ℝ) * (u : ℝ) ^ (4 / 3 : ℝ) * (v : ℝ) ^ (4 / 3 : ℝ)
      * (w : ℝ) ^ (4 / 3 : ℝ) * (R : ℝ) ^ (7 / 6 : ℝ) * (S : ℝ) ^ (7 / 6 : ℝ)
      * (T : ℝ) ^ (7 / 6 : ℝ) with hPposdef
  set B : ℝ := (e : ℝ) ^ (5 / 2 : ℝ) * Ppos with hBdef
  have hBpos : 0 < B := by
    rw [hBdef, hPposdef]; positivity
  -- `M := e^15 h^9 u^8 v^8 w^8 R^7 S^7 T^7` (all natural powers), and `B = M^{1/6}`
  set M : ℝ := (e : ℝ) ^ 15 * (h : ℝ) ^ 9 * (u : ℝ) ^ 8 * (v : ℝ) ^ 8 * (w : ℝ) ^ 8
      * (R : ℝ) ^ 7 * (S : ℝ) ^ 7 * (T : ℝ) ^ 7 with hMdef
  have hsixth : ∀ (x : ℝ) (k : ℕ) (c : ℝ), 0 ≤ x → (k : ℝ) * (1 / 6) = c →
      (x ^ k) ^ (1 / 6 : ℝ) = x ^ c := by
    intro x k c hx hc
    rw [← Real.rpow_natCast x k, ← Real.rpow_mul hx, hc]
  have hBM : B = M ^ (1 / 6 : ℝ) := by
    rw [hMdef]
    rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    rw [hsixth _ 15 (5 / 2) he0.le (by norm_num), hsixth _ 9 (3 / 2) hh0.le (by norm_num),
        hsixth _ 8 (4 / 3) hu0.le (by norm_num), hsixth _ 8 (4 / 3) hv0.le (by norm_num),
        hsixth _ 8 (4 / 3) hw0.le (by norm_num), hsixth _ 7 (7 / 6) hR0.le (by norm_num),
        hsixth _ 7 (7 / 6) hS0.le (by norm_num), hsixth _ 7 (7 / 6) hT0.le (by norm_num)]
    rw [hBdef, hPposdef]; ring
  -- `M ≤ G^6`, hence `B = M^{1/6} ≤ (G^6)^{1/6} = G`
  have hMG : M ≤ G ^ 6 := by
    have hK : (0 : ℝ) ≤ (h : ℝ) ^ 9 * (u : ℝ) ^ 8 * (v : ℝ) ^ 8 * (w : ℝ) ^ 8
        * (R : ℝ) ^ 7 * (S : ℝ) ^ 7 * (T : ℝ) ^ 7 := by positivity
    have hMK : M = (e : ℝ) ^ 15 * ((h : ℝ) ^ 9 * (u : ℝ) ^ 8 * (v : ℝ) ^ 8 * (w : ℝ) ^ 8
        * (R : ℝ) ^ 7 * (S : ℝ) ^ 7 * (T : ℝ) ^ 7) := by rw [hMdef]; ring
    have hG6K : G ^ 6 = Q ^ 5 * ((h : ℝ) ^ 9 * (u : ℝ) ^ 8 * (v : ℝ) ^ 8 * (w : ℝ) ^ 8
        * (R : ℝ) ^ 7 * (S : ℝ) ^ 7 * (T : ℝ) ^ 7) := by rw [hGdef, hQdef]; ring
    rw [hMK, hG6K]
    refine mul_le_mul_of_nonneg_right ?_ hK
    calc (e : ℝ) ^ 15 = ((e : ℝ) ^ 3) ^ 5 := by ring
      _ ≤ Q ^ 5 := pow_le_pow_left₀ (by positivity) hrste3 5
  have hG0 : (0 : ℝ) ≤ G := by rw [hGdef]; positivity
  have hBG : B ≤ G := by
    rw [hBM]
    calc M ^ (1 / 6 : ℝ) ≤ (G ^ 6) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (by rw [hMdef]; positivity) hMG (by norm_num)
      _ = G := by rw [hsixth _ 6 (1 : ℝ) hG0 (by norm_num), Real.rpow_one]
  -- chain: `B ≤ G ≤ r*s*t*lcm`, so `1/(r*s*t*lcm) ≤ 1/B`
  have hBD : B ≤ (r : ℝ) * s * t * (Nat.lcm r (Nat.lcm s t) : ℝ) := le_trans hBG hGle
  have hDpos : (0 : ℝ) < (r : ℝ) * s * t * (Nat.lcm r (Nat.lcm s t) : ℝ) := by
    have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hs0 : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    positivity
  -- the target RHS equals `1/B`
  have hRHS : (e : ℝ) ^ (-(5 / 2 : ℝ)) *
      ((h : ℝ) ^ (-(3 / 2 : ℝ)) * (u : ℝ) ^ (-(4 / 3 : ℝ)) * (v : ℝ) ^ (-(4 / 3 : ℝ))
        * (w : ℝ) ^ (-(4 / 3 : ℝ)) * (R : ℝ) ^ (-(7 / 6 : ℝ)) * (S : ℝ) ^ (-(7 / 6 : ℝ))
        * (T : ℝ) ^ (-(7 / 6 : ℝ))) = 1 / B := by
    rw [hBdef, hPposdef]
    rw [Real.rpow_neg he0.le, Real.rpow_neg hh0.le, Real.rpow_neg hu0.le, Real.rpow_neg hv0.le,
        Real.rpow_neg hw0.le, Real.rpow_neg hR0.le, Real.rpow_neg hS0.le, Real.rpow_neg hT0.le]
    ring
  rw [hRHS]
  -- finally compare reciprocals
  have hcast : ((r * s * t * Nat.lcm r (Nat.lcm s t) : ℕ) : ℝ)
      = (r : ℝ) * s * t * (Nat.lcm r (Nat.lcm s t) : ℝ) := by push_cast; ring
  rw [hcast]
  exact one_div_le_one_div_of_le hBpos hBD

/-- `H_{A,E}` membership: a representation with cofactor `> E` and modulus `≤ A·N`.
The `1 ≤ d` ensures `N = F e d ≥ 1` (the degenerate `d = 0`, `N = 0` is excluded). -/
def Hset (A : ℝ) (E : ℕ) (N : ℕ) : Prop :=
  ∃ e d, E < e ∧ 1 ≤ d ∧ N = F e d ∧ (e * d : ℝ) ≤ A * N

end Represented
