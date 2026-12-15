import Erdos1054Divisors

/-
Source: linrock/math-proofs at 0917cd01090b52088aa82b09c8c84689047b8171,
erdos-1054/Proofs/OriginalNth1054.lean.
Changes for Lean4Human 4AE4: retain the official minimizer and zero-padded prefix bridge.
Add cutoff and minimizer lemmas for the cubic bound and the shifted target.

MIT License

Copyright (c) 2026 Linmiao Xu

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open Finset
open scoped BigOperators

namespace Erdos1054.OriginalNth

noncomputable def prefixSum (m k : ℕ) : ℕ :=
  ∑ i ∈ Finset.Iio k, Nat.nth (fun d => d ∈ m.divisors) i

def Witness (n m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ n = prefixSum m k

noncomputable def f (n : ℕ) : ℕ :=
  open scoped Classical in
  if h : ∃ m : ℕ, Witness n m then
    Nat.find h
  else 0

/-- Summing zero-padded list lookups is exactly summing its truncated prefix. -/
theorem sum_getD_eq_take_sum (l : List ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range k, l.getD i 0) = (l.take k).sum := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero,
        List.take_succ_cons, List.sum_cons]
      rw [ih]
      omega

/-- The official zero-padded `Nat.nth` sum equals the supported sorted-list
prefix for every modulus and every prefix length, even beyond the divisor
count. -/
theorem prefixSum_eq_sorted (m k : ℕ) :
    prefixSum m k = _root_.Represented.prefixSumDivisors m k := by
  classical
  let hfinite : {d : ℕ | d ∈ m.divisors}.Finite :=
    Set.finite_mem_finset m.divisors
  have hfinset : hfinite.toFinset = m.divisors := by
    ext d
    simp
  unfold prefixSum _root_.Represented.prefixSumDivisors
  rw [Nat.Iio_eq_range]
  simp_rw [Nat.nth_eq_getD_sort hfinite]
  rw [hfinset]
  exact sum_getD_eq_take_sum _ k

/-- Prefix lengths greater than the number of divisors contribute only zeros;
the canonical supported prefix is their minimum with the divisor count. -/
theorem sorted_prefix_min_card (m k : ℕ) :
    _root_.Represented.prefixSumDivisors m k =
      _root_.Represented.prefixSumDivisors m (min k m.divisors.card) := by
  unfold _root_.Represented.prefixSumDivisors
  have htake := List.take_eq_take_min (l := m.divisors.sort (· ≤ ·)) (i := k)
  simpa only [Finset.length_sort] using congrArg List.sum htake

/-- The modulus-zero official witness exists exactly at integer zero. -/
theorem witness_zero_modulus_iff (n : ℕ) : Witness n 0 ↔ n = 0 := by
  constructor
  · rintro ⟨k, _, hn⟩
    simpa [prefixSum, Nat.nth, Nat.divisors_zero] using hn
  · rintro rfl
    refine ⟨1, by omega, ?_⟩
    simp [prefixSum, Nat.nth, Nat.divisors_zero]

/-- A positive represented integer cannot use the official zero modulus. -/
theorem witness_modulus_pos {n m : ℕ} (hn : 0 < n)
    (h : Witness n m) : 0 < m := by
  by_contra hm
  have hmzero : m = 0 := by omega
  subst m
  have := (witness_zero_modulus_iff n).mp h
  omega

theorem prefixSum_eq_cutoff {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k) :
    ∃ d, d ∈ m.divisors ∧ prefixSum m k = _root_.Represented.Fdiv m d := by
  have hcard : 1 ≤ m.divisors.card := Finset.card_pos.mpr
    ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩
  rw [prefixSum_eq_sorted, sorted_prefix_min_card]
  exact _root_.Represented.prefixSumDivisors_eq_Fdiv m _
    (le_min hk hcard) (min_le_right _ _)

theorem witness_at_f_of_pos {n : ℕ} (h : 0 < f n) : Witness n (f n) := by
  classical
  by_cases hex : ∃ m, Witness n m
  · rw [f, dif_pos hex]
    exact Nat.find_spec hex
  · rw [f, dif_neg hex] at h
    exact (Nat.lt_irrefl 0 h).elim

theorem f_pos_le_of_witness {n m : ℕ} (hn : 0 < n) (hw : Witness n m) :
    0 < f n ∧ f n ≤ m := by
  classical
  have hex : ∃ m, Witness n m := ⟨m, hw⟩
  rw [f, dif_pos hex]
  exact ⟨witness_modulus_pos hn (Nat.find_spec hex), Nat.find_min' hex hw⟩

end Erdos1054.OriginalNth
