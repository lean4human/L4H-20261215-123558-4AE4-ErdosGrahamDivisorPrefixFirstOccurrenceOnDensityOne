import Erdos1054OriginalNth

/-
Source: linrock/math-proofs at 0917cd01090b52088aa82b09c8c84689047b8171,
erdos-1054/Proofs/SecondMoment1054.lean and Proofs/SmallRatioKovac1054.lean.
Changes for Lean4Human 4AE4: retain the second-moment estimate and the cubic count.
Derive membership in the cofactor counting set directly from the official minimizing witness.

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

open Finset Filter Asymptotics MeasureTheory
open scoped Topology BigOperators ENNReal

namespace Erdos1054.SecondMoment

noncomputable def U (E : ℕ) : ℝ≥0∞ :=
  ∑' t : ℕ × ℕ × ℕ,
    (if E < t.1 ∧ t.1 ≤ t.2.1 ∧ t.1 ≤ t.2.2 then
      ENNReal.ofReal
        (1 / ((t.2.1 * t.2.2 * Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) : ℕ) : ℝ))
    else 0)

theorem U_le_ennreal_max (E : ℕ) :
    U E ≤ ENNReal.ofReal (((max E 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))
      * (_root_.Represented.Sp (3 / 2) * _root_.Represented.Sp (4 / 3) * _root_.Represented.Sp (4 / 3) * _root_.Represented.Sp (4 / 3)
          * _root_.Represented.Sp (7 / 6) * _root_.Represented.Sp (7 / 6) * _root_.Represented.Sp (7 / 6)) := by
  classical
  set g₁ : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((n : ℝ) ^ (-(3 / 2 : ℝ))) with hg1
  set g₂ : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((n : ℝ) ^ (-(4 / 3 : ℝ))) with hg2
  set g₃ : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((n : ℝ) ^ (-(7 / 6 : ℝ))) with hg3
  have hS1 : (∑' n, g₁ n) = _root_.Represented.Sp (3 / 2) := rfl
  have hS2 : (∑' n, g₂ n) = _root_.Represented.Sp (4 / 3) := rfl
  have hS3 : (∑' n, g₃ n) = _root_.Represented.Sp (7 / 6) := rfl
  set b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℝ≥0∞ := fun d =>
    ENNReal.ofReal (((max E 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
      (g₁ d.1 * g₂ d.2.1 * g₂ d.2.2.1 * g₂ d.2.2.2.1 * g₃ d.2.2.2.2.1
        * g₃ d.2.2.2.2.2.1 * g₃ d.2.2.2.2.2.2) with hb
  set Sset : Set (ℕ × ℕ × ℕ) := {p | E < p.1 ∧ p.1 ≤ p.2.1 ∧ p.1 ≤ p.2.2} with hSset
  set fS : ℕ × ℕ × ℕ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (1 / ((p.2.1 * p.2.2 * Nat.lcm p.1 (Nat.lcm p.2.1 p.2.2) : ℕ) : ℝ))
    with hfS
  have hUeq : U E = ∑' p : Sset, fS p := by
    have h1 : U E = ∑' x : ℕ × ℕ × ℕ, Sset.indicator fS x := by
      rw [U]
      refine tsum_congr (fun p => ?_)
      rw [Set.indicator_apply]
      simp only [hSset, hfS, Set.mem_ofPred_eq]
    rw [h1]; exact (tsum_subtype Sset fS).symm
  set F : Sset → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := fun p => _root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2 with hF
  have hone : ∀ p : Sset, 1 ≤ p.1.1 ∧ 1 ≤ p.1.2.1 ∧ 1 ≤ p.1.2.2 := by
    rintro p
    have hp := p.2
    simp only [hSset, Set.mem_ofPred_eq] at hp
    omega
  have hFinj : Function.Injective F := by
    intro a c hac
    obtain ⟨har, has, hat⟩ := hone a
    obtain ⟨hcr, hcs, hct⟩ := hone c
    have spa := _root_.Represented.decomp_spec (r := a.1.1) (s := a.1.2.1) (t := a.1.2.2) har has hat
    have spc := _root_.Represented.decomp_spec (r := c.1.1) (s := c.1.2.1) (t := c.1.2.2) hcr hcs hct
    simp only at spa spc
    obtain ⟨_, _, _, _, _, _, _, hra, hsa, hta, _⟩ := spa
    obtain ⟨_, _, _, _, _, _, _, hrc, hsc, htc, _⟩ := spc
    simp only [hF] at hac
    apply Subtype.ext
    apply Prod.ext
    · rw [hra, hrc, hac]
    apply Prod.ext
    · rw [hsa, hsc, hac]
    · rw [hta, htc, hac]
  have hpt : ∀ p : Sset, fS p ≤ b (F p) := by
    rintro p
    have hp := p.2
    simp only [hSset, Set.mem_ofPred_eq] at hp
    obtain ⟨hpE, hps, hpt'⟩ := hp
    have hpe1 : 1 ≤ p.1.1 := by omega
    have sp := _root_.Represented.decomp_spec (r := p.1.1) (s := p.1.2.1) (t := p.1.2.2)
      hpe1 (by omega) (by omega)
    simp only at sp
    obtain ⟨hh, hu, hv, hw, hRR, hSS, hTT, hrid, hsid, htid, hlcm⟩ := sp
    have hpw := _root_.Represented.decomp_pointwise (e := p.1.1) (r := p.1.1) (s := p.1.2.1) (t := p.1.2.2)
      (h := (_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).1)
      (u := (_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.1)
      (v := (_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.2.1)
      (w := (_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.2.2.1)
      (R := (_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.2.2.2.1)
      (S := (_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.2.2.2.2.1)
      (T := (_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.2.2.2.2.2)
      hpe1 le_rfl hps hpt' hh hu hv hw hRR hSS hTT hrid hsid htid hlcm
    have he0R : (0 : ℝ) < (p.1.1 : ℝ) := by exact_mod_cast hpe1
    have hE0R : (0 : ℝ) < ((max E 1 : ℕ) : ℝ) := by exact_mod_cast (le_max_right E 1)
    have hEe : ((max E 1 : ℕ) : ℝ) ≤ (p.1.1 : ℝ) := by exact_mod_cast (max_le hpE.le hpe1)
    have hLpos : 0 < Nat.lcm p.1.1 (Nat.lcm p.1.2.1 p.1.2.2) :=
      Nat.pos_of_ne_zero (by
        simp only [ne_eq, Nat.lcm_eq_zero_iff]
        push Not
        omega)
    have hsplit : (1 : ℝ) / ((p.1.2.1 * p.1.2.2 * Nat.lcm p.1.1 (Nat.lcm p.1.2.1 p.1.2.2) : ℕ) : ℝ)
        = (p.1.1 : ℝ) * ((1 : ℝ)
            / ((p.1.1 * p.1.2.1 * p.1.2.2 * Nat.lcm p.1.1 (Nat.lcm p.1.2.1 p.1.2.2) : ℕ) : ℝ)) := by
      have h1 : (0:ℝ) < (p.1.2.1 : ℝ) := by exact_mod_cast (by omega : 0 < p.1.2.1)
      have h2 : (0:ℝ) < (p.1.2.2 : ℝ) := by exact_mod_cast (by omega : 0 < p.1.2.2)
      have h3 : (0:ℝ) < ((Nat.lcm p.1.1 (Nat.lcm p.1.2.1 p.1.2.2) : ℕ) : ℝ) := by
        exact_mod_cast hLpos
      push_cast
      rw [mul_one_div, eq_comm,
        div_eq_div_iff (mul_pos (mul_pos (mul_pos he0R h1) h2) h3).ne'
          (mul_pos (mul_pos h1 h2) h3).ne']
      ring
    have hexp : (p.1.1 : ℝ) * (p.1.1 : ℝ) ^ (-(5 / 2 : ℝ)) = (p.1.1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      nth_rewrite 1 [show (p.1.1 : ℝ) = (p.1.1 : ℝ) ^ (1 : ℝ) from (Real.rpow_one _).symm]
      rw [← Real.rpow_add he0R]
      norm_num
    have hmono : (p.1.1 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ((max E 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hE0R hEe (by norm_num)
    have hreal : (1 : ℝ) / ((p.1.2.1 * p.1.2.2 * Nat.lcm p.1.1 (Nat.lcm p.1.2.1 p.1.2.2) : ℕ) : ℝ)
        ≤ ((max E 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
            (((_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).1 : ℝ) ^ (-(3 / 2 : ℝ))
              * ((_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.1 : ℝ) ^ (-(4 / 3 : ℝ))
              * ((_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.2.1 : ℝ) ^ (-(4 / 3 : ℝ))
              * ((_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.2.2.1 : ℝ) ^ (-(4 / 3 : ℝ))
              * ((_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.2.2.2.1 : ℝ) ^ (-(7 / 6 : ℝ))
              * ((_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.2.2.2.2.1 : ℝ) ^ (-(7 / 6 : ℝ))
              * ((_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.2.2.2.2.2 : ℝ) ^ (-(7 / 6 : ℝ))) := by
      set prod7 : ℝ := ((_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).1 : ℝ) ^ (-(3 / 2 : ℝ))
          * ((_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.1 : ℝ) ^ (-(4 / 3 : ℝ))
          * ((_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.2.1 : ℝ) ^ (-(4 / 3 : ℝ))
          * ((_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.2.2.1 : ℝ) ^ (-(4 / 3 : ℝ))
          * ((_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.2.2.2.1 : ℝ) ^ (-(7 / 6 : ℝ))
          * ((_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.2.2.2.2.1 : ℝ) ^ (-(7 / 6 : ℝ))
          * ((_root_.Represented.decomp p.1.1 p.1.2.1 p.1.2.2).2.2.2.2.2.2 : ℝ) ^ (-(7 / 6 : ℝ)) with hprod7
      have hprod70 : 0 ≤ prod7 := by
        rw [hprod7]
        positivity
      calc (1 : ℝ) / ((p.1.2.1 * p.1.2.2 * Nat.lcm p.1.1 (Nat.lcm p.1.2.1 p.1.2.2) : ℕ) : ℝ)
          = (p.1.1 : ℝ) * ((1 : ℝ)
              / ((p.1.1 * p.1.2.1 * p.1.2.2 * Nat.lcm p.1.1 (Nat.lcm p.1.2.1 p.1.2.2) : ℕ) : ℝ)) :=
            hsplit
        _ ≤ (p.1.1 : ℝ) * ((p.1.1 : ℝ) ^ (-(5 / 2 : ℝ)) * prod7) := by
            apply mul_le_mul_of_nonneg_left _ he0R.le
            rw [hprod7]
            exact hpw
        _ = (p.1.1 : ℝ) ^ (-(3 / 2 : ℝ)) * prod7 := by
            rw [← mul_assoc, hexp]
        _ ≤ ((max E 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * prod7 :=
            mul_le_mul_of_nonneg_right hmono hprod70
    simp only [hfS, hF, hb, hg1, hg2, hg3]
    refine le_trans (ENNReal.ofReal_le_ofReal hreal) (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity)]
  rw [hUeq]
  calc (∑' p : Sset, fS p) ≤ ∑' p : Sset, b (F p) := ENNReal.tsum_le_tsum hpt
    _ ≤ ∑' d, b d := ENNReal.tsum_comp_le_tsum_of_injective hFinj b
    _ = ENNReal.ofReal (((max E 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
          (∑' d : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ,
            g₁ d.1 * g₂ d.2.1 * g₂ d.2.2.1 * g₂ d.2.2.2.1 * g₃ d.2.2.2.2.1
              * g₃ d.2.2.2.2.2.1 * g₃ d.2.2.2.2.2.2) := by
          simp only [hb]; rw [← ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (((max E 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))
          * (_root_.Represented.Sp (3 / 2) * _root_.Represented.Sp (4 / 3) * _root_.Represented.Sp (4 / 3) * _root_.Represented.Sp (4 / 3)
              * _root_.Represented.Sp (7 / 6) * _root_.Represented.Sp (7 / 6) * _root_.Represented.Sp (7 / 6)) := by
          rw [_root_.Represented.tsum7 g₁ g₂ g₃, hS1, hS2, hS3]; ring


theorem U_lt_top_all (E : ℕ) : U E < ⊤ := by
  refine lt_of_le_of_lt (U_le_ennreal_max E) ?_
  rw [lt_top_iff_ne_top]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_) ?_) ?_) ?_) ?_
  all_goals exact _root_.Represented.Sp_ne_top (by norm_num)

lemma sum_sq_eq_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ r ∈ s, a r) ^ 2 = ∑ p ∈ s ×ˢ s, a p.1 * a p.2 := by
  simp only [Finset.sum_product]
  rw [sq, Finset.sum_mul_sum]

theorem moment2_le_all (E Z : ℕ) :
    (∑ p ∈ (Finset.range (Z + 1) ×ˢ Finset.range (Z + 1)).filter
        (fun p => p.2 ∣ p.1 ∧ E < p.2), (_root_.Represented.g p.2 p.1) ^ 2)
      ≤ (Z : ℝ) * (U E).toReal := by
  classical
  set ind : ℕ → ℕ → ℝ := fun r n => if r ∣ n ∧ 1 ≤ n then (1 : ℝ) / r else 0 with hind
  set inde : ℕ → ℕ → ℝ := fun e r => if e ≤ r then (1 : ℝ) else 0 with hinde
  set indd : ℕ → ℕ → ℝ := fun e n => if e ∣ n ∧ 1 ≤ n then (1 : ℝ) else 0 with hindd
  have hg : ∀ e : ℕ, ∀ n ∈ Finset.range (Z + 1), 1 ≤ n →
      _root_.Represented.g e n = ∑ r ∈ Finset.range (Z + 1), inde e r * ind r n := by
    intro e n hn hn1
    rw [Finset.mem_range] at hn
    rw [_root_.Represented.g]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (Z + 1)) (fun r => e ≤ r ∧ r ∣ n ∧ 1 ≤ n)]
    have hz : ∑ r ∈ (Finset.range (Z + 1)).filter
        (fun r => ¬(e ≤ r ∧ r ∣ n ∧ 1 ≤ n)), inde e r * ind r n = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      rw [Finset.mem_filter] at hr
      simp only [hinde, hind]
      by_cases h1 : e ≤ r
      · by_cases h2 : r ∣ n ∧ 1 ≤ n
        · exact absurd ⟨h1, h2.1, h2.2⟩ hr.2
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    rw [hz, add_zero]
    have hmatch : (Finset.range (Z + 1)).filter (fun r => e ≤ r ∧ r ∣ n ∧ 1 ≤ n)
        = n.divisors.filter (e ≤ ·) := by
      ext r
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_range]
      constructor
      · rintro ⟨_, her, hdvd, _⟩
        exact ⟨⟨hdvd, by omega⟩, her⟩
      · rintro ⟨⟨hdvd, hn0⟩, her⟩
        exact ⟨lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdvd) hn, her, hdvd, by omega⟩
    rw [hmatch]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_filter, Nat.mem_divisors] at hr
    simp only [hinde, hind]
    rw [if_pos hr.2, if_pos ⟨hr.1.1, by omega⟩, one_mul]
  set R2 := Finset.range (Z + 1) ×ˢ Finset.range (Z + 1) with hR2
  set R3 := Finset.range (Z + 1) ×ˢ Finset.range (Z + 1) ×ˢ Finset.range (Z + 1) with hR3
  have hswap : (∑ p ∈ R2.filter (fun p => p.2 ∣ p.1 ∧ E < p.2), (_root_.Represented.g p.2 p.1) ^ 2)
      ≤ ∑ q ∈ R3, ∑ n ∈ Finset.range (Z + 1),
          (if E < q.1 then (1:ℝ) else 0) * indd q.1 n
            * (inde q.1 q.2.1 * ind q.2.1 n) * (inde q.1 q.2.2 * ind q.2.2 n) := by
    have hpair : ∀ p ∈ R2, (if p.2 ∣ p.1 ∧ E < p.2 then (_root_.Represented.g p.2 p.1) ^ 2 else 0)
        = ∑ rs ∈ Finset.range (Z + 1) ×ˢ Finset.range (Z + 1),
            (if E < p.2 then (1:ℝ) else 0) * indd p.2 p.1
              * (inde p.2 rs.1 * ind rs.1 p.1) * (inde p.2 rs.2 * ind rs.2 p.1) := by
      intro p hp
      rw [hR2, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      by_cases hc : p.2 ∣ p.1 ∧ E < p.2
      · rw [if_pos hc]
        by_cases hn1 : 1 ≤ p.1
        · have hgp := hg p.2 p.1 (Finset.mem_range.mpr hp.1) hn1
          rw [hgp, sum_sq_eq_prod]
          apply Finset.sum_congr rfl
          intro rs _
          rw [if_pos hc.2]
          simp only [hindd]
          rw [if_pos ⟨hc.1, hn1⟩]
          ring
        · have hp10 : p.1 = 0 := by omega
          have hgz : _root_.Represented.g p.2 p.1 = 0 := by
            rw [hp10, _root_.Represented.g]
            simp
          rw [hgz]
          rw [show (0:ℝ) ^ 2 = 0 by ring]
          symm
          apply Finset.sum_eq_zero
          intro rs _
          simp only [hindd]
          rw [hp10, if_neg (by omega : ¬(p.2 ∣ 0 ∧ 1 ≤ 0))]
          ring
      · rw [if_neg hc]
        symm
        apply Finset.sum_eq_zero
        intro rs _
        rcases not_and_or.mp hc with hnd | hnE
        · have h0 : indd p.2 p.1 = 0 := by
            simp only [hindd]
            exact if_neg (fun h => hnd h.1)
          rw [h0]
          ring
        · have h0 : (if E < p.2 then (1:ℝ) else 0) = 0 := if_neg hnE
          rw [h0]
          ring
    refine le_of_eq ?_
    calc (∑ p ∈ R2.filter (fun p => p.2 ∣ p.1 ∧ E < p.2), (_root_.Represented.g p.2 p.1) ^ 2)
        = ∑ p ∈ R2, (if p.2 ∣ p.1 ∧ E < p.2 then (_root_.Represented.g p.2 p.1) ^ 2 else 0) :=
          Finset.sum_filter _ _
      _ = ∑ p ∈ R2, ∑ rs ∈ Finset.range (Z + 1) ×ˢ Finset.range (Z + 1),
            (if E < p.2 then (1:ℝ) else 0) * indd p.2 p.1
              * (inde p.2 rs.1 * ind rs.1 p.1) * (inde p.2 rs.2 * ind rs.2 p.1) :=
          Finset.sum_congr rfl hpair
      _ = ∑ n ∈ Finset.range (Z + 1), ∑ e ∈ Finset.range (Z + 1),
            ∑ rs ∈ Finset.range (Z + 1) ×ˢ Finset.range (Z + 1),
            (if E < e then (1:ℝ) else 0) * indd e n
              * (inde e rs.1 * ind rs.1 n) * (inde e rs.2 * ind rs.2 n) := by
          rw [hR2, Finset.sum_product]
      _ = ∑ e ∈ Finset.range (Z + 1), ∑ n ∈ Finset.range (Z + 1),
            ∑ rs ∈ Finset.range (Z + 1) ×ˢ Finset.range (Z + 1),
            (if E < e then (1:ℝ) else 0) * indd e n
              * (inde e rs.1 * ind rs.1 n) * (inde e rs.2 * ind rs.2 n) :=
          Finset.sum_comm
      _ = ∑ e ∈ Finset.range (Z + 1),
            ∑ rs ∈ Finset.range (Z + 1) ×ˢ Finset.range (Z + 1),
            ∑ n ∈ Finset.range (Z + 1),
            (if E < e then (1:ℝ) else 0) * indd e n
              * (inde e rs.1 * ind rs.1 n) * (inde e rs.2 * ind rs.2 n) := by
          apply Finset.sum_congr rfl
          intro e _
          exact Finset.sum_comm
      _ = ∑ q ∈ R3, ∑ n ∈ Finset.range (Z + 1),
            (if E < q.1 then (1:ℝ) else 0) * indd q.1 n
              * (inde q.1 q.2.1 * ind q.2.1 n) * (inde q.1 q.2.2 * ind q.2.2 n) := by
          rw [hR3, Finset.sum_product]
  refine le_trans hswap ?_
  have hpbound : ∀ q ∈ R3,
      (∑ n ∈ Finset.range (Z + 1),
          (if E < q.1 then (1:ℝ) else 0) * indd q.1 n
            * (inde q.1 q.2.1 * ind q.2.1 n) * (inde q.1 q.2.2 * ind q.2.2 n))
      ≤ (Z : ℝ) * (if E < q.1 ∧ q.1 ≤ q.2.1 ∧ q.1 ≤ q.2.2 then
          (1 : ℝ) / ((q.2.1 * q.2.2 * Nat.lcm q.1 (Nat.lcm q.2.1 q.2.2) : ℕ) : ℝ) else 0) := by
    rintro ⟨e, r, s⟩ _
    by_cases hc : E < e ∧ e ≤ r ∧ e ≤ s
    · have hterm : ∀ n, (if E < e then (1:ℝ) else 0) * indd e n
          * (inde e r * ind r n) * (inde e s * ind s n)
          = if Nat.lcm e (Nat.lcm r s) ∣ n ∧ 1 ≤ n then (1 : ℝ) / (r * s) else 0 := by
        intro n
        simp only [hind, hinde, hindd]
        rw [if_pos hc.1, if_pos hc.2.1, if_pos hc.2.2]
        by_cases hd : Nat.lcm e (Nat.lcm r s) ∣ n ∧ 1 ≤ n
        · have hd' := hd
          rw [Nat.lcm_dvd_iff, Nat.lcm_dvd_iff] at hd'
          rw [if_pos ⟨hd'.1.1, hd.2⟩, if_pos ⟨hd'.1.2.1, hd.2⟩, if_pos ⟨hd'.1.2.2, hd.2⟩,
            if_pos hd]
          ring
        · rw [if_neg hd]
          rw [Nat.lcm_dvd_iff, Nat.lcm_dvd_iff] at hd
          by_cases h1 : e ∣ n ∧ 1 ≤ n
          · by_cases h2 : r ∣ n ∧ 1 ≤ n
            · by_cases h3 : s ∣ n ∧ 1 ≤ n
              · exact absurd ⟨⟨h1.1, h2.1, h3.1⟩, h1.2⟩ hd
              · rw [if_pos h1, if_pos h2, if_neg h3]
                ring
            · rw [if_pos h1, if_neg h2]
              ring
          · rw [if_neg h1]
            ring
      rw [Finset.sum_congr rfl (fun n _ => hterm n)]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [if_pos hc]
      set L := Nat.lcm e (Nat.lcm r s) with hL
      have hcount : ((Finset.range (Z + 1)).filter (fun n => L ∣ n ∧ 1 ≤ n)).card ≤ Z / L := by
        rw [← Nat.card_multiples' Z L]
        apply Finset.card_le_card
        intro n hn
        rw [Finset.mem_filter] at hn ⊢
        obtain ⟨hr', hd', h1'⟩ := hn
        exact ⟨hr', by omega, hd'⟩
      have hcountR : (((Finset.range (Z + 1)).filter (fun n => L ∣ n ∧ 1 ≤ n)).card : ℝ)
          ≤ (Z : ℝ) / (L : ℝ) := by
        have h1 : (((Finset.range (Z + 1)).filter (fun n => L ∣ n ∧ 1 ≤ n)).card : ℝ)
            ≤ ((Z / L : ℕ) : ℝ) := by exact_mod_cast hcount
        exact h1.trans Nat.cast_div_le
      refine le_trans (mul_le_mul_of_nonneg_right hcountR (by positivity)) (le_of_eq ?_)
      push_cast
      ring
    · rw [if_neg hc, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero (fun n _ => ?_))
      rcases not_and_or.mp hc with hnE | hnrs
      · have h0 : (if E < e then (1:ℝ) else 0) = 0 := if_neg hnE
        rw [h0]
        ring
      · rcases not_and_or.mp hnrs with hnr | hns
        · have h0 : inde e r = 0 := by
            simp only [hinde]
            exact if_neg hnr
          rw [h0]
          ring
        · have h0 : inde e s = 0 := by
            simp only [hinde]
            exact if_neg hns
          rw [h0]
          ring
  calc ∑ q ∈ R3, ∑ n ∈ Finset.range (Z + 1),
        (if E < q.1 then (1:ℝ) else 0) * indd q.1 n
          * (inde q.1 q.2.1 * ind q.2.1 n) * (inde q.1 q.2.2 * ind q.2.2 n)
      ≤ ∑ q ∈ R3, (Z : ℝ) * (if E < q.1 ∧ q.1 ≤ q.2.1 ∧ q.1 ≤ q.2.2 then
          (1 : ℝ) / ((q.2.1 * q.2.2 * Nat.lcm q.1 (Nat.lcm q.2.1 q.2.2) : ℕ) : ℝ) else 0) :=
        Finset.sum_le_sum hpbound
    _ = (Z : ℝ) * ∑ q ∈ R3, (if E < q.1 ∧ q.1 ≤ q.2.1 ∧ q.1 ≤ q.2.2 then
          (1 : ℝ) / ((q.2.1 * q.2.2 * Nat.lcm q.1 (Nat.lcm q.2.1 q.2.2) : ℕ) : ℝ) else 0) := by
        rw [Finset.mul_sum]
    _ ≤ (Z : ℝ) * (U E).toReal := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg (fun q _ => by positivity))]
        refine ENNReal.toReal_mono (U_lt_top_all E).ne ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity)]
        calc ∑ q ∈ R3, ENNReal.ofReal (if E < q.1 ∧ q.1 ≤ q.2.1 ∧ q.1 ≤ q.2.2 then
                (1 : ℝ) / ((q.2.1 * q.2.2 * Nat.lcm q.1 (Nat.lcm q.2.1 q.2.2) : ℕ) : ℝ) else 0)
            = ∑ q ∈ R3, (if E < q.1 ∧ q.1 ≤ q.2.1 ∧ q.1 ≤ q.2.2 then ENNReal.ofReal
                ((1 : ℝ) / ((q.2.1 * q.2.2 * Nat.lcm q.1 (Nat.lcm q.2.1 q.2.2) : ℕ) : ℝ))
                else 0) :=
              Finset.sum_congr rfl (fun q _ => by rw [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero])
          _ ≤ U E := by
              rw [U]
              exact ENNReal.sum_le_tsum R3

theorem large_e_bound_U_all (A : ℝ) (hA0 : 0 < A) (E X : ℕ) :
    (_root_.Represented.countUpTo (_root_.Represented.Hset A E) X : ℝ) ≤
      A ^ 3 * (U E).toReal * X := by
  classical
  set M := ⌊A * (X : ℝ)⌋₊ with hMdef
  set pairs := (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
    (fun p => p.2 ∣ p.1 ∧ E < p.2 ∧ (1 : ℝ) / A ≤ _root_.Represented.g p.2 p.1) with hpairs
  have hstep1 : (_root_.Represented.countUpTo (_root_.Represented.Hset A E) X : ℝ) ≤ (pairs.card : ℝ) := by
    have hsub : _root_.Represented.setUpTo (_root_.Represented.Hset A E) X ⊆
        ↑(pairs.image (fun p => _root_.Represented.F p.2 (p.1 / p.2))) := by
      rintro N ⟨hNX, e, d, hEe, hd1, hN, hle⟩
      have he1 : 1 ≤ e := by omega
      have hgN : (N : ℝ) = ((e * d : ℕ) : ℝ) * _root_.Represented.g e (e * d) := by
        rw [hN]; exact_mod_cast _root_.Represented.reflection e d he1 hd1
      have hgpos : (1 : ℝ) / A ≤ _root_.Represented.g e (e * d) := by
        have hmpos : (0 : ℝ) < ((e * d : ℕ) : ℝ) := by positivity
        have hgnn : 0 ≤ _root_.Represented.g e (e * d) := by
          rw [_root_.Represented.g]; exact Finset.sum_nonneg (fun r _ => by positivity)
        have hcast : ((e * d : ℕ) : ℝ) ≤ A * N := by exact_mod_cast hle
        rw [hgN] at hcast
        rw [div_le_iff₀ hA0]; nlinarith [hcast, hmpos, hgnn]
      have hmle : e * d ≤ M := by
        rw [hMdef]; apply Nat.le_floor
        calc ((e * d : ℕ) : ℝ) ≤ A * N := by exact_mod_cast hle
          _ ≤ A * X := by
              apply mul_le_mul_of_nonneg_left _ hA0.le; exact_mod_cast hNX
      have hele : e ≤ M := le_trans (Nat.le_mul_of_pos_right e (by omega : 0 < d)) hmle
      rw [Finset.coe_image, Set.mem_image]
      refine ⟨(e * d, e), ?_, ?_⟩
      · rw [Finset.mem_coe, hpairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, dvd_mul_right e d, hEe, hgpos⟩
      · simp only [Nat.mul_div_cancel_left d (by omega : 0 < e)]; exact hN.symm
    calc (_root_.Represented.countUpTo (_root_.Represented.Hset A E) X : ℝ)
        ≤ ((pairs.image (fun p => _root_.Represented.F p.2 (p.1 / p.2))).card : ℝ) := by
          rw [_root_.Represented.countUpTo]
          exact_mod_cast le_trans (Set.ncard_le_ncard hsub (Finset.finite_toSet _))
            (le_of_eq (Set.ncard_coe_finset _))
      _ ≤ (pairs.card : ℝ) := by exact_mod_cast Finset.card_image_le
  have hstep2 : (pairs.card : ℝ) ≤ A ^ 2 * ((M : ℝ) * (U E).toReal) := by
    have hmarkov : (pairs.card : ℝ) ≤ A ^ 2 * ∑ p ∈ pairs, (_root_.Represented.g p.2 p.1) ^ 2 := by
      rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum (fun p hp => ?_)
      rw [hpairs, Finset.mem_filter] at hp
      have h1 : (1 : ℝ) ≤ A * _root_.Represented.g p.2 p.1 := by
        have := (div_le_iff₀ hA0).mp hp.2.2.2; linarith [this]
      calc ((1 : ℕ) : ℝ) = 1 := by norm_num
        _ ≤ (A * _root_.Represented.g p.2 p.1) ^ 2 := one_le_pow₀ h1
        _ = A ^ 2 * (_root_.Represented.g p.2 p.1) ^ 2 := by rw [mul_pow]
    refine le_trans hmarkov (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have henlarge : ∑ p ∈ pairs, (_root_.Represented.g p.2 p.1) ^ 2
        ≤ ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
            (fun p => p.2 ∣ p.1 ∧ E < p.2), (_root_.Represented.g p.2 p.1) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [hpairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
      · intro p _ _
        positivity
    exact le_trans henlarge (moment2_le_all E M)
  refine le_trans hstep1 (le_trans hstep2 ?_)
  have hMle : (M : ℝ) ≤ A * X := by rw [hMdef]; exact Nat.floor_le (by positivity)
  have hUnn : (0 : ℝ) ≤ (U E).toReal := ENNReal.toReal_nonneg
  calc A ^ 2 * ((M : ℝ) * (U E).toReal)
      ≤ A ^ 2 * ((A * X) * (U E).toReal) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hMle hUnn
    _ = A ^ 3 * (U E).toReal * X := by ring

end Erdos1054.SecondMoment

namespace Erdos1054.SmallRatioKovac

/-- The full second-moment series `U 0` is finite. -/
theorem U_zero_lt_top : _root_.Erdos1054.SecondMoment.U 0 < ⊤ :=
  _root_.Erdos1054.SecondMoment.U_lt_top_all 0

/-- The real value `(U 0).toReal` is strictly positive. -/
theorem U_zero_pos : 0 < (_root_.Erdos1054.SecondMoment.U 0).toReal := by
  refine ENNReal.toReal_pos ?_ U_zero_lt_top.ne
  rw [_root_.Erdos1054.SecondMoment.U]
  refine ne_of_gt (lt_of_lt_of_le ?_
    (ENNReal.le_tsum ((1 : ℕ), (1 : ℕ), (1 : ℕ))))
  norm_num

/-- For any `δ > 0` and `X : ℕ`, the number of integers `n ≤ X` in `H_{δ, 0}` is
at most `(U 0).toReal * δ^3 * X`. -/
theorem Hset_zero_bound_U (δ : ℝ) (hδ : 0 < δ) (X : ℕ) :
    (_root_.Represented.countUpTo (_root_.Represented.Hset δ 0) X : ℝ) ≤
      (_root_.Erdos1054.SecondMoment.U 0).toReal * δ ^ 3 * (X : ℝ) := by
  linarith [_root_.Erdos1054.SecondMoment.large_e_bound_U_all δ hδ 0 X]


lemma small_ratio_mem_Hset_zero {δ : ℝ} {n : ℕ}
    (hpos : 0 < OriginalNth.f n)
    (hle : (OriginalNth.f n : ℝ) ≤ δ * (n : ℝ)) :
    _root_.Represented.Hset δ 0 n := by
  obtain ⟨k, hk, hn⟩ := OriginalNth.witness_at_f_of_pos hpos
  obtain ⟨d, hd, hcut⟩ := OriginalNth.prefixSum_eq_cutoff hpos hk
  have hdvd := Nat.dvd_of_mem_divisors hd
  have hdpos := Nat.pos_of_dvd_of_pos hdvd hpos
  have hmul := Nat.div_mul_cancel hdvd
  have hcofactor : 0 < OriginalNth.f n / d := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, zero_mul] at hmul
    omega
  refine ⟨OriginalNth.f n / d, d, hcofactor, hdpos, ?_, ?_⟩
  · rw [_root_.Represented.F_eq_Fdiv hdvd]
    exact hn.trans hcut
  · simpa only [← Nat.cast_mul, hmul] using hle


/-- Counting bound for `{n ≤ X : 0 < f(n) ≤ δ * n}` in terms of `(U 0).toReal`:
for every `δ > 0` and `X : ℕ`, the count is at most `(U 0).toReal * δ^3 * X`. -/
theorem small_ratio_count_le_U_zero (δ : ℝ) (hδ : 0 < δ) (X : ℕ) :
    (({n : ℕ | n ≤ X ∧ 0 < _root_.Erdos1054.OriginalNth.f n ∧
      (_root_.Erdos1054.OriginalNth.f n : ℝ) ≤ δ * (n : ℝ)}).ncard : ℝ) ≤
        (_root_.Erdos1054.SecondMoment.U 0).toReal * δ ^ 3 * (X : ℝ) := by
  have hsub :
      {n : ℕ | n ≤ X ∧ 0 < _root_.Erdos1054.OriginalNth.f n ∧
        (_root_.Erdos1054.OriginalNth.f n : ℝ) ≤ δ * (n : ℝ)} ⊆
      _root_.Represented.setUpTo (_root_.Represented.Hset δ 0) X := by
    rintro n ⟨hnX, hpos, hle⟩
    exact ⟨hnX, small_ratio_mem_Hset_zero hpos hle⟩
  have hncard :
      (({n : ℕ | n ≤ X ∧ 0 < _root_.Erdos1054.OriginalNth.f n ∧
        (_root_.Erdos1054.OriginalNth.f n : ℝ) ≤ δ * (n : ℝ)}).ncard : ℝ) ≤
      (_root_.Represented.countUpTo (_root_.Represented.Hset δ 0) X : ℝ) := by
    rw [_root_.Represented.countUpTo]
    exact_mod_cast Set.ncard_le_ncard hsub (_root_.Represented.setUpTo_finite _ X)
  exact hncard.trans (Hset_zero_bound_U δ hδ X)

/-- Tao–Kovač small-ratio cubic counting bound, uniform in δ and X. -/
theorem small_ratio_count_le_cubic :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ X : ℕ,
      (({n : ℕ | n ≤ X ∧ 0 < _root_.Erdos1054.OriginalNth.f n ∧
        (_root_.Erdos1054.OriginalNth.f n : ℝ) ≤ δ * (n : ℝ)}).ncard : ℝ) ≤
          C * δ ^ 3 * (X : ℝ) :=
  ⟨(_root_.Erdos1054.SecondMoment.U 0).toReal, U_zero_pos, small_ratio_count_le_U_zero⟩

end Erdos1054.SmallRatioKovac
