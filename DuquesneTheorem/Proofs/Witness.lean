/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import DuquesneTheorem.Defs

/-!
# Helpers for `witness`

Imported by the statement file; the proof of `mainAssumptions_witness` there uses these declarations.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.StableTrees ProbabilityTheory
open scoped NNReal ENNReal

namespace DuquesneTheorem.Witness

noncomputable def geometricPMF : PMF ℕ :=
  ⟨fun k => (1 / 2 : ℝ≥0∞) ^ (k + 1), by
    have h : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) = 1 := by
      rw [ENNReal.tsum_geometric_add_one, one_div, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.inv_mul_cancel (Ne.symm (NeZero.ne' 2)) (Ne.symm ENNReal.top_ne_ofNat)
    have hs : HasSum (fun k : ℕ => (1 / 2 : ℝ≥0∞) ^ (k + 1))
        (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) := ENNReal.summable.hasSum
    rwa [h] at hs⟩

@[simp] theorem geometricPMF_apply (k : ℕ) :
    geometricPMF k = (1 / 2 : ℝ≥0∞) ^ (k + 1) := rfl

@[simp] theorem geometricPMF_pos (k : ℕ) : 0 < geometricPMF k := by
  rw [geometricPMF_apply]
  exact ENNReal.pow_pos (by simp) _

@[simp] theorem geometricPMF_ne_zero (k : ℕ) : geometricPMF k ≠ 0 :=
  (geometricPMF_pos k).ne'

private theorem half_norm_lt_one : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num

private theorem real_mean_sum :
    (∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
  have hfirst : (∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k) = 2 := by
    rw [tsum_coe_mul_geometric_of_norm_lt_one half_norm_lt_one]
    norm_num
  calc
    (∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) =
        (1 / 2 : ℝ) * ∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [pow_succ]
      ring
    _ = 1 := by rw [hfirst]; norm_num

private theorem summable_real_mean :
    Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one half_norm_lt_one).summable.mul_left
    (1 / 2 : ℝ)
  convert h using 1
  ext k
  simp only [pow_succ]
  ring

theorem geometricPMF_critical :
    ∑' k : ℕ, (k : ℝ≥0∞) * geometricPMF k = 1 := by
  calc
    (∑' k : ℕ, (k : ℝ≥0∞) * geometricPMF k) =
        ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) := by
      apply tsum_congr
      intro k
      rw [geometricPMF_apply, ENNReal.ofReal_mul (Nat.cast_nonneg k),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal (∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) summable_real_mean).symm
    _ = 1 := by rw [real_mean_sum]; norm_num

private theorem summable_variance_bound :
    Summable (fun k : ℕ => ((k : ℝ) ^ 2 + 1) * (1 / 2 : ℝ) ^ (k + 1)) := by
  have hsq := (hasSum_sq_mul_geometric_of_norm_lt_one half_norm_lt_one).summable.mul_left
    (1 / 2 : ℝ)
  have hgeo := (summable_geometric_of_norm_lt_one half_norm_lt_one).mul_left (1 / 2 : ℝ)
  convert hsq.add hgeo using 1
  ext k
  simp only [pow_succ]
  ring

theorem geometricPMF_variance_lt_top : offspringVariance geometricPMF < ∞ := by
  have hle : offspringVariance geometricPMF ≤
      ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) ^ 2 + 1) * (1 / 2 : ℝ) ^ (k + 1)) := by
    unfold offspringVariance
    apply ENNReal.tsum_le_tsum
    intro k
    rw [geometricPMF_apply, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2 + 1),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  exact lt_of_le_of_lt hle summable_variance_bound.tsum_ofReal_lt_top

theorem geometricPMF_variance_pos : 0 < offspringVariance geometricPMF := by
  unfold offspringVariance
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum 0)
  rw [geometricPMF_apply]
  norm_num

theorem geometricPMF_aperiodic :
    AddSubgroup.closure (((↑) : ℕ → ℤ) '' {j | geometricPMF j ≠ 0}) = ⊤ := by
  apply eq_top_iff.mpr
  intro z _
  have h1 : (1 : ℤ) ∈ AddSubgroup.closure
      (((↑) : ℕ → ℤ) '' {j | geometricPMF j ≠ 0}) := by
    apply AddSubgroup.subset_closure
    exact ⟨1, geometricPMF_ne_zero 1, by norm_num⟩
  simpa using (AddSubgroup.closure
    (((↑) : ℕ → ℤ) '' {j | geometricPMF j ≠ 0})).zsmul_mem h1 z

theorem geometricPMF_mainAssumptions : MainAssumptions geometricPMF 2 where
  theta_mem := by norm_num
  critical := geometricPMF_critical
  domain := Or.inl ⟨rfl, geometricPMF_variance_pos, geometricPMF_variance_lt_top⟩
  aperiodic := geometricPMF_aperiodic

end DuquesneTheorem.Witness
