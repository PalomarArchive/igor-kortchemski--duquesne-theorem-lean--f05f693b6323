/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import DuquesneTheorem.Defs

/-!
# Helpers for `remark1`

Imported by the statement file; the proof of `remark1` there uses these declarations.
-/

@[expose] public section

open MeasureTheory Filter BGW BGW.StableTrees
open scoped ENNReal

namespace DuquesneTheorem

variable {μ : PMF ℕ} {θ : ℝ}

private lemma remark1_apply_one_ne_one (hμ : MainAssumptions μ θ) : μ 1 ≠ 1 := by
  intro hμ1
  have hsupport : μ.support = {1} := (μ.apply_eq_one_iff 1).1 hμ1
  have hzero (j : ℕ) (hj : j ≠ 1) : μ j = 0 := (μ.apply_eq_zero_iff j).2 (by
    rw [hsupport]
    simpa using hj)
  rcases hμ.domain with ⟨_, hvar, _⟩ | ⟨L, hL, htail⟩
  · have hvar0 : offspringVariance μ = 0 := by
      rw [offspringVariance, tsum_eq_single 1]
      · simp
      · intro j hj
        simp [hzero j hj]
    exact (ne_of_gt hvar) hvar0
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hL.2.2.1
    let j : ℕ := max ⌈N⌉₊ 2
    have hj2 : 2 ≤ j := le_max_right ⌈N⌉₊ 2
    have hj1 : j ≠ 1 := by omega
    have hIci : μ.toMeasure (Set.Ici j) = 0 :=
      (μ.toMeasure_apply_eq_zero_iff (MeasurableSet.of_discrete)).2 (by
        rw [hsupport, Set.disjoint_left]
        intro k hk hkj
        simp only [Set.mem_singleton_iff] at hk
        subst k
        simp only [Set.mem_Ici] at hkj
        omega)
    have hLj : L j = 0 := by
      have h := htail j (by omega)
      rw [hIci, ENNReal.toReal_zero] at h
      have hpow : (0 : ℝ) < (j : ℝ) ^ (-θ) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < j)) _
      exact (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt hpow)
    have hpos : 0 < L j := hN j ((Nat.le_ceil N).trans (by
      exact_mod_cast le_max_left ⌈N⌉₊ 2))
    exact (ne_of_gt hpos) hLj

/-- Under the standing assumptions, the support of the shifted offspring law is non-lattice. -/
theorem remark1_nonLattice_stepSupport (hμ : MainAssumptions μ θ) :
    ¬ IsLatticeSet (stepSupport μ) := by
  have hne : μ 1 ≠ 1 := remark1_apply_one_ne_one hμ
  have hc : IsCritical μ := hμ.critical
  rintro ⟨b, d, hd, hlattice⟩
  have hdvd : ∀ j : ℕ, μ j ≠ 0 → (d : ℤ) ∣ (((j : ℤ) - 1) - b) := by
    intro j hj
    exact hlattice ((j : ℤ) - 1) ⟨j, hj, rfl⟩
  have h0 := hdvd 0 (hc.apply_zero_ne_zero hne)
  have hle : AddSubgroup.closure (((↑) : ℕ → ℤ) '' {j : ℕ | μ j ≠ 0}) ≤
      AddSubgroup.zmultiples (d : ℤ) := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨j, hj, rfl⟩
    have hsub := dvd_sub (hdvd j hj) h0
    refine AddSubgroup.mem_zmultiples_iff.2 ?_
    obtain ⟨k, hk⟩ := hsub
    exact ⟨k, by rw [smul_eq_mul]; push_cast at hk; linarith⟩
  rw [hμ.aperiodic] at hle
  have h1 : (1 : ℤ) ∈ AddSubgroup.zmultiples (d : ℤ) := hle trivial
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
  have hd1 : (d : ℤ) ∣ 1 := ⟨k, by simpa [mul_comm] using hk.symm⟩
  have := Int.eq_one_of_dvd_one (by positivity) hd1
  omega

end DuquesneTheorem
