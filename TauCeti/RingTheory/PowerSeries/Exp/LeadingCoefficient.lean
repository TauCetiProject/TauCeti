/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Leading coefficients of formal exponentials

In positive degree, the first potentially nonzero coefficient of `exp(f)` is the
corresponding coefficient of `f`. In degree two, integrality of an exponential in
any parameter tangent to the identity therefore implies integrality of this
coefficient. For rescaled differences of a series, testing two trace-one scalars
in both orders gives an integral multiple of the original quadratic coefficient.

The trace-one comparison follows `New.CMLattice.mul_coeff_two_negLogTheta_mem_valRingCp`
and `New.CMLattice.norm_sqrt_mul_coeff_two_negLogTheta_le_one` in
`Lib/CM/Integrality/LogTheta.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src).
-/

public section

namespace PowerSeries

/-- In positive degree `n`, if `f` has order at least `n`, then `exp(f)` and `f` have the
same coefficient of degree `n`. -/
theorem coeff_subst_exp_of_le_order {K : Type*} [CommRing K] [Algebra ℚ K]
    {f : K⟦X⟧} {n : ℕ} (hn : 0 < n) (hf : n ≤ f.order) :
    coeff n ((exp K).subst f) = coeff n f := by
  have h₀ : constantCoeff f = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact coeff_of_lt_order 0 ((Nat.cast_pos.mpr hn).trans_le hf)
  have hs := HasSubst.of_constantCoeff_zero' h₀
  have h := coeff_subst_eq_mul h₀ (f := exp K - 1) (by simp [constantCoeff_exp]) hf
  rw [subst_sub hs] at h
  simpa [← coe_substAlgHom hs, coeff_one, hn.ne', coeff_exp] using h

/-- If `exp(f)` is an integral series in a parameter `T = z + O(z²)` and `f` has order at least
`2`, then the quadratic coefficient of `f` is already integral in the original parameter. -/
theorem coeff_two_mem_of_subst_exp_eq {K : Type*} [CommRing K] [Algebra ℚ K]
    {O : Subring K} {f T : K⟦X⟧} (hf : 2 ≤ f.order)
    (hT₀ : constantCoeff T = 0) (hT₁ : coeff 1 T = 1)
    {G : O⟦X⟧} (hG : G.subst T = (exp K).subst f) : coeff 2 f ∈ O := by
  have hf₀ : constantCoeff f = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact coeff_of_lt_order 0 ((by norm_num : (0 : ℕ∞) < 2).trans_le hf)
  have hG₁ : coeff 1 G = 0 := by
    have h := congrArg (coeff 1) hG
    rw [coeff_one_subst hT₀, coeff_one_subst hf₀, hT₁, mul_one,
      coeff_of_lt_order 1 ((by norm_num : (1 : ℕ∞) < 2).trans_le hf), mul_zero] at h
    exact Subtype.val_injective h
  have hG₀ : constantCoeff G = 1 := by
    have h := congrArg constantCoeff hG
    rw [constantCoeff_subst_of_constantCoeff_zero' hT₀,
      constantCoeff_subst_of_constantCoeff_zero' hf₀, constantCoeff_exp, map_one] at h
    exact Subtype.val_injective h
  have horder : 2 ≤ order (G - 1) := by
    apply nat_le_order
    intro n hn
    interval_cases n <;> simp [coeff_zero_eq_constantCoeff_apply, coeff_one, hG₀, hG₁]
  have hs := HasSubst.of_constantCoeff_zero' hT₀
  have h : coeff 2 (G.subst T) = algebraMap O K (coeff 2 G) := by
    simpa [← coe_substAlgHom hs, coeff_one, hT₁] using coeff_subst_eq_mul_pow hT₀ horder
  rw [hG, coeff_subst_exp_of_le_order (by decide) hf] at h
  exact h ▸ (coeff 2 G).property

/-- The quadratic coefficient of `a b · g(z) - g(a z)` is integral if its exponential
is an integral series in a parameter tangent to the identity and `g` has order at least two. -/
theorem mul_coeff_two_mem_of_subst_exp_rescale {K : Type*} [CommRing K] [Algebra ℚ K]
    {O : Subring K} {g T : K⟦X⟧} {a b : K} (hg : 2 ≤ g.order)
    (hT₀ : constantCoeff T = 0) (hT₁ : coeff 1 T = 1)
    (h : ∃ G : O⟦X⟧, G.subst T = (exp K).subst ((a * b) • g - g.rescale a)) :
    a * (b - a) * coeff 2 g ∈ O := by
  obtain ⟨G, hG⟩ := h
  have he : 2 ≤ order ((a * b) • g - g.rescale a) := by
    apply nat_le_order
    intro n hn
    have hz := coeff_of_lt_order n ((Nat.cast_lt.mpr hn).trans_le hg)
    simp [coeff_rescale, hz]
  convert coeff_two_mem_of_subst_exp_eq he hT₀ hT₁ hG using 1
  simp only [map_sub, coeff_smul, coeff_rescale, smul_eq_mul]
  ring

/-- For a trace-one pair `a, b`, integrality of both exponential ratios implies integrality
of `(a - b) · [z²]g`, with no assumption that `2` is invertible in the coefficient subring. -/
theorem sub_mul_coeff_two_mem_of_subst_exp_rescale {K : Type*} [CommRing K] [Algebra ℚ K]
    {O : Subring K} {g T : K⟦X⟧} {a b : K} (hg : 2 ≤ g.order)
    (hT₀ : constantCoeff T = 0) (hT₁ : coeff 1 T = 1) (hab : a + b = 1)
    (ha : ∃ G : O⟦X⟧, G.subst T = (exp K).subst ((a * b) • g - g.rescale a))
    (hb : ∃ G : O⟦X⟧, G.subst T = (exp K).subst ((b * a) • g - g.rescale b)) :
    (a - b) * coeff 2 g ∈ O := by
  have h := O.sub_mem (mul_coeff_two_mem_of_subst_exp_rescale hg hT₀ hT₁ hb)
    (mul_coeff_two_mem_of_subst_exp_rescale hg hT₀ hT₁ ha)
  convert h using 1
  linear_combination - (a - b) * coeff 2 g * hab

end PowerSeries
