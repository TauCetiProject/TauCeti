/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.DeterminantSatake
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Bound.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.PrimeDensity

/-!
# Bounds for the Satake parameters of one-dimensional automorphic representations

Let `μ` be a Hecke character of a number field with shift `σ`, that is `|μ| = ‖·‖ ^ σ`. At a place
where `μ` is unramified, the Satake parameter of the representation `μ ∘ det` of `GL_{n + 1}` has
eigenvalues of absolute value `q ^ (-σ + n / 2 - j)` for `0 ≤ j ≤ n`. So the smallest exponent `θ`
with `q ^ (-θ) ≤ |z| ≤ q ^ θ` for all eigenvalues `z` is `|σ| + n / 2`. In particular `μ ∘ det`
satisfies the Ramanujan bound only for `n = 0` and unitary `μ`.

For `n = 1` and unitary `μ` the exponent is `1 / 2`. This representation of `GL₂` has the weak
symmetric power lifts `μ ^ k ∘ det` of all degrees `k`, with the exponents `k / 2`. So the existence
of symmetric power lifts of all degrees, without a common bound for them, does not imply the
Ramanujan bound.

## Main results

* `TauCeti.Langlands.isSatakeBoundedAt_detRepresentation_iff`: the possible exponents of `μ ∘ det`.
* `TauCeti.Langlands.isSatakeBoundedAt_zero_detRepresentation_iff`: when `μ ∘ det` satisfies the
  Ramanujan bound.
-/

public section

open IsDedekindDomain Matrix NumberField TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

namespace TauCeti.Langlands

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {μ : HeckeCharacter K}
  {v : HeightOneSpectrum (𝓞 K)} {θ : ℝ}

/-- **The bounds for `μ ∘ det`.** Let the Hecke character `μ` with shift `σ` be unramified at `v`.
The representation `μ ∘ det` of `GL_{n + 1}` satisfies the bound `θ` at `v` exactly if
`|σ| + n / 2 ≤ θ`. -/
theorem isSatakeBoundedAt_detRepresentation_iff (hv : μ.conductorExponent v = 0) :
    (μ.detRepresentation (Fin (n + 1))).IsSatakeBoundedAt v θ ↔ |μ.shift| + n / 2 ≤ θ := by
  obtain ⟨t, ht⟩ := (μ.exists_hasSatakeParameterAt_detRepresentation_iff (n := n + 1) v).2 hv
  have hq : (1 : ℝ) < Ideal.absNorm v.asIdeal :=
    mod_cast Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top
  have hlog (j : ℤ) : Real.logb (Ideal.absNorm v.asIdeal)
      ‖(μ (primeIdeleClass K v) : ℂ) * (√(Ideal.absNorm v.asIdeal : ℝ) : ℂ) ^ j‖ =
        -μ.shift + j / 2 := by
    have hq0 := one_pos.trans hq
    rw [norm_mul, μ.norm_apply_primeIdeleClass, norm_zpow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul_intCast hq0.le,
      ← Real.rpow_add hq0, Real.logb_rpow hq0 hq.ne']
    ring
  have hmem (z : ℂ) : z ∈ spectrum ℂ t.val ↔ ∃ j ∈ twistString n,
      (μ (primeIdeleClass K v) : ℂ) * (√(Ideal.absNorm v.asIdeal : ℝ) : ℂ) ^ j = z := by
    rw [mem_spectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots t.val.charpoly_monic.ne_zero,
      (hasSatakeParameterAt_detRepresentation_iff.1 ht).2.2, heckeSatake_singleton,
      Multiset.mem_map]
  simp only [ht.isSatakeBoundedAt_iff_abs_logb_le, hmem, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, hlog]
  refine ⟨fun h ↦ ?_, fun h j hj ↦ ?_⟩
  · have h₁ := abs_le.1 (h n (by simp))
    have h₂ := abs_le.1 (h (-n) (by simp; omega))
    push_cast at h₁ h₂
    rcases abs_cases μ.shift with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  · obtain ⟨h₁, h₂, -⟩ := mem_twistString.1 hj
    have h₁ : -(n : ℝ) ≤ j := mod_cast h₁
    have h₂ : (j : ℝ) ≤ n := mod_cast h₂
    have := abs_le.1 (le_refl |μ.shift|)
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The Ramanujan bound for `μ ∘ det`.** If `μ` is unramified at `v`, then the representation
`μ ∘ det` of `GL_{n + 1}` satisfies the Ramanujan bound at `v` exactly if `n = 0` and `μ` is
unitary. -/
theorem isSatakeBoundedAt_zero_detRepresentation_iff (hv : μ.conductorExponent v = 0) :
    (μ.detRepresentation (Fin (n + 1))).IsSatakeBoundedAt v 0 ↔ n = 0 ∧ μ.shift = 0 := by
  rw [isSatakeBoundedAt_detRepresentation_iff hv]
  have := abs_nonneg μ.shift
  refine ⟨fun h ↦ ⟨?_, abs_nonpos_iff.1 ?_⟩, fun ⟨hn, hμ⟩ ↦ by simp [hn, hμ]⟩
  · exact_mod_cast le_antisymm (by linarith : (n : ℝ) ≤ 0) n.cast_nonneg
  · linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

end TauCeti.Langlands
