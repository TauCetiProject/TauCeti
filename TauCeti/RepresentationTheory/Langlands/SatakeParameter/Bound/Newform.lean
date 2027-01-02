/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Bound.Basic
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Newform
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# Bounds for the Satake parameters and the coefficients of a newform

Let `f = ∑ a_n q ^ n` be a newform of weight `k` and level `N`, and let `π_f` be the representation
of `GL₂` over the finite adeles of `ℚ` that it generates. At a prime `p ∤ N` a bound for the Satake
parameter of `π_f` is a bound for `a_p`: if the eigenvalues lie between `p ^ (-θ)` and `p ^ θ`, then
`|a_p| ≤ 2 p ^ ((k - 1) / 2 + θ)`. For `θ = 0` this is the Ramanujan–Petersson bound
`|a_p| ≤ 2 p ^ ((k - 1) / 2)`, which Deligne proved. It is not proved here.

## Main results

* `HeckeRing.GL2.Newform.norm_qExpansion_coeff_le_of_isSatakeBoundedAt`: the bound for `a_p`.
-/

public section

open Matrix Rat.HeightOneSpectrum TauCeti UpperHalfPlane

open Representation (isSatakeBoundedAt_iff)

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ} {p : ℕ}

/-- **Bounds for the Satake parameters bound the coefficients of a newform.** Let `f` be a newform
of weight `k` and level `N`, and `p ∤ N` a prime. If the representation `π_f` satisfies the bound
`θ` at `p`, then `|a_p| ≤ 2 p ^ ((k - 1) / 2 + θ)`. For `θ = 0` this is the Ramanujan–Petersson
bound. -/
theorem norm_qExpansion_coeff_le_of_isSatakeBoundedAt (f : Newform N k) (hp : p.Prime)
    (hpN : p.Coprime N) {θ : ℝ}
    (h : f.finiteRepresentation.IsSatakeBoundedAt (primePlace hp) θ) :
    ‖(qExpansion 1 f.toCuspForm).coeff p‖ ≤
      2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2 + θ) := by
  obtain ⟨z, hz, ht⟩ := f.exists_hasSatakeParameterAt_finiteRepresentation hp hpN
  have hq : Ideal.absNorm (primePlace hp).asIdeal = p :=
    absNorm_asIdeal_eq_of_natCast_mem hp (natCast_mem_asIdeal_primePlace hp)
  have hle (i : Fin 2) : ‖(z i : ℂ)‖ ≤ (p : ℝ) ^ θ := by
    have hi := (isSatakeBoundedAt_iff.1 h _ ht (z i) (by
      rw [GeneralLinearGroup.coe_diagonal_apply, spectrum_diagonal]
      exact ⟨i, rfl⟩)).2
    rwa [hq] at hi
  have hp0 : (0 : ℝ) < p := mod_cast hp.pos
  have hc : (0 : ℝ) < (p : ℝ) ^ (((k : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hp0 _
  have hsum := f.sum_map_unitaryEigenvalue_satakeParameters p
  rw [hz, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
    unitaryEigenvalue_def, eq_div_iff (Complex.ofReal_ne_zero.2 hc.ne')] at hsum
  rw [← hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Real.rpow_add hp0,
    mul_left_comm, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  linarith [norm_add_le (z 0 : ℂ) (z 1), hle 0, hle 1]

end HeckeRing.GL2.Newform
