/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact

import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd.MvPolynomial
import TauCeti.RepresentationTheory.Compact.MatrixPolynomial

/-!
# A lower bound for the norm of a `K`-type

Let `K_ε` be the maximal compact subgroup `U(ε) ∩ U(n)` of the unitary group of the signature `ε`,
and let `m_w` be the product of principal minors of an integral weight `w`. Its value at the
identity is `1`, and on `K_ε` its absolute value is that of a product of `2 * M` principal minors
if `|w i| ≤ M` for all `i`, that is, of a polynomial of degree at most `2 * n * M` in the matrix
entries. Such a polynomial is controlled by its mean square, so
`∫ ‖m_w‖ ^ 2 ≥ (2 * n * M + 1) ^ (-n ^ 2)`: the squared norm `TauCeti.Fock.kTypeNormSq` decays at
most polynomially in the weight.

## Main results

* `TauCeti.Fock.inv_two_mul_card_mul_add_one_pow_le_kTypeNormSq`: the lower bound.
-/

public section

open MeasureTheory Matrix MvPolynomial

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A lower bound for the squared norm of a `K`-type.** Let `ε` be a signature on an index type
with `n` elements and `w` an integral weight with `|w i| ≤ M` for all `i`. The mean of
`‖m_w(k)‖ ^ 2` over the maximal compact subgroup `K_ε` is at least `(2 * n * M + 1) ^ (-n ^ 2)`. -/
theorem inv_two_mul_card_mul_add_one_pow_le_kTypeNormSq (ε : ι → ℤˣ) {w : ι → ℤ} {M : ℕ}
    (hw : ∀ i, |w i| ≤ M) :
    ((2 * Fintype.card ι * M + 1 : ℝ) ^ Fintype.card ι ^ 2)⁻¹ ≤ kTypeNormSq ε w := by
  -- The shifted weight `u = w + M` has values in `{0, …, 2 * M}`.
  let u : ι → ℕ := fun i ↦ (M + w i).toNat
  have hu (i) : ((u i : ℕ) : ℤ) = M + w i :=
    Int.toNat_of_nonneg (by have := neg_abs_le (w i); have := hw i; omega)
  obtain ⟨p, hpdeg, hp⟩ := exists_totalDegree_le_forall_principalMinorProd_eq_eval ℂ
    (w := u) (N := 2 * M) fun i ↦ by have := le_abs_self (w i); have := hw i; have := hu i; omega
  -- On `K_ε` the determinant has absolute value one, so `m_w` and `m_u` have the same size.
  have hnorm (k : maxCompact ε) :
      ‖eval (fun q ↦ ((k : GL ι ℂ) : Matrix ι ι ℂ) q.1 q.2) p‖ =
        ‖((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w‖ := by
    have hk := ((mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra).1
      k.property).1
    have hdet : ((k : GL ι ℂ) : Matrix ι ι ℂ).det ≠ 0 := (k : GL ι ℂ).det_ne_zero
    have hdet1 : ‖((k : GL ι ℂ) : Matrix ι ι ℂ).det‖ = 1 :=
      CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hk)
    rw [← hp _ hdet, funext hu, principalMinorProd_const_add hdet, norm_mul, norm_zpow, hdet1,
      _root_.one_zpow, one_mul]
  -- Compare the value at the identity with the mean square.
  let φ : maxCompact ε →* Matrix ι ι ℂ := (Units.coeHom _).comp (maxCompact ε).subtype
  have hφ : Continuous φ := Units.continuous_val.comp continuous_subtypeVal
  have h := norm_eval_matrix_sq_le_choose_mul_integral_haarProb hφ hpdeg 1
  have hφk (k : maxCompact ε) : φ k = ((k : GL ι ℂ) : Matrix ι ι ℂ) := rfl
  simp only [hφk, hnorm, ← kTypeNormSq_def] at h
  rw [OneMemClass.coe_one, Units.val_one, principalMinorProd_one, norm_one, one_pow] at h
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  refine h.trans ?_
  gcongr
  · exact kTypeNormSq_nonneg ε w
  · refine (Nat.cast_le.2 (Nat.choose_add_le_add_one_pow _ _)).trans_eq ?_
    push_cast
    ring

end TauCeti.Fock
