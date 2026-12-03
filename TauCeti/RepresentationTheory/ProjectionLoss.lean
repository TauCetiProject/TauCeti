/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
public import TauCeti.RepresentationTheory.Unitary
public import TauCeti.Algebra.MonoidAlgebra.Star
import TauCeti.Algebra.MonoidAlgebra.Parseval
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Projection loss from a compression second moment

For a unitary action `ρ`, the energy of `P` captured by a group-algebra projection `e` is
controlled by the traces of a model for the compressions `P† ρ(g) P` and the second moment of the
model error. The factor contributed by the projection in the error term is the square root of
its identity coefficient, not the size of the group. Applied to the complement of a projection,
this bounds the discarded energy before the second-moment argument for spanning by translates.

When cancellation is available in the weighted error itself, a separate estimate uses its
Frobenius seminorm directly, without estimating the individual errors first.

The one-factor estimates address the linear-algebra step of
`New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le` in
`grh/src/New/Spanning/Unfolding/Moments.lean` of lsernau/grh-lean (revision `72fead1`).
-/

public section

open LinearMap Module TauCeti.UnitarilyInvariantSeminorm
open scoped InnerProductSpace

namespace Representation

variable {𝕜 G S T : Type*} [RCLike 𝕜] [Group G] [Fintype G]
  [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [FiniteDimensional 𝕜 S]
  [NormedAddCommGroup T] [InnerProductSpace 𝕜 T] [FiniteDimensional 𝕜 T]

/-- The squared Frobenius seminorm captured by a group-algebra projection is the real part of
its weighted compression trace. -/
theorem sq_frobenius_asAlgebraHom_comp_eq_re_sum_trace (ρ : Representation 𝕜 G T)
    (hρ : ∀ g v w, ⟪ρ g v, ρ g w⟫_𝕜 = ⟪v, w⟫_𝕜)
    {e : MonoidAlgebra 𝕜 G} (he : IsStarProjection e) (P : S →ₗ[𝕜] T) :
    frobenius 𝕜 S T (ρ.asAlgebraHom e ∘ₗ P) ^ 2 =
      RCLike.re (∑ g, e.coeff g * trace 𝕜 S (P.adjoint ∘ₗ ρ g ∘ₗ P)) := by
  let p := ρ.asAlgebraHom e
  have hs (g : G) : e.coeff g⁻¹ = star (e.coeff g) := by
    simpa only [he.isSelfAdjoint.star_eq, inv_inv] using MonoidAlgebra.coeff_star e g⁻¹
  have hp : p.IsSymmetricProjection :=
    ρ.isSymmetricProjection_asAlgebraHom hρ hs he.isIdempotentElem
  have hcompress : P.adjoint ∘ₗ p ∘ₗ P = ∑ g, e.coeff g • (P.adjoint ∘ₗ ρ g ∘ₗ P) := by
    ext v
    simp [p, asAlgebraHom_eq_sum]
  have hproj : (p ∘ₗ P).adjoint ∘ₗ (p ∘ₗ P) = P.adjoint ∘ₗ p ∘ₗ P := by
    have hpp : p ∘ₗ p = p := hp.isIdempotentElem.eq
    rw [adjoint_comp, hp.isSymmetric.adjoint_eq, comp_assoc, ← comp_assoc P p p, hpp]
  rw [sq_frobenius_eq_re_trace, hproj, hcompress]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- An estimate on the already weighted compression residual gives a projection bound. This
keeps any cancellation in the weighted sum and does not introduce a group-order factor. -/
theorem sq_frobenius_asAlgebraHom_comp_le_of_weighted_residual (ρ : Representation 𝕜 G T)
    (hρ : ∀ g v w, ⟪ρ g v, ρ g w⟫_𝕜 = ⟪v, w⟫_𝕜)
    {e : MonoidAlgebra 𝕜 G} (he : IsStarProjection e) (P : S →ₗ[𝕜] T) (R : G → End 𝕜 S) :
    frobenius 𝕜 S T (ρ.asAlgebraHom e ∘ₗ P) ^ 2 ≤
      RCLike.re (∑ g, e.coeff g * trace 𝕜 S (R g)) + √(finrank 𝕜 S : ℝ) *
        frobenius 𝕜 S S (∑ g, e.coeff g • (P.adjoint ∘ₗ ρ g ∘ₗ P - R g)) := by
  have h := (RCLike.re_le_norm _).trans (norm_trace_le_sqrt_finrank_mul_frobenius
    (∑ g, e.coeff g • (P.adjoint ∘ₗ ρ g ∘ₗ P - R g)))
  simp only [map_sum, map_smul, smul_eq_mul, map_sub, mul_sub, Finset.sum_sub_distrib] at h
  rw [ρ.sq_frobenius_asAlgebraHom_comp_eq_re_sum_trace hρ he P]
  simpa only [map_sum] using sub_le_iff_le_add'.mp h

/-- A weighted model trace bounded by `ε * dim S` and a squared weighted residual bounded by
`ε² * dim S` give a projection energy of at most `2 * ε * dim S` for `ε ≥ 0`. -/
theorem sq_frobenius_asAlgebraHom_comp_le_two_mul_of_weighted_residual
    (ρ : Representation 𝕜 G T) (hρ : ∀ g v w, ⟪ρ g v, ρ g w⟫_𝕜 = ⟪v, w⟫_𝕜)
    {e : MonoidAlgebra 𝕜 G} (he : IsStarProjection e) (P : S →ₗ[𝕜] T) (R : G → End 𝕜 S)
    {ε : ℝ} (hε : 0 ≤ ε)
    (htrace : RCLike.re (∑ g, e.coeff g * trace 𝕜 S (R g)) ≤ ε * finrank 𝕜 S)
    (hresidual : frobenius 𝕜 S S (∑ g, e.coeff g • (P.adjoint ∘ₗ ρ g ∘ₗ P - R g)) ^ 2 ≤
      ε ^ 2 * finrank 𝕜 S) :
    frobenius 𝕜 S T (ρ.asAlgebraHom e ∘ₗ P) ^ 2 ≤ 2 * ε * finrank 𝕜 S := by
  let r := frobenius 𝕜 S S (∑ g, e.coeff g • (P.adjoint ∘ₗ ρ g ∘ₗ P - R g))
  have hr : r ≤ ε * √(finrank 𝕜 S : ℝ) := by
    simpa only [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε] using
      Real.le_sqrt_of_sq_le hresidual
  have herr : √(finrank 𝕜 S : ℝ) * r ≤ ε * finrank 𝕜 S := calc
    _ ≤ √(finrank 𝕜 S : ℝ) * (ε * √(finrank 𝕜 S : ℝ)) :=
      mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_left_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (ρ.sq_frobenius_asAlgebraHom_comp_le_of_weighted_residual hρ he P R).trans
    (by linarith only [htrace, herr])

/-- For a unitary representation and a self-adjoint idempotent `e` in the group algebra,
`‖ρ(e) P‖_F²` is bounded by the `e`-weighted trace of any model `R g` for `P† ρ(g) P`, plus
an error given by the compression error's second moment. This also applies to a representation
restricted to one factor of a product, without any bound on the other factors. -/
theorem sq_frobenius_asAlgebraHom_comp_le (ρ : Representation 𝕜 G T)
    (hρ : ∀ g v w, ⟪ρ g v, ρ g w⟫_𝕜 = ⟪v, w⟫_𝕜)
    {e : MonoidAlgebra 𝕜 G} (he : IsStarProjection e) (P : S →ₗ[𝕜] T) (R : G → End 𝕜 S) :
    frobenius 𝕜 S T (ρ.asAlgebraHom e ∘ₗ P) ^ 2 ≤
      RCLike.re (∑ g, e.coeff g * trace 𝕜 S (R g)) +
        √(finrank 𝕜 S : ℝ) * √(RCLike.re (e.coeff 1)) *
          √(∑ g, frobenius 𝕜 S S (P.adjoint ∘ₗ ρ g ∘ₗ P - R g) ^ 2) := by
  let D (g : G) := P.adjoint ∘ₗ ρ g ∘ₗ P - R g
  refine (ρ.sq_frobenius_asAlgebraHom_comp_le_of_weighted_residual hρ he P R).trans ?_
  rw [mul_assoc]
  gcongr
  calc
    frobenius 𝕜 S S (∑ g, e.coeff g • D g) ≤
        ∑ g, frobenius 𝕜 S S (e.coeff g • D g) :=
      Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _
    _ = ∑ g, ‖e.coeff g‖ * frobenius 𝕜 S S (D g) := by simp only [map_smul_eq_mul]
    _ ≤ _ := by
      rw [← he.sum_sq_norm_coeff_eq_re_coeff_one]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

end Representation
