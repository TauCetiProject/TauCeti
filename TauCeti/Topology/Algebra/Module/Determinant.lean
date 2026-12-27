/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Topology.Algebra.Module.Equiv.Pi

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign
import TauCeti.LinearAlgebra.Pi

/-!
# Determinants of continuous linear maps: relative determinants and the cofactor contraction

For continuous linear equivalences `T U : M ≃L[R] N` and a continuous linear map `S : M →L[R] N`,
the determinants on `M` of `T⁻¹ ∘ U`, `U⁻¹ ∘ S` and `T⁻¹ ∘ S` satisfy
`det (T⁻¹ ∘ U) * det (U⁻¹ ∘ S) = det (T⁻¹ ∘ S)`, and for endomorphisms `A` of `M` and `B` of `N`,
`det (T⁻¹ ∘ B ∘ S ∘ A) = det B * det (T⁻¹ ∘ S) * det A`. These relative determinants compare the
volumes of the images of a fixed body under maps into `N` without choosing a volume on `N`.

For a continuous linear automorphism `L` of `ι → R`, write `(L⁻¹)ⱼᵢ = L.symm (Pi.single i 1) j`
for the `(j, i)` entry of the matrix of `L⁻¹`, so that `det L • L⁻¹` is the cofactor (adjugate)
matrix of `L`. Contracting a family of continuous linear maps `F' i` precomposed with `L` against
this matrix and taking the trace recovers `det L` times the trace of `F'`:

`∑ j, (det L • ∑ i, (L⁻¹)ⱼᵢ • F' i ∘ L) (Pi.single j 1) = det L • ∑ i, F' i (Pi.single i 1)`,

because `∑ j, (L⁻¹)ⱼᵢ • L (Pi.single j 1) = L (L⁻¹ (Pi.single i 1)) = Pi.single i 1`. With `F' i`
the derivative of the `i`-th component of a flux field, this is the pointwise Piola identity of
the affine cofactor pullback, `ContinuousLinearEquiv.sum_fderiv_affineFluxPullback`.

## Main declarations

* `ContinuousLinearMap.det_id`, `ContinuousLinearMap.det_one`, `ContinuousLinearMap.det_comp`,
  `ContinuousLinearMap.det_mul`, `ContinuousLinearMap.det_smul`, `ContinuousLinearMap.det_piMap`,
  `ContinuousLinearMap.det_prodMap`: the determinant of the identity, of a composition or product,
  of a scalar multiple, of a coordinatewise endomorphism of a finite dependent product and of a
  product of two endomorphisms.
* `ContinuousLinearMap.det_fst_prod_smul_snd`: the map `(x, y) ↦ (x, c • y)` on `M × M'` has
  determinant `c ^ finrank R M'`.
* `ContinuousLinearMap.abs_det_neg`, `ContinuousLinearMap.abs_det_sub_comm`: the absolute value of
  the determinant does not change under negation, so `|det (f - g)| = |det (g - f)|`.
* `ContinuousLinearMap.det_conj`: conjugating by a continuous linear equivalence preserves the
  determinant.
* `ContinuousLinearMap.det_one_sub_comp_comm`: Sylvester's identity
  `det (1 - X ∘L Y) = det (1 - Y ∘L X)` for continuous linear maps between free modules of finite
  rank, read from `LinearMap.det_one_sub_comp_comm`.
* `ContinuousLinearEquiv.det_coe` identifies the determinants of the continuous and underlying
  linear maps of a continuous linear automorphism.
* `ContinuousLinearEquiv.det_coe_ne_zero`: a continuous linear automorphism has nonzero
  determinant.
* `ContinuousLinearMap.sign_det_one_sub_prodMap_of_not_hasEigenvalue`,
  `ContinuousLinearMap.det_one_sub_prodMap_ne_zero_of_not_hasEigenvalue`: for `S` with no real
  eigenvalue in `[0, 1]` and `N` with no real eigenvalue `μ ≥ 1`,
  `sgn det (1 - S × N) = (-1) ^ (dim V) * sgn det S`, and this determinant is nonzero.
* `ContinuousLinearEquiv.det_piCongrRight`, `ContinuousLinearEquiv.det_negCoord`: the determinants
  of a coordinatewise continuous linear equivalence and of a single-coordinate negation.
* `ContinuousLinearMap.exists_le_norm_det_id_sub_smul`: over `ℝ` or `ℂ`, the second-order lower
  bound `1 - δ re (trace H) - P δ² ≤ ‖det (1 - δ H)‖` for `0 ≤ δ ≤ 1`.
* `ContinuousLinearMap.det_one_add_ne_zero`: `det (1 + T) ≠ 0` when `‖T‖ < 1`, over a
  nontrivially normed field.
* `ContinuousLinearMap.det_piMap_lsmul_ne_zero`: multiplying each coordinate of a finite product
  of finite-dimensional spaces by a nonzero scalar has nonzero determinant.
* `ContinuousLinearMap.normalizeDet`, `ContinuousLinearMap.det_normalizeDet`: on an
  `n`-dimensional real space, the rescaling `(det A)^(-1/n) A`, of determinant one when
  `det A > 0`; it fixes the maps of determinant one and is continuous on the maps of positive
  determinant.
* `IsCompact.exists_pos_forall_dist_lt_normalizeDet`: near a compact set of maps of determinant
  one, the determinant is positive and `normalizeDet` moves maps by less than any given `ε`.
* `ContinuousLinearMap.isUnit_iff_isUnit_det`, `ContinuousLinearMap.isInvertible_iff_isUnit_det`:
  over a complete field, a continuous linear endomorphism of a finite-dimensional space is a unit,
  or equivalently invertible, exactly when its determinant is a unit.
* `TauCeti.det_pos_of_continuous_of_forall_det_ne_zero`: a continuous family of endomorphisms of a
  real normed space over a preconnected space with nonvanishing determinants has positive
  determinants if one of them is positive; for instance the Jacobian determinants of a continuous
  path of diffeomorphisms starting at the identity are positive.
* `ContinuousLinearEquiv.det_symm_comp_mul_det_symm_comp`: relative determinants multiply.
* `ContinuousLinearEquiv.det_mul_det_symm_comp`: `det T * det (T⁻¹ ∘ S) = det S` for a continuous
  linear automorphism `T`.
* `ContinuousLinearEquiv.det_symm_comp_comp_comp`: composing with endomorphisms on either side
  multiplies the relative determinant by their determinants.
* `ContinuousLinearEquiv.sum_cofactor_comp_apply_single`: the cofactor contraction identity.
-/

public section

namespace ContinuousLinearMap

variable {R M : Type*} [CommRing R] [TopologicalSpace M] [AddCommGroup M] [Module R M]

/-- The identity has determinant one. -/
@[simp]
theorem det_id : (ContinuousLinearMap.id R M).det = 1 :=
  LinearMap.det_id

/-- The identity `1` has determinant one. -/
@[simp]
theorem det_one : (1 : M →L[R] M).det = 1 :=
  det_id

/-- The determinant of a composition is the product of the determinants. -/
@[simp]
theorem det_comp (f g : M →L[R] M) : (f ∘L g).det = f.det * g.det :=
  LinearMap.det_comp (f : M →ₗ[R] M) g

/-- The determinant of a product is the product of the determinants. -/
@[simp]
theorem det_mul (f g : M →L[R] M) : (f * g).det = f.det * g.det :=
  det_comp f g

/-- Multiplying a map by a scalar `c` multiplies its determinant by `c ^ finrank R M`. -/
@[simp]
theorem det_smul [ContinuousConstSMul R M] [Module.Free R M] (c : R) (f : M →L[R] M) :
    (c • f).det = c ^ Module.finrank R M * f.det :=
  LinearMap.det_smul c (f : M →ₗ[R] M)

/-- Negation does not change the absolute value of the determinant. -/
@[simp]
theorem abs_det_neg {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace M] [AddCommGroup M] [Module R M] [Module.Free R M] [IsTopologicalAddGroup M]
    (f : M →L[R] M) : |(-f).det| = |f.det| := by
  have h : (-f).det = (-1) ^ Module.finrank R M * f.det := by
    simpa [det] using LinearMap.det_smul (-1 : R) (f : M →ₗ[R] M)
  rw [h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- The absolute value of the determinant of a difference is symmetric in the two maps. -/
theorem abs_det_sub_comm {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace M] [AddCommGroup M] [Module R M] [Module.Free R M] [IsTopologicalAddGroup M]
    (f g : M →L[R] M) : |(f - g).det| = |(g - f).det| := by
  rw [← neg_sub, abs_det_neg]

/-- The determinant of a coordinatewise continuous linear endomorphism of a finite dependent
product of finite free modules is the product of the component determinants. -/
@[simp]
theorem det_piMap {ι : Type*} [Fintype ι] {N : ι → Type*}
    [∀ i, TopologicalSpace (N i)] [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, Module.Free R (N i)] [∀ i, Module.Finite R (N i)] (f : ∀ i, N i →L[R] N i) :
    (piMap f).det = ∏ i, (f i).det := by
  rw [det, coe_piMap, LinearMap.det_piMap]

/-- The determinant of a product of continuous linear endomorphisms of finite free modules is the
product of the determinants. -/
@[simp]
theorem det_prodMap {M' : Type*} [TopologicalSpace M'] [AddCommGroup M'] [Module R M']
    [Module.Free R M] [Module.Finite R M] [Module.Free R M'] [Module.Finite R M']
    (f : M →L[R] M) (f' : M' →L[R] M') : (f.prodMap f').det = f.det * f'.det := by
  rw [det, coe_prodMap, LinearMap.det_prodMap]

/-- The map `(x, y) ↦ (x, c • y)` on a product of finite free modules has determinant
`c ^ finrank R M'`. -/
theorem det_fst_prod_smul_snd {M' : Type*} [TopologicalSpace M'] [AddCommGroup M'] [Module R M']
    [ContinuousConstSMul R M'] [Module.Free R M] [Module.Finite R M] [Module.Free R M']
    [Module.Finite R M'] (c : R) :
    ((fst R M M').prod (c • snd R M M')).det = c ^ Module.finrank R M' := by
  have h : (fst R M M').prod (c • snd R M M') =
      (ContinuousLinearMap.id R M).prodMap (c • ContinuousLinearMap.id R M') := by
    ext <;> simp
  rw [h, det_prodMap, det_id, det_smul, det_id, one_mul, mul_one]

/-- Conjugating a continuous linear endomorphism by a continuous linear equivalence does not change
its determinant. -/
@[simp]
theorem det_conj {N : Type*} [TopologicalSpace N] [AddCommGroup N] [Module R N] (f : M →L[R] M)
    (e : M ≃L[R] N) : ((e : M →L[R] N) ∘L f ∘L (e.symm : N →L[R] M)).det = f.det :=
  LinearMap.det_conj (f : M →ₗ[R] M) e.toLinearEquiv

/-- **Sylvester's determinant identity** for continuous linear maps: for `X : N →L[R] M` and
`Y : M →L[R] N` between free modules of finite rank, `det (1 - X ∘L Y) = det (1 - Y ∘L X)`. This is
`LinearMap.det_one_sub_comp_comm` for the underlying linear maps. -/
theorem det_one_sub_comp_comm [IsTopologicalAddGroup M] [Module.Free R M] [Module.Finite R M]
    {N : Type*} [TopologicalSpace N] [AddCommGroup N] [IsTopologicalAddGroup N] [Module R N]
    [Module.Free R N] [Module.Finite R N] (X : N →L[R] M) (Y : M →L[R] N) :
    (1 - X ∘L Y).det = (1 - Y ∘L X).det := by
  rw [det, det, toLinearMap_sub, toLinearMap_sub, toLinearMap_comp, toLinearMap_comp,
    toLinearMap_one, toLinearMap_one]
  exact LinearMap.det_one_sub_comp_comm (X : N →ₗ[R] M) Y

section RealEigenvalue

open Set

variable {V W : Type*} [TopologicalSpace V] [AddCommGroup V] [IsTopologicalAddGroup V]
  [Module ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace W] [AddCommGroup W]
  [IsTopologicalAddGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {S : V →L[ℝ] V} {N : W →L[ℝ] W}

/-- **The sign of `det (1 - A)` at an expanding-contracting splitting**, for continuous linear
maps: if `S` has no real eigenvalue in `[0, 1]` and `N` no real eigenvalue `μ ≥ 1`, then
`sign det (1 - S × N) = (-1)^(dim V) sign det S`. This is
`LinearMap.sign_det_one_sub_prodMap_of_not_hasEigenvalue` for the underlying linear maps. -/
theorem sign_det_one_sub_prodMap_of_not_hasEigenvalue
    (hS : ∀ μ ∈ Icc (0 : ℝ) 1, ¬ Module.End.HasEigenvalue (S : Module.End ℝ V) μ)
    (hN : ∀ μ : ℝ, 1 ≤ μ → ¬ Module.End.HasEigenvalue (N : Module.End ℝ W) μ) :
    SignType.sign (1 - S.prodMap N).det = (-1) ^ Module.finrank ℝ V * SignType.sign S.det := by
  rw [det, det, toLinearMap_sub, toLinearMap_one, coe_prodMap]
  exact LinearMap.sign_det_one_sub_prodMap_of_not_hasEigenvalue hS hN

/-- Under the hypotheses of `ContinuousLinearMap.sign_det_one_sub_prodMap_of_not_hasEigenvalue`,
`1 - S × N` is invertible. This is `LinearMap.det_one_sub_prodMap_ne_zero_of_not_hasEigenvalue`
for the underlying linear maps. -/
theorem det_one_sub_prodMap_ne_zero_of_not_hasEigenvalue
    (hS : ∀ μ ∈ Icc (0 : ℝ) 1, ¬ Module.End.HasEigenvalue (S : Module.End ℝ V) μ)
    (hN : ∀ μ : ℝ, 1 ≤ μ → ¬ Module.End.HasEigenvalue (N : Module.End ℝ W) μ) :
    (1 - S.prodMap N).det ≠ 0 := by
  rw [det, toLinearMap_sub, toLinearMap_one, coe_prodMap]
  exact LinearMap.det_one_sub_prodMap_ne_zero_of_not_hasEigenvalue hS hN

end RealEigenvalue

section RCLike

open RCLike Set

variable {𝕜 E : Type*} [RCLike 𝕜] [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E] [FiniteDimensional 𝕜 E]

/-- A second-order lower bound for `‖det (1 - δ H)‖` on `0 ≤ δ ≤ 1`, from the expansion
`det (1 + r M) = 1 + r trace M + O(r²)` of `Matrix.det_one_add_smul`. -/
theorem exists_le_norm_det_id_sub_smul (H : E →L[𝕜] E) :
    ∃ P : ℝ, ∀ δ ∈ Icc (0 : ℝ) 1,
      1 - δ * re (LinearMap.trace 𝕜 E H) - P * δ ^ 2 ≤
        ‖(ContinuousLinearMap.id 𝕜 E - (δ : 𝕜) • H).det‖ := by
  classical
  let b := Module.finBasis 𝕜 E
  set M := LinearMap.toMatrix b b (H : E →ₗ[𝕜] E)
  set q := (Matrix.det (1 + (Polynomial.X : Polynomial 𝕜) • M.map Polynomial.C)).divX.divX
  obtain ⟨P, hP⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    ((q.continuous.comp RCLike.continuous_ofReal).continuousOn)
  refine ⟨P, fun δ hδ ↦ ?_⟩
  have hM : LinearMap.toMatrix b b
      ((ContinuousLinearMap.id 𝕜 E - (δ : 𝕜) • H : E →L[𝕜] E) : E →ₗ[𝕜] E) =
        1 + (-(δ : 𝕜)) • M := by
    simp [M, sub_eq_add_neg]
  have hdet : (ContinuousLinearMap.id 𝕜 E - (δ : 𝕜) • H).det =
      1 + LinearMap.trace 𝕜 E H * (-(δ : 𝕜)) + q.eval (-(δ : 𝕜)) * ((δ ^ 2 : ℝ) : 𝕜) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, hM, Matrix.det_one_add_smul,
      LinearMap.trace_eq_matrix_trace 𝕜 b]
    push_cast
    ring
  have hq : ‖q.eval (-(δ : 𝕜))‖ ≤ P := by
    have := hP (-δ) ⟨neg_le_neg hδ.2, neg_nonpos.2 hδ.1⟩
    simpa only [Function.comp_apply, ofReal_neg] using this
  have hre : -(P * δ ^ 2) ≤ re (q.eval (-(δ : 𝕜)) * ((δ ^ 2 : ℝ) : 𝕜)) := by
    rw [mul_comm (q.eval _), re_ofReal_mul]
    nlinarith [abs_le.1 ((abs_re_le_norm _).trans hq), sq_nonneg δ]
  have htr : re (LinearMap.trace 𝕜 E H * (-(δ : 𝕜))) = -δ * re (LinearMap.trace 𝕜 E H) := by
    rw [mul_comm, ← ofReal_neg, re_ofReal_mul]
  calc 1 - δ * re (LinearMap.trace 𝕜 E H) - P * δ ^ 2
      ≤ re ((ContinuousLinearMap.id 𝕜 E - (δ : 𝕜) • H).det) := by
        rw [hdet, AddMonoidHom.map_add re, AddMonoidHom.map_add re, htr, one_re]
        linarith
    _ ≤ ‖(ContinuousLinearMap.id 𝕜 E - (δ : 𝕜) • H).det‖ := re_le_norm _

end RCLike

section NormLtOne

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- An endomorphism within operator-norm distance `1` of the identity has nonzero determinant: if
`‖T‖ < 1`, then `1 + T` is injective, since `x + T x = 0` forces `‖x‖ ≤ ‖T‖ ‖x‖`. -/
theorem det_one_add_ne_zero {T : E →L[𝕜] E} (hT : ‖T‖ < 1) : (1 + T).det ≠ 0 := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot']
  intro x hx
  have hTx : T x = -x := eq_neg_of_add_eq_zero_right (by simpa using hx)
  by_contra hne
  have h := T.le_opNorm x
  rw [hTx, norm_neg] at h
  exact (h.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 hne) hT)).false

/-- A continuous linear endomorphism of a finite-dimensional space over a complete field is a
unit exactly when its determinant is. -/
theorem isUnit_iff_isUnit_det [CompleteSpace 𝕜] (f : E →L[𝕜] E) : IsUnit f ↔ IsUnit f.det :=
  haveI := FiniteDimensional.completeSpace 𝕜 E
  isUnit_iff_isUnit_toLinearMap.trans (LinearMap.isUnit_iff_isUnit_det _)

/-- A continuous linear endomorphism of a finite-dimensional space over a complete field is
invertible exactly when its determinant is a unit. -/
theorem isInvertible_iff_isUnit_det [CompleteSpace 𝕜] (f : E →L[𝕜] E) :
    f.IsInvertible ↔ IsUnit f.det :=
  isInvertible_iff_isUnit.trans f.isUnit_iff_isUnit_det

end NormLtOne

section PiMapLsmul

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {𝕜' : Type*} [NormedRing 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [IsCancelMulZero 𝕜'] {κ : Type*} [Finite κ] {F : κ → Type*}
  [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace 𝕜 (F k)] [∀ k, FiniteDimensional 𝕜 (F k)]
  [∀ k, Module 𝕜' (F k)] [∀ k, IsBoundedSMul 𝕜' (F k)] [∀ k, IsScalarTower 𝕜 𝕜' (F k)]
  [∀ k, Module.IsTorsionFree 𝕜' (F k)]

/-- Multiplying each coordinate of a finite product of finite-dimensional spaces by a nonzero
scalar is a linear map of nonzero determinant. -/
theorem det_piMap_lsmul_ne_zero {a : κ → 𝕜'} (ha : ∀ k, a k ≠ 0) :
    (piMap fun k ↦ lsmul 𝕜 𝕜' (a k) : (∀ k, F k) →L[𝕜] ∀ k, F k).det ≠ 0 := by
  -- The map multiplies the coordinates by nonzero scalars, so it is injective.
  refine ((LinearMap.isUnit_iff_isUnit_det _).1 ((LinearMap.isUnit_iff_ker_eq_bot _).2
    (LinearMap.ker_eq_bot.2 ?_))).ne_zero
  rw [coe_coe, coe_piMap']
  exact Function.Injective.piMap fun k ↦ smul_right_injective _ (ha k)

end PiMapLsmul

section NormalizeDet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Module

/-- The rescaling `(det A)^(-1/n) A` of an endomorphism `A` of an `n`-dimensional real space, of
determinant one when `det A > 0` (`ContinuousLinearMap.det_normalizeDet`). -/
noncomputable def normalizeDet (A : E →L[ℝ] E) : E →L[ℝ] E :=
  (A.det ^ (-(finrank ℝ E : ℝ)⁻¹)) • A

/-- Unfolds `normalizeDet`. -/
theorem normalizeDet_def (A : E →L[ℝ] E) :
    normalizeDet A = (A.det ^ (-(finrank ℝ E : ℝ)⁻¹)) • A := by
  rw [normalizeDet]

/-- `normalizeDet` fixes the maps of determinant one. -/
@[simp]
theorem normalizeDet_of_det_eq_one {A : E →L[ℝ] E} (h : A.det = 1) : normalizeDet A = A := by
  simp [normalizeDet, h]

/-- The normalization of a map of positive determinant has determinant one. -/
@[simp]
theorem det_normalizeDet {A : E →L[ℝ] E} (h : 0 < A.det) : (normalizeDet A).det = 1 := by
  rcases eq_or_ne (finrank ℝ E) 0 with hn | hn
  · exact LinearMap.det_eq_one_of_finrank_eq_zero hn _
  rw [normalizeDet, det_smul, ← Real.rpow_natCast, ← Real.rpow_mul h.le, neg_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), Real.rpow_neg_one, inv_mul_cancel₀ h.ne']

/-- `normalizeDet` is continuous on the maps of positive determinant. -/
theorem continuousOn_normalizeDet :
    ContinuousOn (normalizeDet : (E →L[ℝ] E) → E →L[ℝ] E) {A | 0 < A.det} :=
  (continuous_det.continuousOn.rpow_const fun _ hA ↦ Or.inl (ne_of_gt hA)).smul continuousOn_id

end NormalizeDet

end ContinuousLinearMap

namespace ContinuousLinearEquiv

/-- The determinant of a continuous linear automorphism is that of its underlying linear map. -/
theorem det_coe {R M : Type*} [CommRing R] [TopologicalSpace M] [AddCommGroup M] [Module R M]
    (e : M ≃L[R] M) : (e : M →L[R] M).det = LinearMap.det e.toLinearEquiv.toLinearMap := by
  rw [ContinuousLinearMap.det, toLinearMap_toContinuousLinearMap]

/-- A continuous linear automorphism has nonzero determinant. -/
theorem det_coe_ne_zero {R M : Type*} [CommRing R] [Nontrivial R] [TopologicalSpace M]
    [AddCommGroup M] [Module R M] (A : M ≃L[R] M) : (A : M →L[R] M).det ≠ 0 := by
  rw [A.det_coe]
  exact A.toLinearEquiv.isUnit_det'.ne_zero

section Relative

variable {R M N : Type*} [CommRing R] [TopologicalSpace M] [AddCommGroup M] [Module R M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N]

/-- Determinants relative to equivalences `M ≃L[R] N` multiply: comparing `S` with `T` is
comparing `U` with `T` and then `S` with `U`. -/
theorem det_symm_comp_mul_det_symm_comp (T U : M ≃L[R] N) (S : M →L[R] N) :
    ((T.symm : N →L[R] M).comp (U : M →L[R] N)).det * ((U.symm : N →L[R] M).comp S).det =
      ((T.symm : N →L[R] M).comp S).det := by
  have h : ((T.symm : N →L[R] M).comp (U : M →L[R] N)).comp ((U.symm : N →L[R] M).comp S) =
      (T.symm : N →L[R] M).comp S := by
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc _ (U.symm : N →L[R] M),
      U.coe_comp_coe_symm, ContinuousLinearMap.id_comp]
  rw [← h]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]

/-- The determinant of an endomorphism `S` is that of an automorphism `T` times the determinant of
`S` relative to `T`. -/
theorem det_mul_det_symm_comp (T : M ≃L[R] M) (S : M →L[R] M) :
    (T : M →L[R] M).det * ((T.symm : M →L[R] M).comp S).det = S.det := by
  rw [← ContinuousLinearMap.det_comp, ← ContinuousLinearMap.comp_assoc, T.coe_comp_coe_symm,
    ContinuousLinearMap.id_comp]

/-- The determinant of `S : M → N` relative to `T : M ≃L[R] N` is multiplicative under composition
with endomorphisms on either side: for `A : M →L[R] M` and `B : N →L[R] N`, the determinant of
`B ∘ S ∘ A` relative to `T` is `det B * det (T⁻¹ ∘ S) * det A`. -/
theorem det_symm_comp_comp_comp (T : M ≃L[R] N) (B : N →L[R] N) (S : M →L[R] N)
    (A : M →L[R] M) :
    ((T.symm : N →L[R] M).comp (B.comp (S.comp A))).det =
      B.det * ((T.symm : N →L[R] M).comp S).det * A.det := by
  -- Reading `B` in `M` through `T` does not change its determinant.
  have hB : ((T.symm : N →L[R] M).comp (B.comp (T : M →L[R] N))).det = B.det :=
    ContinuousLinearMap.det_conj B T.symm
  have h : (T.symm : N →L[R] M).comp (B.comp (S.comp A)) =
      ((T.symm : N →L[R] M).comp (B.comp (T : M →L[R] N))).comp
        (((T.symm : N →L[R] M).comp S).comp A) := by
    ext v
    simp
  rw [h, ← hB]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    mul_assoc]

end Relative

variable {ι R M : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [TopologicalSpace R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul R M]

/-- The cofactor contraction identity: the trace of the cofactor transform
`det L • ∑ i, (L⁻¹)ⱼᵢ • (F' i ∘ L)` of a family `F'` of continuous linear maps is `det L` times
the trace `∑ i, F' i (Pi.single i 1)`, as
`∑ j, (L⁻¹)ⱼᵢ • L (Pi.single j 1) = L (L⁻¹ (Pi.single i 1)) = Pi.single i 1`. -/
theorem sum_cofactor_comp_apply_single (L : (ι → R) ≃L[R] (ι → R))
    (F' : ι → (ι → R) →L[R] M) :
    ∑ j, (LinearMap.det (L : (ι → R) →ₗ[R] ι → R) •
        ∑ i, L.symm (Pi.single i 1) j • (F' i).comp (L : (ι → R) →L[R] ι → R))
          (Pi.single j 1) =
      LinearMap.det (L : (ι → R) →ₗ[R] ι → R) • ∑ i, F' i (Pi.single i 1) := by
  simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- Pull the coefficients through the linear map `F' i ∘ L`, then expand `L⁻¹ (Pi.single i 1)`
  -- in the standard basis.
  calc ∑ j, L.symm (Pi.single i 1) j • F' i (L (Pi.single j 1))
      _ = F' i (L (∑ j, L.symm (Pi.single i 1) j • Pi.single j 1)) := by
        simp only [map_sum, map_smul, ContinuousLinearMap.map_smul]
      _ = F' i (Pi.single i 1) := by rw [← pi_eq_sum_univ', apply_symm_apply]

section PiDet

variable {ι R : Type*} [CommRing R]

/-- The determinant of a coordinatewise continuous linear equivalence of a finite dependent product
is the product of the component determinants. -/
@[simp]
theorem det_piCongrRight [Fintype ι] {N : ι → Type*}
    [∀ i, TopologicalSpace (N i)] [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, Module.Free R (N i)] [∀ i, Module.Finite R (N i)] (e : ∀ i, N i ≃L[R] N i) :
    LinearMap.det (piCongrRight e : ((i : ι) → N i) →ₗ[R] (i : ι) → N i) =
      ∏ i, LinearMap.det (e i : N i →ₗ[R] N i) := by
  have h : (piCongrRight e : ((i : ι) → N i) →ₗ[R] (i : ι) → N i) =
      LinearMap.piMap fun i ↦ (e i : N i →ₗ[R] N i) := by
    ext x i
    simp
  rw [h, LinearMap.det_piMap]

/-- Negating the `k`-th factor of a finite dependent product has determinant
`(-1) ^ finrank R (N k)`. -/
theorem det_negCoord [Finite ι] [DecidableEq ι] {N : ι → Type*}
    [∀ i, TopologicalSpace (N i)] [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, ContinuousNeg (N i)] [∀ i, Module.Free R (N i)] [∀ i, Module.Finite R (N i)] (k : ι) :
    LinearMap.det (negCoord R (Q := N) k : ((i : ι) → N i) →ₗ[R] (i : ι) → N i) =
      (-1 : R) ^ Module.finrank R (N k) := by
  cases nonempty_fintype ι
  rw [negCoord_def, det_piCongrRight, Finset.prod_eq_single k]
  · rw [Function.update_self]
    have hneg : ((neg R : N k ≃L[R] N k) : N k →ₗ[R] N k) = -LinearMap.id := by
      ext x
      simp
    rw [hneg, ← neg_one_smul R (LinearMap.id : N k →ₗ[R] N k), LinearMap.det_smul,
      LinearMap.det_id, mul_one]
  · intro i _ hik
    rw [Function.update_of_ne hik]
    have hid : (ContinuousLinearEquiv.refl R (N i) : N i →ₗ[R] N i) = LinearMap.id := by ext; simp
    rw [hid, LinearMap.det_id]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Negating the `k`-th coordinate of `ι → R` has determinant `-1`. -/
@[simp]
theorem det_negCoord_ring [Finite ι] [DecidableEq ι] [TopologicalSpace R] [ContinuousNeg R]
    (k : ι) :
    LinearMap.det (negCoord R (Q := fun _ : ι ↦ R) k : (ι → R) →ₗ[R] ι → R) = -1 := by
  rw [det_negCoord, CommSemiring.finrank_self, pow_one]

end PiDet

end ContinuousLinearEquiv

open ContinuousLinearMap in
/-- Near a compact set of determinant-one maps, the determinant is positive and the
normalization to determinant one moves by less than any prescribed `ε`. -/
theorem IsCompact.exists_pos_forall_dist_lt_normalizeDet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set (E →L[ℝ] E)} (hK : IsCompact K) (hdet : ∀ A ∈ K, A.det = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A, ∀ B ∈ K, dist A B < δ → 0 < A.det ∧ ‖normalizeDet A - A‖ < ε := by
  set U : Set (E →L[ℝ] E) := {A | 0 < A.det} ∩ (fun A ↦ ‖normalizeDet A - A‖) ⁻¹' Set.Iio ε
  have hUo : IsOpen U :=
    (continuousOn_normalizeDet.sub continuousOn_id).norm.isOpen_inter_preimage
      (isOpen_lt continuous_const continuous_det) isOpen_Iio
  have hKU : K ⊆ U := fun A hA ↦
    ⟨by simp [hdet A hA], by simp [normalizeDet_of_det_eq_one (hdet A hA), hε]⟩
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hUo hKU
  exact ⟨δ, hδ, fun A B hB hAB ↦ hthick (Metric.mem_thickening_iff.2 ⟨B, hB, hAB⟩)⟩

namespace TauCeti

/-- **Determinants along a family without crossings keep their sign.** If `A(x)` is a continuous
family of continuous endomorphisms of a real normed space `V`, over a preconnected space, whose
determinants never vanish, and `det A(x₀) > 0`, then `det A(x) > 0` for every `x`, by the
intermediate value theorem. -/
theorem det_pos_of_continuous_of_forall_det_ne_zero {V X : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace X] [PreconnectedSpace X] {A : X → V →L[ℝ] V}
    (hA : Continuous A) (hne : ∀ x, (A x).det ≠ 0) {x₀ : X} (h₀ : 0 < (A x₀).det) (x : X) :
    0 < (A x).det := by
  by_contra hle
  obtain ⟨y, hy⟩ := intermediate_value_univ x x₀ (ContinuousLinearMap.continuous_det.comp hA)
    ⟨not_lt.1 hle, h₀.le⟩
  exact hne y hy

end TauCeti
