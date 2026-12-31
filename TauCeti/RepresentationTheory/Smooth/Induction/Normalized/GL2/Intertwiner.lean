/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat
public import TauCeti.NumberTheory.LocalField.RegularizedIntegral
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.GL2.PrincipalSeries
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The standard intertwining operator for the principal series of `GL₂`

Let `F` be a nonarchimedean local field with residue field of order `q`, let `χ₁`, `χ₂` be
characters of `Fˣ`, and let `I(χ₁, χ₂)` be the normalized smooth principal series of `GL₂(F)`
(`TauCeti.gl2SmoothPrincipalSeries`). Put `w = !![0, 1; 1, 0]` and `n(x) = !![1, x; 0, 1]`. The
**standard intertwining operator** is the `GL₂(F)`-equivariant map

`J : I(χ₁, χ₂) → I(χ₂, χ₁)`, `(J φ)(g) = ∫_F φ(w n(x) g) dx`.

The integral converges for all `φ` only if `|χ₁| < |χ₂|` on the elements of absolute value less than
`1`. For large `x` the integrand is `(χ₂/χ₁)(x) |x|⁻¹ χ₁(-1) φ(g)`, so for all `χ₁ ≠ χ₂` the
integral has a regularized value `TauCeti.regularizedIntegral`. We define `J` by the regularized
integral. This gives the operator for all pairs of distinct characters at once, without continuation
in a complex parameter. For `χ₁ = χ₂`, where the family of operators has a pole, `J` is zero by
convention.

On a vector `φ` fixed by `GL₂(𝒪[F])`, the operator multiplies the value at `1` by
`μ(𝒪[F]) (1 - q⁻¹ z) / (1 - z)`, where `z = χ₁(ϖ) / χ₂(ϖ)` for a uniformizer `ϖ`. This is the
rank-one formula of Gindikin and Karpelevich. For example, the factor is `3/4` for `q = 2` and
`z = -1`.

The Haar measure `μ` on `F` is arbitrary. The square root `r` of `q` in the normalization is either
of the two complex ones.

## Main definitions

* `TauCeti.gl2Intertwiner`: the standard intertwining operator `I(χ₁, χ₂) → I(χ₂, χ₁)`.

## Main results

* `TauCeti.hasCharacterTail_gl2SmoothPrincipalSeries_weyl_mul`: the behaviour of `x ↦ φ(w n(x) g)`
  for large `x`.
* `TauCeti.integrable_gl2SmoothPrincipalSeries_weyl_mul` and
  `TauCeti.gl2Intertwiner_apply_val_val_eq_integral`: in the range of convergence the integral
  converges absolutely and the operator is given by it.
* `TauCeti.gl2Intertwiner_apply_val_val_one_of_spherical`: the value on a spherical vector.
* `TauCeti.gl2Intertwiner_gl2Intertwiner_of_spherical`: the composite
  `I(χ₁, χ₂) → I(χ₂, χ₁) → I(χ₁, χ₂)` on a spherical vector.

## References

* D. Bump, *Automorphic Forms and Representations*, Cambridge Studies in Advanced Mathematics 55,
  Cambridge University Press, 1997, §§4.5–4.6.
* W. Casselman, *The unramified principal series of `p`-adic groups I. The spherical function*,
  Compositio Math. **40** (1980), 387–406, §3.
* J. Arthur, *An introduction to the trace formula*, in *Harmonic Analysis, the Trace Formula, and
  Shimura Varieties*, Clay Math. Proc. **4** (2005), §§7, 21.
-/

public section

noncomputable section

open HeckeRing.GLn MeasureTheory Representation ValuativeRel Filter Topology
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped MatrixGroups

namespace TauCeti

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℂˣ} {χ₁ χ₂ : Fˣ →* ℂˣ}

/-- `|x|⁻¹ = (r ^ v(x))²` for a square root `r` of `q`. -/
private theorem inv_normalizedAbsoluteValue_eq (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F]) (x : Fˣ) :
    ((normalizedAbsoluteValue F x : ℚ≥0) : ℂ)⁻¹ =
      (r : ℂ) ^ (normalizedValuation F x).toAdd * (r : ℂ) ^ (normalizedValuation F x).toAdd := by
  rw [normalizedAbsoluteValue_coe, NNRat.cast_zpow, NNRat.cast_natCast, ← hr, zpow_neg, inv_inv,
    ← mul_zpow, sq]

/-! ### The integrand -/

section Integrand

variable (φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂)

/-- The function `x ↦ φ(w n(x) g)` is locally constant. -/
theorem isLocallyConstant_gl2SmoothPrincipalSeries_weyl_mul (g : GL (Fin 2) F) :
    IsLocallyConstant fun x : F ↦ φ.val.val (GL2WeylElement F * upperRightHom x * g) :=
  (isLocallyConstant_gl2SmoothPrincipalSeries φ).comp_continuous
    ((continuous_const.mul Matrix.GeneralLinearGroup.continuous_upperRightHom).mul continuous_const)

/-- For a unit `u`, the value `φ(w n(u) g)` is
`(χ₂/χ₁)(u) |u|⁻¹ χ₁(-1) φ(w n(u⁻¹) w g)`: this is the covariance of `φ` for the factorization of
`w n(u)` as an upper triangular matrix times `w n(u⁻¹) w`. -/
theorem gl2SmoothPrincipalSeries_weyl_mul_units (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    (g : GL (Fin 2) F)
    (u : Fˣ) :
    φ.val.val (GL2WeylElement F * upperRightHom (u : F) * g) =
      (((χ₂ / χ₁) u : ℂ) * ((normalizedAbsoluteValue F u : ℚ≥0) : ℂ)⁻¹) *
        ((χ₁ (-1) : ℂ) * φ.val.val
          (GL2WeylElement F * upperRightHom ((u⁻¹ : Fˣ) : F) * (GL2WeylElement F * g))) := by
  have hv : (normalizedValuation F (-u⁻¹)).toAdd = -(normalizedValuation F u).toAdd := by
    rw [normalizedValuation_neg, map_inv, toAdd_inv]
  have hχ : χ₁ (-u⁻¹) = χ₁ (-1) * (χ₁ u)⁻¹ := by rw [← map_inv, ← map_mul, neg_one_mul]
  rw [GL2Borel.weyl_mul_upperRightHom, mul_assoc, gl2SmoothPrincipalSeries_val_val_mk_mul,
    inv_normalizedAbsoluteValue_eq hr, hv, hχ, sub_neg_eq_add, zpow_add, div_apply, div_eq_mul_inv,
    mul_assoc (GL2WeylElement F * _)]
  generalize φ.val.val (GL2WeylElement F * upperRightHom ((u⁻¹ : Fˣ) : F) *
    (GL2WeylElement F * g)) = y
  push_cast
  ring

/-- **The integrand near infinity**: `φ(w n(x) g) = (χ₂/χ₁)(x) |x|⁻¹ χ₁(-1) φ(g)` for all `x`
outside a compact subset of `F`. -/
theorem hasCharacterTail_gl2SmoothPrincipalSeries_weyl_mul (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    (g : GL (Fin 2) F) :
    HasCharacterTail (χ₂ / χ₁) ((χ₁ (-1) : ℂ) * φ.val.val g)
      fun x : F ↦ φ.val.val (GL2WeylElement F * upperRightHom x * g) := by
  have hloc : IsLocallyConstant fun y : F ↦
      (χ₁ (-1) : ℂ) * φ.val.val (GL2WeylElement F * upperRightHom y * (GL2WeylElement F * g)) :=
    (isLocallyConstant_gl2SmoothPrincipalSeries_weyl_mul φ (GL2WeylElement F * g)).comp _
  refine .of_inv ((hloc.eventually_eq 0).mono fun y hy ↦ hy.trans ?_)
    (gl2SmoothPrincipalSeries_weyl_mul_units φ hr g)
  rw [AddChar.map_zero_eq_one, mul_one, ← mul_assoc, gl2WeylElement_mul_self, one_mul]

end Integrand

/-! ### The operator -/

section Operator

variable [MeasurableSpace F] [BorelSpace F]

/-- The regularized integral of `φ(w n(x) g)` transforms under the Borel subgroup by the inducing
character of `I(χ₂, χ₁)`. -/
private theorem regularizedIntegral_gl2SmoothPrincipalSeries_mk_mul
    (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F]) (μ : Measure F) [μ.IsAddHaarMeasure]
    (φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂) (a d : Fˣ) (b : F) (g : GL (Fin 2) F) :
    regularizedIntegral (χ₂ / χ₁) μ (fun x ↦
        φ.val.val (GL2WeylElement F * upperRightHom x * (GL2Borel.mk a d b * g))) =
      ((χ₂ a * χ₁ d * r ^ ((normalizedValuation F d).toAdd - (normalizedValuation F a).toAdd) :
        ℂˣ) : ℂ) * regularizedIntegral (χ₂ / χ₁) μ fun x ↦
          φ.val.val (GL2WeylElement F * upperRightHom x * g) := by
  set f : F → ℂ := fun x ↦ φ.val.val (GL2WeylElement F * upperRightHom x * g)
  set t : F := (a⁻¹ : Fˣ) * b with ht
  -- The integrand at `!![a, b; 0, d] * g` is an affine substitution in the integrand at `g`.
  have hx (x : F) : ((a⁻¹ : Fˣ) : F) * (b + x * d) = ((a⁻¹ * d : Fˣ) : F) * x + t := by
    rw [ht, Units.val_mul]
    ring
  have h (x : F) : φ.val.val (GL2WeylElement F * upperRightHom x * (GL2Borel.mk a d b * g)) =
      ((χ₁ d * χ₂ a * r ^ ((normalizedValuation F a).toAdd - (normalizedValuation F d).toAdd) :
        ℂˣ) : ℂ) • f (((a⁻¹ * d : Fˣ) : F) * x + t) := by
    rw [← mul_assoc, GL2Borel.weyl_mul_upperRightHom_mul_mk, mul_assoc,
      gl2SmoothPrincipalSeries_val_val_mk_mul, smul_eq_mul, hx]
  simp only [h]
  rw [regularizedIntegral_const_smul,
    regularizedIntegral_comp_mul_left (f := fun x ↦ f (x + t)) (a⁻¹ * d),
    (hasCharacterTail_gl2SmoothPrincipalSeries_weyl_mul φ hr g).regularizedIntegral_comp_add_right
      (isLocallyConstant_gl2SmoothPrincipalSeries_weyl_mul φ g).continuous,
    inv_normalizedAbsoluteValue_eq hr, smul_eq_mul, smul_eq_mul, ← mul_assoc, map_mul, map_inv,
    toAdd_mul, toAdd_inv]
  generalize (normalizedValuation F a).toAdd = m
  generalize (normalizedValuation F d).toAdd = n
  have hz : (r : ℂ) ^ (m - n) * ((r : ℂ) ^ (-m + n) * (r : ℂ) ^ (-m + n)) = (r : ℂ) ^ (n - m) := by
    rw [← zpow_add₀ r.ne_zero, ← zpow_add₀ r.ne_zero]
    congr 1
    ring
  push_cast
  rw [← hz]
  ring

variable (χ₁ χ₂) in
/-- **The standard intertwining operator** `J : I(χ₁, χ₂) → I(χ₂, χ₁)` of `GL₂(F)`, for characters
`χ₁ ≠ χ₂`: `(J φ)(g)` is the regularized integral over `x ∈ F` of `φ(w n(x) g)`. It is the
convergent integral when `|χ₁| < |χ₂|` on the elements of absolute value less than `1`
(`TauCeti.gl2Intertwiner_apply_val_val_eq_integral`). For `χ₁ = χ₂` it is zero by convention. -/
def gl2Intertwiner (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F]) (μ : Measure F) [μ.IsAddHaarMeasure] :
    (gl2SmoothPrincipalSeries r χ₁ χ₂).IntertwiningMap (gl2SmoothPrincipalSeries r χ₂ χ₁) :=
  IntertwiningMap.liftSmoothVectors
    { toFun φ := ⟨fun g ↦ regularizedIntegral (χ₂ / χ₁) μ fun x ↦
        φ.val.val (GL2WeylElement F * upperRightHom x * g), mem_coindV.2 fun p g ↦ by
          obtain ⟨p, hp⟩ := p
          obtain ⟨a, d, b, rfl⟩ := GL2Borel.mem_iff_exists_mk.1 hp
          rw [ofLinearCharacter_apply, gl2InducingChar_mk]
          exact regularizedIntegral_gl2SmoothPrincipalSeries_mk_mul hr μ φ a d b g⟩
      map_add' φ φ' := by
        ext g
        exact (hasCharacterTail_gl2SmoothPrincipalSeries_weyl_mul φ hr g).regularizedIntegral_add
          (hasCharacterTail_gl2SmoothPrincipalSeries_weyl_mul φ' hr g)
          (isLocallyConstant_gl2SmoothPrincipalSeries_weyl_mul φ g).continuous
          (isLocallyConstant_gl2SmoothPrincipalSeries_weyl_mul φ' g).continuous
      map_smul' z φ := by
        ext g
        exact regularizedIntegral_const_smul z
      isIntertwining' g := by
        ext φ x
        simp [mul_assoc] }

/-- The value of the standard intertwining operator, as a regularized integral. -/
theorem gl2Intertwiner_apply_val_val (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F]) (μ : Measure F)
    [μ.IsAddHaarMeasure] (φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂) (g : GL (Fin 2) F) :
    (gl2Intertwiner χ₁ χ₂ hr μ φ).val.val g = regularizedIntegral (χ₂ / χ₁) μ fun x ↦
      φ.val.val (GL2WeylElement F * upperRightHom x * g) := by
  rw [gl2Intertwiner, IntertwiningMap.coe_liftSmoothVectors_apply]
  -- What remains is the evaluation of the function in the definition.
  rfl

/-- **Absolute convergence of the intertwining integral.** If `|χ₁(a)| < |χ₂(a)|` for some `a` with
`|a| < 1`, then `x ↦ φ(w n(x) g)` is integrable. -/
theorem integrable_gl2SmoothPrincipalSeries_weyl_mul (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    (μ : Measure F) [μ.IsAddHaarMeasure] {a : Fˣ} (ha : normalizedAbsoluteValue F (a : F) < 1)
    (hχ : ‖(χ₁ a : ℂ)‖ < ‖(χ₂ a : ℂ)‖) (φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂)
    (g : GL (Fin 2) F) :
    Integrable (fun x ↦ φ.val.val (GL2WeylElement F * upperRightHom x * g)) μ := by
  refine (hasCharacterTail_gl2SmoothPrincipalSeries_weyl_mul φ hr g).integrable
    (isLocallyConstant_gl2SmoothPrincipalSeries_weyl_mul φ g).continuous ha ?_
  rwa [div_apply, Units.val_div_eq_div_val, norm_div, one_lt_div (norm_pos_iff.2 (χ₁ a).ne_zero)]

/-- **The intertwining operator in the range of convergence.** If `|χ₁(a)| < |χ₂(a)|` for some `a`
with `|a| < 1`, then `(J φ)(g) = ∫_F φ(w n(x) g) dx`. -/
theorem gl2Intertwiner_apply_val_val_eq_integral (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F]) (μ : Measure F)
    [μ.IsAddHaarMeasure] {a : Fˣ} (ha : normalizedAbsoluteValue F (a : F) < 1)
    (hχ : ‖(χ₁ a : ℂ)‖ < ‖(χ₂ a : ℂ)‖) (φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂)
    (g : GL (Fin 2) F) :
    (gl2Intertwiner χ₁ χ₂ hr μ φ).val.val g =
      ∫ x, φ.val.val (GL2WeylElement F * upperRightHom x * g) ∂μ := by
  have hne : χ₂ / χ₁ ≠ 1 := fun h ↦ hχ.ne (by rw [(div_eq_one.1 h : χ₂ = χ₁)])
  rw [gl2Intertwiner_apply_val_val, regularizedIntegral_eq_integral hne
    (integrable_gl2SmoothPrincipalSeries_weyl_mul hr μ ha hχ φ g)]

/-- For `χ₁ = χ₂` the operator is zero by convention. -/
@[simp]
theorem gl2Intertwiner_self (χ : Fˣ →* ℂˣ) (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F]) (μ : Measure F)
    [μ.IsAddHaarMeasure] : gl2Intertwiner χ χ hr μ = 0 := by
  refine IntertwiningMap.ext <| LinearMap.ext fun φ ↦ Subtype.ext <| Subtype.ext <|
    funext fun g ↦ (gl2Intertwiner_apply_val_val hr μ φ g).trans ?_
  rw [show χ / χ = 1 from div_self' χ, regularizedIntegral_one]
  -- The right side is the value at `g` of the zero function.
  rfl

end Operator

/-! ### The spherical vector -/

section Spherical

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- For `x ∈ 𝒪[F]`, the matrix `w n(x)` lies in `GL₂(𝒪[F])`. -/
private theorem weyl_mul_upperRightHom_mem_integralGL {x : F} (hx : x ∈ 𝒪[F]) :
    GL2WeylElement F * upperRightHom x ∈ integralGL 𝒪[F] F (Fin 2) := by
  have hx' : algebraMap 𝒪[F] F ⟨x, hx⟩ = x := rfl
  refine mem_integralGL_iff.2 ⟨!![0, 1; 1, ⟨x, hx⟩], by simp [Matrix.det_fin_two], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperRightHom, Matrix.mul_apply, Fin.sum_univ_two, hx']

/-- For a spherical vector `φ`, the function `x ↦ φ(w n(x))` is equal to its tail on the elements
`u` with `v(u) ≤ 0`. -/
private theorem val_val_weyl_mul_units_of_spherical (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    {φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂}
    (hφ : integralGL 𝒪[F] F (Fin 2) ≤ (gl2SmoothPrincipalSeries r χ₁ χ₂).stabilizer φ) {u : Fˣ}
    (hu : (normalizedValuation F u).toAdd ≤ 0) :
    φ.val.val (GL2WeylElement F * upperRightHom (u : F) * 1) =
      ((χ₂ / χ₁) u : ℂ) * ((normalizedAbsoluteValue F u : ℚ≥0) : ℂ)⁻¹ * φ.val.val 1 := by
  have hw : GL2WeylElement F * 1 ∈ integralGL 𝒪[F] F (Fin 2) := by
    simpa using weyl_mul_upperRightHom_mem_integralGL (zero_mem 𝒪[F])
  have hneg : (χ₁ (-1) : ℂ) * φ.val.val 1 = φ.val.val 1 := by
    simpa using gl2SmoothPrincipalSeries_mul_val_val_one_of_spherical hφ (a := -1) (d := 1)
      (by simp) (one_mem _)
  have hu' : ((u⁻¹ : Fˣ) : F) ∈ 𝒪[F] := by
    rw [mem_integer_iff_toAdd_normalizedValuation_nonneg, map_inv, toAdd_inv]
    exact neg_nonneg.2 hu
  rw [gl2SmoothPrincipalSeries_weyl_mul_units φ hr,
    gl2SmoothPrincipalSeries_val_val_eq_of_mem_integralGL hφ
    (mul_mem (weyl_mul_upperRightHom_mem_integralGL hu') hw), hneg]

/-- For a spherical vector `φ`, the dilation difference of `x ↦ φ(w n(x))` at a uniformizer is a
multiple of the indicator function of `𝒪[F]`. -/
private theorem dilationSub_spherical (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) {φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂}
    (hφ : integralGL 𝒪[F] F (Fin 2) ≤ (gl2SmoothPrincipalSeries r χ₁ χ₂).stabilizer φ) :
    dilationSub (χ₂ / χ₁) ϖ (fun x ↦ φ.val.val (GL2WeylElement F * upperRightHom x * 1)) =
      (𝒪[F] : Set F).indicator fun _ ↦
        (1 - (Nat.card 𝓀[F] : ℂ)⁻¹ * ((χ₁ ϖ : ℂ) / χ₂ ϖ)) * φ.val.val 1 := by
  have hϖv : (normalizedValuation F ϖ).toAdd = 1 := by rw [(isUniformizer_def ϖ).1 hϖ, toAdd_ofAdd]
  have hϖq : ((normalizedAbsoluteValue F ϖ : ℚ≥0) : ℂ) = (Nat.card 𝓀[F] : ℂ)⁻¹ := by
    rw [normalizedAbsoluteValue_coe, hϖv, zpow_neg_one, NNRat.cast_inv, NNRat.cast_natCast]
  have hz : (((χ₂ / χ₁) ϖ : ℂˣ) : ℂ)⁻¹ = ((χ₁ ϖ : ℂ) / χ₂ ϖ) := by
    rw [div_apply, Units.val_div_eq_div_val, inv_div]
  -- The integrand is constant on `𝒪[F]` and equal to its tail outside the maximal ideal.
  have hval {y : F} (hy : y ∈ 𝒪[F]) :
      φ.val.val (GL2WeylElement F * upperRightHom y * 1) = φ.val.val 1 := by
    rw [mul_one, gl2SmoothPrincipalSeries_val_val_eq_of_mem_integralGL hφ
      (weyl_mul_upperRightHom_mem_integralGL hy)]
  ext x
  rw [dilationSub_apply, hz, hϖq, smul_eq_mul]
  by_cases hx : x ∈ 𝒪[F]
  · have hϖ𝒪 : (ϖ : F) ∈ 𝒪[F] := by
      rw [mem_integer_iff_toAdd_normalizedValuation_nonneg, hϖv]
      exact zero_le_one
    rw [Set.indicator_of_mem hx, hval hx, hval (mul_mem hϖ𝒪 hx)]
    ring
  · have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ zero_mem _)
    lift x to Fˣ using hx0.isUnit
    have hv : (normalizedValuation F x).toAdd < 0 :=
      not_le.1 (mt (mem_integer_iff_toAdd_normalizedValuation_nonneg x).2 hx)
    have hv' : (normalizedValuation F (ϖ * x)).toAdd ≤ 0 := by
      rw [map_mul, toAdd_mul, hϖv]
      omega
    have hq : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (natCard_residueField_pos (K := F)).ne'
    rw [Set.indicator_of_notMem hx, val_val_weyl_mul_units_of_spherical hr hφ hv.le,
      ← Units.val_mul, val_val_weyl_mul_units_of_spherical hr hφ hv', ← hz, map_mul,
      Units.val_mul, Units.val_mul, map_mul, NNRat.cast_mul, hϖq, mul_inv, inv_inv]
    field_simp [((χ₂ / χ₁) ϖ).ne_zero]
    ring

/-- If `χ₁` and `χ₂` agree at one uniformizer and `I(χ₁, χ₂)` has a spherical vector which is
nonzero at `1`, then `χ₁ = χ₂`. -/
private theorem eq_of_spherical {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) (hχ : χ₁ ϖ = χ₂ ϖ)
    {φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂}
    (hφ : integralGL 𝒪[F] F (Fin 2) ≤ (gl2SmoothPrincipalSeries r χ₁ χ₂).stabilizer φ)
    (h : φ.val.val 1 ≠ 0) : χ₁ = χ₂ := by
  refine monoidHom_ext_of_isUniformizer fun π hπ ↦ ?_
  have hu : π / ϖ ∈ unitFiltration F 0 := by
    rw [mem_unitFiltration_zero, ← normalizedValuation_eq_one_iff, map_div, div_eq_one,
      (isUniformizer_def π).1 hπ, (isUniformizer_def ϖ).1 hϖ]
  have h₁ := (mul_eq_right₀ h).1
    (gl2SmoothPrincipalSeries_mul_val_val_one_of_spherical hφ hu (one_mem _))
  have h₂ := (mul_eq_right₀ h).1
    (gl2SmoothPrincipalSeries_mul_val_val_one_of_spherical hφ (one_mem _) hu)
  rw [Units.val_eq_one, map_one, mul_one, map_div, div_eq_one] at h₁
  rw [Units.val_eq_one, map_one, one_mul, map_div, div_eq_one] at h₂
  rw [h₁, h₂, hχ]

variable [MeasurableSpace F] [BorelSpace F]

/-- **The standard intertwining operator on a spherical vector.** If `φ ∈ I(χ₁, χ₂)` is fixed by
`GL₂(𝒪[F])` and `z = χ₁(ϖ) / χ₂(ϖ)` for a uniformizer `ϖ`, then
`(J φ)(1) = μ(𝒪[F]) (1 - q⁻¹ z) / (1 - z) φ(1)`. No hypothesis on the ramification of `χ₁` and
`χ₂` is needed: they are unramified if such a `φ ≠ 0` exists. For `z = 1` both sides are `0`, by the
conventions `J = 0` for `χ₁ = χ₂` and `x / 0 = 0`. -/
theorem gl2Intertwiner_apply_val_val_one_of_spherical (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    (μ : Measure F) [μ.IsAddHaarMeasure] {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    {φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂}
    (hφ : integralGL 𝒪[F] F (Fin 2) ≤ (gl2SmoothPrincipalSeries r χ₁ χ₂).stabilizer φ) :
    (gl2Intertwiner χ₁ χ₂ hr μ φ).val.val 1 = μ.real 𝒪[F] *
      ((1 - (Nat.card 𝓀[F] : ℂ)⁻¹ * ((χ₁ ϖ : ℂ) / χ₂ ϖ)) / (1 - ((χ₁ ϖ : ℂ) / χ₂ ϖ))) *
        φ.val.val 1 := by
  rcases eq_or_ne (φ.val.val 1) 0 with h0 | h0
  · have hφ0 : φ = 0 := gl2SmoothPrincipalSeries_ext_of_spherical hφ
      (fun k _ ↦ mem_stabilizer.2 (map_zero _)) h0
    subst hφ0
    rw [map_zero, h0, mul_zero]
    -- The left side is the value at `1` of the zero function.
    rfl
  rcases eq_or_ne (χ₁ ϖ) (χ₂ ϖ) with hχ | hχ
  · obtain rfl := eq_of_spherical hϖ hχ hφ h0
    rw [gl2Intertwiner_self, div_self (χ₁ ϖ).ne_zero, sub_self, div_zero, mul_zero, zero_mul]
    -- The left side is the value at `1` of the zero function.
    rfl
  have hψ : (χ₂ / χ₁) ϖ ≠ 1 := by rwa [div_apply, div_ne_one, ne_comm]
  have hψ' : (((χ₂ / χ₁) ϖ : ℂˣ) : ℂ)⁻¹ = ((χ₁ ϖ : ℂ) / χ₂ ϖ) := by
    rw [div_apply, Units.val_div_eq_div_val, inv_div]
  rw [gl2Intertwiner_apply_val_val,
    (hasCharacterTail_gl2SmoothPrincipalSeries_weyl_mul φ hr 1).regularizedIntegral_eq
      (isLocallyConstant_gl2SmoothPrincipalSeries_weyl_mul φ 1).continuous hψ,
    dilationSub_spherical hr hϖ hφ, integral_indicator_const _
      Valuation.isOpen_integer.measurableSet, hψ', Complex.real_smul, smul_eq_mul]
  ring

/-- The standard intertwining operator maps spherical vectors to spherical vectors. -/
theorem integralGL_le_stabilizer_gl2Intertwiner (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    (μ : Measure F) [μ.IsAddHaarMeasure] {φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂}
    (hφ : integralGL 𝒪[F] F (Fin 2) ≤ (gl2SmoothPrincipalSeries r χ₁ χ₂).stabilizer φ) :
    integralGL 𝒪[F] F (Fin 2) ≤
      (gl2SmoothPrincipalSeries r χ₂ χ₁).stabilizer (gl2Intertwiner χ₁ χ₂ hr μ φ) := fun k hk ↦ by
  rw [mem_stabilizer, ← IntertwiningMap.isIntertwining, mem_stabilizer.1 (hφ hk)]

/-- **The composite of the two standard intertwining operators on a spherical vector.** If
`φ ∈ I(χ₁, χ₂)` is fixed by `GL₂(𝒪[F])` and `z = χ₁(ϖ) / χ₂(ϖ)` for a uniformizer `ϖ`, then
`I(χ₁, χ₂) → I(χ₂, χ₁) → I(χ₁, χ₂)` multiplies `φ` by `μ(𝒪[F])² c(z) c(z⁻¹)`, where
`c(z) = (1 - q⁻¹ z) / (1 - z)`. For `z = 1` both sides are `0`. -/
theorem gl2Intertwiner_gl2Intertwiner_of_spherical (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    (μ : Measure F) [μ.IsAddHaarMeasure] {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    {φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂}
    (hφ : integralGL 𝒪[F] F (Fin 2) ≤ (gl2SmoothPrincipalSeries r χ₁ χ₂).stabilizer φ) :
    gl2Intertwiner χ₂ χ₁ hr μ (gl2Intertwiner χ₁ χ₂ hr μ φ) =
      ((μ.real 𝒪[F] : ℂ) ^ 2 *
        ((1 - (Nat.card 𝓀[F] : ℂ)⁻¹ * ((χ₁ ϖ : ℂ) / χ₂ ϖ)) / (1 - (χ₁ ϖ : ℂ) / χ₂ ϖ)) *
        ((1 - (Nat.card 𝓀[F] : ℂ)⁻¹ * ((χ₂ ϖ : ℂ) / χ₁ ϖ)) / (1 - (χ₂ ϖ : ℂ) / χ₁ ϖ))) • φ := by
  have hJ := integralGL_le_stabilizer_gl2Intertwiner hr μ hφ
  refine gl2SmoothPrincipalSeries_ext_of_spherical (integralGL_le_stabilizer_gl2Intertwiner hr μ hJ)
    (hφ.trans (le_stabilizer_smul _ _ φ)) ?_
  rw [gl2Intertwiner_apply_val_val_one_of_spherical hr μ hϖ hJ,
    gl2Intertwiner_apply_val_val_one_of_spherical hr μ hϖ hφ]
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

end Spherical

end TauCeti
