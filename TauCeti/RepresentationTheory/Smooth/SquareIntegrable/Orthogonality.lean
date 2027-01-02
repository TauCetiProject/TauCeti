/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.RepresentationTheory.Smooth.SquareIntegrable.Basic
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Group.QuotientGroup
import TauCeti.RepresentationTheory.Smooth.Dual.Biduality

/-!
# Schur orthogonality for square-integrable smooth representations

Let `ρ` and `σ` be smooth complex representations of a topological group `G` on `V` and `W` that are
square-integrable modulo a normal subgroup `Z`, which acts on both through the same character. For
smooth linear forms `l` on `V` and `m` on `W`, and vectors `v` and `w`, the function
`g ↦ l (ρ(g⁻¹) v) * m (σ(g) w)` is invariant under `Z`, since the two scalars cancel, and it is
integrable on `G ⧸ Z`. No complex conjugation occurs, so the function does not change when `ρ` and
`σ` are twisted by the same character of `G`.

For fixed `v` and `m`, the integral is `l (T w)` for an intertwining map `T` from `σ` to `ρ`. So it
is zero if `ρ` and `σ` are irreducible and not equivalent: matrix coefficients of inequivalent
irreducible square-integrable representations are orthogonal. The case `ρ = σ` is treated in
`TauCeti.RepresentationTheory.Smooth.SquareIntegrable.FormalDegree`.

## Main definitions

* `Representation.coeffInvMulMod`: the function on `G ⧸ Z` induced by
  `g ↦ l (ρ(g⁻¹) v) * m (σ(g) w)`.

## Main results

* `Representation.IsIotaSquareIntegrableMod.integrable_coeffInvMulMod`: it is integrable.
* `Representation.IsIotaSquareIntegrableMod.exists_intertwiningMap_forall_apply_eq_integral`: its
  integral is `l (T w)` for an intertwining map `T`.
* `Representation.IsIotaSquareIntegrableMod.integral_coeffInvMulMod_eq_zero`: **Schur
  orthogonality** for inequivalent irreducible representations.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §2.5 and §5.2.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §10a.
-/

public section

open MeasureTheory Module TauCeti

namespace Representation

/-! ### Products of matrix coefficients on the quotient -/

section Coefficient

variable {R G V W : Type*} [CommSemiring R] [Group G] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]

/-- The function on `G ⧸ Z` induced by `g ↦ l (ρ(g⁻¹) v) * m (σ(g) w)`, if every element of the
subgroup `Z` acts on `ρ` and on `σ` by the same scalar
(`Representation.coeffInvMulMod_mk`). In general its value at a coset is the value of this function
at a chosen representative. -/
noncomputable def coeffInvMulMod (ρ : Representation R G V) (σ : Representation R G W)
    (Z : Subgroup G) (l : Dual R V) (v : V) (m : Dual R W) (w : W) : G ⧸ Z → R :=
  fun x ↦ ρ.matrixCoefficient l v x.out⁻¹ * σ.matrixCoefficient m w x.out

variable {ρ : Representation R G V} {σ : Representation R G W} {Z : Subgroup G}

/-- If every element of `Z` acts on `ρ` and on `σ` by the same scalar, the value of
`Representation.coeffInvMulMod` at the coset of `g` is `l (ρ(g⁻¹) v) * m (σ(g) w)`. -/
theorem coeffInvMulMod_mk
    (hZ : ∀ z ∈ Z, ∃ c : R, (∀ v, ρ z v = c • v) ∧ ∀ w, σ z w = c • w)
    (l : Dual R V) (v : V) (m : Dual R W) (w : W) (g : G) :
    coeffInvMulMod ρ σ Z l v m w (g : G ⧸ Z) =
      ρ.matrixCoefficient l v g⁻¹ * σ.matrixCoefficient m w g := by
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul Z g
  obtain ⟨c, hρ, hσ⟩ := hZ z z.property
  have hv : c • ρ (z : G)⁻¹ (ρ g⁻¹ v) = ρ g⁻¹ v := by rw [← hρ, self_inv_apply]
  rw [coeffInvMulMod, hz]
  simp only [matrixCoefficient_apply, mul_inv_rev, map_mul, mul_apply_eq_comp, hσ, map_smul,
    smul_eq_mul]
  rw [← mul_assoc, mul_comm _ c, ← smul_eq_mul c, ← map_smul, hv]

/-- Exchanging the two representations amounts to inverting the variable. -/
theorem coeffInvMulMod_inv [Z.Normal]
    (hZ : ∀ z ∈ Z, ∃ c : R, (∀ v, ρ z v = c • v) ∧ ∀ w, σ z w = c • w)
    (l : Dual R V) (v : V) (m : Dual R W) (w : W) (x : G ⧸ Z) :
    coeffInvMulMod ρ σ Z l v m w x⁻¹ = coeffInvMulMod σ ρ Z m w l v x := by
  have hZ' : ∀ z ∈ Z, ∃ c : R, (∀ w, σ z w = c • w) ∧ ∀ v, ρ z v = c • v := fun z hz ↦
    (hZ z hz).imp fun _ ↦ And.symm
  induction x using QuotientGroup.induction_on with
  | H g => rw [← QuotientGroup.mk_inv, coeffInvMulMod_mk hZ, coeffInvMulMod_mk hZ', inv_inv,
      mul_comm]

/-- Moving the second vector by `h` amounts to moving the first linear form by `h⁻¹` and translating
the variable by `h` on the right. -/
theorem coeffInvMulMod_apply_right [Z.Normal]
    (hZ : ∀ z ∈ Z, ∃ c : R, (∀ v, ρ z v = c • v) ∧ ∀ w, σ z w = c • w)
    (l : Dual R V) (v : V) (m : Dual R W) (w : W) (h : G) (x : G ⧸ Z) :
    coeffInvMulMod ρ σ Z l v m (σ h w) x =
      coeffInvMulMod ρ σ Z (ρ.dual h⁻¹ l) v m w (x * (h : G ⧸ Z)) := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [← QuotientGroup.mk_mul, coeffInvMulMod_mk hZ, coeffInvMulMod_mk hZ]
    simp [matrixCoefficient_apply, Dual.transpose_apply]

/-- The function at linear forms pulled back along intertwining maps `f` and `f'` is the function of
the targets at the images of the vectors. -/
theorem coeffInvMulMod_dualMap {V' W' : Type*} [AddCommMonoid V'] [Module R V'] [AddCommMonoid W']
    [Module R W'] {ρ' : Representation R G V'} {σ' : Representation R G W'}
    (f : ρ.IntertwiningMap ρ') (f' : σ.IntertwiningMap σ') (l : Dual R V') (v : V) (m : Dual R W')
    (w : W) :
    coeffInvMulMod ρ σ Z (f.dualMap l) v (f'.dualMap m) w =
      coeffInvMulMod ρ' σ' Z l (f v) m (f' w) := by
  ext x
  simp only [coeffInvMulMod, IntertwiningMap.matrixCoefficient_dualMap]

/-- Twisting both representations by the same character does not change the function. -/
@[simp]
theorem coeffInvMulMod_charTwist (χ : G →* Rˣ) (l : Dual R V) (v : V) (m : Dual R W) (w : W) :
    coeffInvMulMod (charTwist χ ρ) (charTwist χ σ) Z l v m w = coeffInvMulMod ρ σ Z l v m w := by
  ext x
  simp only [coeffInvMulMod, matrixCoefficient_apply, charTwist_apply_apply, map_smul, map_inv,
    smul_eq_mul]
  rw [mul_mul_mul_comm, Units.inv_mul, one_mul]

end Coefficient

/-! ### Integrability and orthogonality -/

namespace IsIotaSquareIntegrableMod

variable {G V W : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [MeasurableSpace G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {Z : Subgroup G} [Z.Normal]
  {μ : Measure (G ⧸ Z)} {l : Dual ℂ V} {m : Dual ℂ W}

/-- **Integrability of products of coefficients.** For two complex representations that are
square-integrable modulo a normal subgroup `Z` acting on both by the same scalars, the function
induced by `g ↦ l (ρ(g⁻¹) v) * m (σ(g) w)` is integrable on `G ⧸ Z`, for a measure invariant under
inversion and smooth linear forms `l` and `m`. -/
theorem integrable_coeffInvMulMod [MeasurableInv G] [OpensMeasurableSpace (G ⧸ Z)]
    [μ.IsInvInvariant] (hρ : IsIotaSquareIntegrableMod (RingHom.id ℂ) ρ Z μ)
    (hσ : IsIotaSquareIntegrableMod (RingHom.id ℂ) σ Z μ)
    (hZ : ∀ z ∈ Z, ∃ c : ℂ, (∀ v, ρ z v = c • v) ∧ ∀ w, σ z w = c • w)
    (hl : l ∈ ρ.dual.smoothVectors) (v : V) (hm : m ∈ σ.dual.smoothVectors) (w : W) :
    Integrable (coeffInvMulMod ρ σ Z l v m w) μ := by
  have := hσ.toIsSmooth
  have hl2 := (hρ.memLp hl v).comp_measurePreserving (Measure.measurePreserving_inv μ)
  -- The function `g ↦ l (ρ(g⁻¹) v)` is a matrix coefficient of the smooth dual.
  have hc : Continuous (coeffInvMulMod ρ σ Z l v m w) := by
    let e : Dual ℂ ρ.dual.smoothVectors.toSubmodule :=
      (Dual.eval ℂ V v).comp ρ.dual.smoothVectors.toSubmodule.subtype
    refine (QuotientGroup.isQuotientMap_mk Z).continuous_iff.2 <|
      ((ρ.smoothDual.isLocallyConstant_matrixCoefficient e ⟨l, hl⟩).continuous.mul
        (σ.isLocallyConstant_matrixCoefficient m w).continuous).congr fun g ↦ ?_
    simp [e, coeffInvMulMod_mk hZ, matrixCoefficient_apply, Dual.transpose_apply]
  refine (hl2.integrable_mul (hσ.memLp hm w)).mono' hc.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  induction x using QuotientGroup.induction_on with
  | H g => simp [coeffInvMulMod_mk hZ, ← QuotientGroup.mk_inv]

/-- **Integrals of products of coefficients are given by intertwining maps.** Let `ρ` and `σ` be
square-integrable modulo a normal subgroup `Z` acting on both by the same scalars, let `v` be a
vector of `ρ` and `m` a smooth linear form on `σ`. Then there is an intertwining map `T` from `σ` to
`ρ` such that `l (T w)` is the integral over `G ⧸ Z` of `l (ρ(g⁻¹) v) * m (σ(g) w)`, for every
smooth linear form `l` and every `w`. The measure is assumed to be invariant under inversion and
translation, and the compact open subgroups of `G` of pro-order invertible in `ℂ` to form a
neighbourhood basis of `1`, as they do in every locally profinite group. -/
theorem exists_intertwiningMap_forall_apply_eq_integral [MeasurableInv G] [MeasurableMul G]
    [OpensMeasurableSpace (G ⧸ Z)] [μ.IsInvInvariant] [μ.IsMulRightInvariant]
    (hρ : IsIotaSquareIntegrableMod (RingHom.id ℂ) ρ Z μ)
    (hσ : IsIotaSquareIntegrableMod (RingHom.id ℂ) σ Z μ) (hG : HasCofinalUnitProOrder ℂ G)
    (hZ : ∀ z ∈ Z, ∃ c : ℂ, (∀ v, ρ z v = c • v) ∧ ∀ w, σ z w = c • w)
    (v : V) (hm : m ∈ σ.dual.smoothVectors) :
    ∃ T : σ.IntertwiningMap ρ, ∀ l ∈ ρ.dual.smoothVectors, ∀ w,
      l (T w) = ∫ x, coeffInvMulMod ρ σ Z l v m w x ∂μ := by
  have := hρ.toIsAdmissible
  have := hσ.toIsSmooth
  have hint (l : ρ.dual.smoothVectors.toSubmodule) (w : W) :=
    hρ.integrable_coeffInvMulMod hσ hZ l.property v hm w
  -- The integral as a map from `W` to the linear forms on the smooth dual of `ρ`.
  let A : W →ₗ[ℂ] Dual ℂ ρ.dual.smoothVectors.toSubmodule :=
    LinearMap.mk₂ ℂ (fun w l ↦ ∫ x, coeffInvMulMod ρ σ Z (l : Dual ℂ V) v m w x ∂μ)
      (fun w w' l ↦ by
        rw [← integral_add (hint l w) (hint l w')]
        simp [coeffInvMulMod, mul_add])
      (fun c w l ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
        simp [coeffInvMulMod, mul_left_comm])
      (fun w l l' ↦ by
        rw [← integral_add (hint l w) (hint l' w)]
        simp [coeffInvMulMod, add_mul])
      (fun c w l ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
        simp [coeffInvMulMod, mul_assoc])
  let A' : σ.IntertwiningMap ρ.smoothDual.dual :=
    A.intertwiningMap_of_isIntertwiningMap _ _ fun h w ↦ LinearMap.ext fun l ↦ by
      simp only [A, LinearMap.mk₂_apply, dual_apply, Dual.transpose_apply,
        coeffInvMulMod_apply_right hZ]
      exact integral_mul_right_eq_self _ _
  -- Its values are smooth, so they are evaluations at vectors of `ρ`.
  refine ⟨(ρ.smoothBidualEquiv hG).symm.toIntertwiningMap.comp A'.liftSmoothVectors,
    fun l hl w ↦ ?_⟩
  have h := LinearMap.congr_fun (congrArg Subtype.val
    ((ρ.smoothBidualEquiv hG).apply_symm_apply (A'.liftSmoothVectors w))) ⟨l, hl⟩
  rw [IntertwiningMap.coe_liftSmoothVectors_apply, smoothBidualEquiv_apply,
    smoothDualEval_apply_coe] at h
  exact h

/-- **Schur orthogonality.** Let `ρ` and `σ` be irreducible complex representations that are
square-integrable modulo a normal subgroup `Z` acting on both by the same scalars. If they are not
equivalent, their matrix coefficients are orthogonal: for smooth linear forms `l` and `m`, the
integral over `G ⧸ Z` of `l (ρ(g⁻¹) v) * m (σ(g) w)` is zero. -/
theorem integral_coeffInvMulMod_eq_zero [MeasurableInv G] [MeasurableMul G]
    [OpensMeasurableSpace (G ⧸ Z)] [μ.IsInvInvariant] [μ.IsMulRightInvariant]
    [ρ.IsIrreducible] [σ.IsIrreducible]
    (hρ : IsIotaSquareIntegrableMod (RingHom.id ℂ) ρ Z μ)
    (hσ : IsIotaSquareIntegrableMod (RingHom.id ℂ) σ Z μ) (hG : HasCofinalUnitProOrder ℂ G)
    (hZ : ∀ z ∈ Z, ∃ c : ℂ, (∀ v, ρ z v = c • v) ∧ ∀ w, σ z w = c • w)
    (hne : IsEmpty (ρ.Equiv σ)) (hl : l ∈ ρ.dual.smoothVectors) (v : V)
    (hm : m ∈ σ.dual.smoothVectors) (w : W) :
    ∫ x, coeffInvMulMod ρ σ Z l v m w x ∂μ = 0 := by
  obtain ⟨T, hT⟩ := hρ.exists_intertwiningMap_forall_apply_eq_integral hσ hG hZ v hm
  have hT0 : T = 0 := (IsIrreducible.bijective_or_eq_zero T).resolve_left fun h ↦
    hne.false (T.ofBijective h).symm
  rw [← hT l hl w, hT0]
  simp

end IsIotaSquareIntegrableMod

end Representation
