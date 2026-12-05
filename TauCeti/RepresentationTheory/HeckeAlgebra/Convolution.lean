/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Integral
public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
public import TauCeti.RepresentationTheory.Smooth.Hecke.Action

/-!
# Convolution and the integrated action at a compact open level

Let `G` be a Hausdorff topological group, `A` a commutative semiring, `μ` an `A`-valued Haar
measure on `G` and `U` a compact open subgroup. For a test function that is invariant under
right translation by `U`, integration against `μ` is `μ(U)` times the sum over the cosets
`G ⧸ U` (`TauCeti.HaarMeasureWithValues.integral_eq_finsum_of_mul_right_invariant`): the
integrand is constant on each coset, and each coset has volume `μ(U)`. Two consequences
express the finite coset sums of the Hecke function algebra through the convolution algebra
of test functions, with the same factor `μ(U)`:

* the convolution of a right `U`-invariant test function with a left `U`-invariant one is
  `μ(U)` times the Hecke convolution `(f₁ * f₂)(x) = ∑ᶠ q : G ⧸ U, f₁ q.out * f₂ (q.out⁻¹ * x)`
  (`TauCeti.HaarMeasureWithValues.convolution_apply_eq_heckeConv`);
* the integrated action of a right `U`-invariant test function on a `U`-fixed vector of a
  smooth representation is `μ(U)` times its Hecke operator
  (`TauCeti.HaarMeasureWithValues.integratedAction_eq_heckeOp`).

At volume one (`μ(U) = 1`) the factor disappears; that is the normalization of
Bushnell–Henniart §4.2.

A Hecke function at the level `U` is sent by
`Subgroup.HeckeFunctionAlgebra.toCompactlySupported` to a test function: a Hecke function is
invariant under right translation by `U` and supported on finitely many cosets, so the
correspondence between right `U`-invariant test functions and finitely supported functions
on `G ⧸ U` sends it to a locally constant function with compact support. The map preserves
zero, addition and scalar multiplication, is injective, and sends `1` to the indicator of
`U`; it sends Hecke convolution to `μ(U)` times convolution against `μ`, and the Hecke
operator to `μ(U)` times the integrated action, with the plain convolution and integrated
action at volume one.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.1, pp. 33–34 and §4.2, pp. 35–37.
-/

public section

open Set TopologicalSpace LocallyConstant
open scoped Pointwise

namespace TauCeti

namespace HaarMeasureWithValues

variable {A G M : Type*} [CommSemiring A] [Group G] [TopologicalSpace G]

section CosetSum

variable [AddCommMonoid M] [Module A M] [IsTopologicalGroup G] [T2Space G]
  [ContinuousConstSMul G G] (μ : HaarMeasureWithValues A G) (U : OpenSubgroup G)
  (hU : IsCompact (U : Set G))

/-- **Convolution is `μ(U)` times Hecke convolution.** For a compact open subgroup `U`, a
right `U`-invariant test function `f₁` and a left `U`-invariant test function `f₂`, the
convolution of `f₁` and `f₂` against `μ` is `μ(U)` times the Hecke convolution of the
underlying functions: `(f₁ ⋆ f₂)(x) = μ(U) * ∑ᶠ q : G ⧸ U, f₁ q.out * f₂ (q.out⁻¹ * x)`. At
volume one (`μ(U) = 1`) this is the Hecke convolution itself. -/
theorem convolution_apply_eq_heckeConv
    (f₁ f₂ : compactlySupported A G A)
    (hf₁ : ∀ u ∈ U, ∀ y, (f₁ : LocallyConstant G A) (y * u) = (f₁ : LocallyConstant G A) y)
    (hf₂ : ∀ u ∈ U, ∀ y, (f₂ : LocallyConstant G A) (u * y) = (f₂ : LocallyConstant G A) y)
    (x : G) :
    (μ.convolution f₁ f₂ : LocallyConstant G A) x =
      μ (U.toCompactOpens hU) *
        (U : Subgroup G).heckeConv (f₁ : LocallyConstant G A) (f₂ : LocallyConstant G A) x := by
  classical
  have hslice : ∀ u ∈ U, ∀ y,
      (compactlySupported.sliceRight A A x (convolutionKernel f₁ f₂) : LocallyConstant G A)
          (y * u) =
        (compactlySupported.sliceRight A A x (convolutionKernel f₁ f₂) : LocallyConstant G A)
          y := by
    intro u hu y
    rw [compactlySupported.sliceRight_apply, compactlySupported.sliceRight_apply,
      convolutionKernel_apply, convolutionKernel_apply, hf₁ u hu y, mul_inv_rev,
      mul_assoc, hf₂ u⁻¹ (U.inv_mem hu) (y⁻¹ * x)]
  rw [convolution_apply, μ.integral_eq_finsum_of_mul_right_invariant U hU _ hslice,
    Subgroup.heckeConv_def, smul_eq_mul]
  congr 1
  exact finsum_congr fun q ↦ by
    rw [compactlySupported.sliceRight_apply, convolutionKernel_apply]

section Action

variable {V : Type*} [AddCommMonoid V] [Module A V] (ρ : Representation A G V) [ρ.IsSmooth]

omit [T2Space G] in
/-- **The integrated action is `μ(U)` times the Hecke operator.** For a compact open subgroup
`U`, a right `U`-invariant test function `f` and a `U`-fixed vector `v` of a smooth
representation `ρ`, the integrated action of `f` on `v` is `μ(U)` times the Hecke operator
of `f`: `∫ f(g) ρ(g) v dμ(g) = μ(U) • ∑ᶠ q : G ⧸ U, f q.out • ρ q.out v`. At volume one
(`μ(U) = 1`) this is the Hecke operator itself. -/
theorem integratedAction_eq_heckeOp
    (f : compactlySupported A G A)
    (hf : ∀ u ∈ U, ∀ y, (f : LocallyConstant G A) (y * u) = (f : LocallyConstant G A) y)
    {v : V} (hv : ∀ u ∈ U, ρ u v = v) :
    μ.integratedAction ρ f v =
      μ (U.toCompactOpens hU) • ρ.heckeOp (U : Subgroup G) (f : LocallyConstant G A) v := by
  classical
  have hInv : ∀ u ∈ U, ∀ y, (ρ.orbitIntegrand f v : LocallyConstant G V) (y * u) =
      (ρ.orbitIntegrand f v : LocallyConstant G V) y := by
    intro u hu y
    have hρ : ρ (y * u) v = ρ y v := by
      rw [map_mul, mul_apply_eq_comp, hv u hu]
    rw [Representation.orbitIntegrand_apply, Representation.orbitIntegrand_apply,
      hf u hu y, hρ]
  rw [integratedAction_apply, Representation.heckeOp_def,
    μ.integral_eq_finsum_of_mul_right_invariant U hU _ hInv]
  congr 1
  exact finsum_congr fun q ↦ Representation.orbitIntegrand_apply ρ f v q.out

end Action

end CosetSum

end HaarMeasureWithValues

end TauCeti

/-! ### Hecke functions as test functions -/

namespace Subgroup.HeckeFunctionAlgebra

open LocallyConstant

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [ContinuousConstSMul G G] (U : OpenSubgroup G) (hU : IsCompact (U : Set G))

/-- The test function of a Hecke function at a compact open level `U`: a Hecke function is
invariant under right translation by `U` and supported on finitely many cosets, so the
correspondence between right `U`-invariant test functions and finitely supported functions on
`G ⧸ U` sends it to a locally constant function with compact support. -/
noncomputable def toCompactlySupported (f : (U : Subgroup G).HeckeFunctionAlgebra A) :
    LocallyConstant.compactlySupported A G A :=
  ⟨(LocallyConstant.compactlySupportedRightInvariantEquiv U hU).symm
      (Finsupp.ofSupportFinite (fun q ↦ f q.out) (by
      simpa only [Function.support] using f.isHeckeFunction.finite_support)),
    LocallyConstant.compactlySupportedRightInvariant_le_compactlySupported _
      ((LocallyConstant.compactlySupportedRightInvariantEquiv U hU).symm _).property⟩

omit [T2Space G] [ContinuousConstSMul G G] in
/-- The test function of a Hecke function takes the same values as the Hecke function. -/
@[simp]
theorem toCompactlySupported_apply (f : (U : Subgroup G).HeckeFunctionAlgebra A) (x : G) :
    (f.toCompactlySupported U hU : LocallyConstant G A) x = f x := by
  rw [toCompactlySupported, LocallyConstant.compactlySupportedRightInvariantEquiv_symm_apply,
    Finsupp.ofSupportFinite_coe]
  exact apply_out f x

omit [T2Space G] [ContinuousConstSMul G G] in
/-- The test function of a Hecke function is invariant under right translation by `U`. -/
theorem toCompactlySupported_mul_right (f : (U : Subgroup G).HeckeFunctionAlgebra A)
    {u : G} (hu : u ∈ U) (y : G) :
    (f.toCompactlySupported U hU : LocallyConstant G A) (y * u) =
      (f.toCompactlySupported U hU : LocallyConstant G A) y := by
  rw [toCompactlySupported_apply, toCompactlySupported_apply]
  exact f.isHeckeFunction.mul_right y hu

omit [T2Space G] [ContinuousConstSMul G G] in
/-- The test function of a Hecke function is invariant under left translation by `U`. -/
theorem toCompactlySupported_mul_left (f : (U : Subgroup G).HeckeFunctionAlgebra A)
    {u : G} (hu : u ∈ U) (y : G) :
    (f.toCompactlySupported U hU : LocallyConstant G A) (u * y) =
      (f.toCompactlySupported U hU : LocallyConstant G A) y := by
  rw [toCompactlySupported_apply, toCompactlySupported_apply]
  exact f.isHeckeFunction.mul_left y hu

omit [T2Space G] [ContinuousConstSMul G G] in
/-- The test function of the zero Hecke function is zero. -/
@[simp]
theorem toCompactlySupported_zero :
    (0 : (U : Subgroup G).HeckeFunctionAlgebra A).toCompactlySupported U hU = 0 := by
  ext x
  simp [toCompactlySupported_apply]

omit [T2Space G] [ContinuousConstSMul G G] in
/-- The test function of a sum of Hecke functions is the sum of their test functions. -/
@[simp]
theorem toCompactlySupported_add (f f' : (U : Subgroup G).HeckeFunctionAlgebra A) :
    (f + f').toCompactlySupported U hU =
      f.toCompactlySupported U hU + f'.toCompactlySupported U hU := by
  ext x
  simp [toCompactlySupported_apply]

omit [T2Space G] [ContinuousConstSMul G G] in
/-- The test function of a scalar multiple of a Hecke function is the scalar multiple of its
test function. -/
@[simp]
theorem toCompactlySupported_smul (c : A) (f : (U : Subgroup G).HeckeFunctionAlgebra A) :
    (c • f).toCompactlySupported U hU = c • f.toCompactlySupported U hU := by
  ext x
  simp [toCompactlySupported_apply]

omit [T2Space G] [ContinuousConstSMul G G] in
/-- A Hecke function is determined by its test function. -/
theorem toCompactlySupported_injective :
    Function.Injective (toCompactlySupported (A := A) U hU) := by
  intro f f' h
  ext x
  have hx : (f.toCompactlySupported U hU : LocallyConstant G A) x =
      (f'.toCompactlySupported U hU : LocallyConstant G A) x := by rw [h]
  rwa [toCompactlySupported_apply, toCompactlySupported_apply] at hx

omit [ContinuousConstSMul G G] in
/-- The test function of the unit Hecke function is the indicator of `U`. -/
theorem toCompactlySupported_one :
    (1 : (U : Subgroup G).HeckeFunctionAlgebra A).toCompactlySupported U hU =
      (⟨compactOpenIndicator (U.toCompactOpens hU) (1 : A),
        compactOpenIndicator_mem_compactlySupported _ 1⟩ :
        LocallyConstant.compactlySupported A G A) := by
  ext x
  rw [toCompactlySupported_apply, coe_one, coe_compactOpenIndicator]
  by_cases hx : x ∈ ((U : Subgroup G) : Set G)
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (U.mem_toCompactOpens.2 hx),
      Pi.one_apply]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem
      (fun h ↦ hx (U.mem_toCompactOpens.1 h))]

/-- **Hecke convolution is `μ(U)` times convolution.** For a compact open subgroup `U`,
convolution against `μ` of the test functions of two Hecke functions at level `U` is `μ(U)`
times the test function of their product in the Hecke function algebra. -/
theorem convolution_toCompactlySupported (μ : TauCeti.HaarMeasureWithValues A G)
    (f f' : (U : Subgroup G).HeckeFunctionAlgebra A) :
    μ.convolution (f.toCompactlySupported U hU) (f'.toCompactlySupported U hU) =
      μ (U.toCompactOpens hU) • (f * f').toCompactlySupported U hU := by
  classical
  have hRHS : ∀ x : G, ((μ (U.toCompactOpens hU) • (f * f').toCompactlySupported U hU :
        LocallyConstant.compactlySupported A G A) : LocallyConstant G A) x =
      μ (U.toCompactOpens hU) * ∑ᶠ q : G ⧸ (U : Subgroup G), f q.out * f' (q.out⁻¹ * x) :=
    fun x ↦ by
      rw [SetLike.val_smul, LocallyConstant.coe_smul, Pi.smul_apply, smul_eq_mul,
        toCompactlySupported_apply, mul_apply]
  ext x
  rw [hRHS, μ.convolution_apply_eq_heckeConv U hU _ _
    (fun u hu y ↦ toCompactlySupported_mul_right U hU f hu y)
    (fun u hu y ↦ toCompactlySupported_mul_left U hU f' hu y), Subgroup.heckeConv_def]
  congr 1
  exact finsum_congr fun q ↦ by
    rw [toCompactlySupported_apply, toCompactlySupported_apply]

/-- **Hecke convolution is convolution at volume one.** For a compact open subgroup `U` with
`μ(U) = 1`, convolution against `μ` of the test functions of two Hecke functions at level `U`
is the test function of their product in the Hecke function algebra. -/
theorem convolution_toCompactlySupported_of_volume_one
    (μ : TauCeti.HaarMeasureWithValues A G) (hμ : μ (U.toCompactOpens hU) = 1)
    (f f' : (U : Subgroup G).HeckeFunctionAlgebra A) :
    μ.convolution (f.toCompactlySupported U hU) (f'.toCompactlySupported U hU) =
      (f * f').toCompactlySupported U hU := by
  rw [convolution_toCompactlySupported U hU μ f f', hμ, one_smul]

omit [T2Space G] in
/-- **The Hecke operator is `μ(U)` times the integrated action.** For a compact open subgroup
`U`, a smooth representation `ρ` and a `U`-fixed vector `v`, the integrated action of the
test function of a Hecke function `f` at level `U` on `v` is `μ(U)` times the Hecke operator
of `f`. -/
theorem integratedAction_toCompactlySupported (μ : TauCeti.HaarMeasureWithValues A G)
    {V : Type*} [AddCommMonoid V] [Module A V]
    (ρ : Representation A G V) [ρ.IsSmooth] (f : (U : Subgroup G).HeckeFunctionAlgebra A)
    {v : V} (hv : ∀ u ∈ U, ρ u v = v) :
    μ.integratedAction ρ (f.toCompactlySupported U hU) v =
      μ (U.toCompactOpens hU) • ρ.heckeOp (U : Subgroup G) f v := by
  classical
  rw [μ.integratedAction_eq_heckeOp U hU ρ _
    (fun u hu y ↦ toCompactlySupported_mul_right U hU f hu y) hv, Representation.heckeOp_def,
    Representation.heckeOp_def]
  congr 1
  exact finsum_congr fun q ↦ by rw [toCompactlySupported_apply]

omit [T2Space G] in
/-- **The Hecke operator is the integrated action at volume one.** For a compact open
subgroup `U` with `μ(U) = 1`, a smooth representation `ρ` and a `U`-fixed vector `v`, the
integrated action of the test function of a Hecke function `f` at level `U` on `v` is the
Hecke operator of `f`. -/
theorem integratedAction_toCompactlySupported_of_volume_one
    (μ : TauCeti.HaarMeasureWithValues A G) (hμ : μ (U.toCompactOpens hU) = 1)
    {V : Type*} [AddCommMonoid V] [Module A V]
    (ρ : Representation A G V) [ρ.IsSmooth] (f : (U : Subgroup G).HeckeFunctionAlgebra A)
    {v : V} (hv : ∀ u ∈ U, ρ u v = v) :
    μ.integratedAction ρ (f.toCompactlySupported U hU) v =
      ρ.heckeOp (U : Subgroup G) f v := by
  rw [integratedAction_toCompactlySupported U hU μ ρ f hv, hμ, one_smul]

end Subgroup.HeckeFunctionAlgebra
