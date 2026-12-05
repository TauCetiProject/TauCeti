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
# Convolution and the integrated action at a level of volume one

Let `G` be a Hausdorff topological group, `A` a commutative semiring, `μ` an `A`-valued Haar
measure on `G` and `U` a compact open subgroup with `μ(U) = 1`. For a test function that is
invariant under right translation by `U`, integration against `μ` is the sum over the cosets
`G ⧸ U`: the integrand is constant on each coset, and each coset has volume `1`. Two
consequences identify the finite coset sums of the Hecke function algebra with the convolution
algebra of test functions:

* the convolution of a right `U`-invariant test function with a left `U`-invariant one is the
  Hecke convolution `(f₁ * f₂)(x) = ∑ᶠ q : G ⧸ U, f₁ q.out * f₂ (q.out⁻¹ * x)`
  (`TauCeti.HaarMeasureWithValues.convolution_apply_eq_heckeConv`);
* the integrated action of a right `U`-invariant test function on a `U`-fixed vector of a
  smooth representation is its Hecke operator
  (`TauCeti.HaarMeasureWithValues.integratedAction_eq_heckeOp`).

A Hecke function at the level `U` is, through the identification of right `U`-invariant test
functions with finitely supported functions on `G ⧸ U`, a test function
(`Subgroup.HeckeFunctionAlgebra.toCompactlySupported`); under this identification Hecke
convolution is convolution against `μ` and the Hecke operator is the integrated action.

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

omit [T2Space G] in
/-- **Integration is a coset sum at volume one.** For a compact open subgroup `U` with
`μ(U) = 1` and a test function `F` invariant under right translation by `U`, the integral of
`F` against `μ` is the sum of its values at the chosen coset representatives:
`∫ F dμ = ∑ᶠ q : G ⧸ U, F q.out`. -/
theorem integral_eq_finsum_of_mul_right_invariant (hμ : μ (U.toCompactOpens hU) = 1)
    (F : compactlySupported A G M)
    (hF : ∀ u ∈ U, ∀ y, (F : LocallyConstant G M) (y * u) = (F : LocallyConstant G M) y) :
    μ.integral F = ∑ᶠ q : G ⧸ (U : Subgroup G), (F : LocallyConstant G M) q.out := by
  classical
  let F' : compactlySupportedRightInvariant A M (U : Subgroup G) :=
    ⟨(F : LocallyConstant G M), by
      rw [LocallyConstant.mem_compactlySupportedRightInvariant]
      exact ⟨LocallyConstant.mem_compactlySupported.1 F.property,
        fun u hu y ↦ hF u hu y⟩⟩
  have hFF : (⟨F', compactlySupportedRightInvariant_le_compactlySupported _ F'.property⟩ :
      compactlySupported A G M) = F :=
    Subtype.ext rfl
  have hφ : ∀ q : G ⧸ (U : Subgroup G),
      (compactlySupportedRightInvariantEquiv U hU F') q =
        (F : LocallyConstant G M) q.out := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [compactlySupportedRightInvariantEquiv_apply_mk]
    exact (QuotientGroup.apply_out_mk (fun g k hk ↦ hF k hk g) x).symm
  have key := μ.integral_eq_smul_sum U hU F'
  rw [hFF, hμ, one_smul] at key
  have hsum : (compactlySupportedRightInvariantEquiv U hU F').sum (fun _ m ↦ m) =
      ∑ q ∈ (compactlySupportedRightInvariantEquiv U hU F').support,
        (F : LocallyConstant G M) q.out :=
    Finset.sum_congr rfl fun q _ ↦ hφ q
  rw [key, hsum]
  exact (finsum_eq_sum_of_support_subset _ (fun q hq ↦ by
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hφ]
    exact Function.mem_support.1 hq)).symm

/-- **Convolution at volume one is Hecke convolution.** For a compact open subgroup `U` with
`μ(U) = 1`, a right `U`-invariant test function `f₁` and a left `U`-invariant test function
`f₂`, the convolution of `f₁` and `f₂` against `μ` is the Hecke convolution of the underlying
functions: `(f₁ ⋆ f₂)(x) = ∑ᶠ q : G ⧸ U, f₁ q.out * f₂ (q.out⁻¹ * x)`. -/
theorem convolution_apply_eq_heckeConv (hμ : μ (U.toCompactOpens hU) = 1)
    (f₁ f₂ : compactlySupported A G A)
    (hf₁ : ∀ u ∈ U, ∀ y, (f₁ : LocallyConstant G A) (y * u) = (f₁ : LocallyConstant G A) y)
    (hf₂ : ∀ u ∈ U, ∀ y, (f₂ : LocallyConstant G A) (u * y) = (f₂ : LocallyConstant G A) y)
    (x : G) :
    (μ.convolution f₁ f₂ : LocallyConstant G A) x =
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
  rw [convolution_apply, μ.integral_eq_finsum_of_mul_right_invariant U hU hμ _ hslice,
    Subgroup.heckeConv_def]
  exact finsum_congr fun q ↦ by
    rw [compactlySupported.sliceRight_apply, convolutionKernel_apply]

section Action

variable {V : Type*} [AddCommMonoid V] [Module A V] (ρ : Representation A G V) [ρ.IsSmooth]

omit [T2Space G] in
/-- **The integrated action at volume one is the Hecke operator.** For a compact open subgroup
`U` with `μ(U) = 1`, a right `U`-invariant test function `f` and a `U`-fixed vector `v` of a
smooth representation `ρ`, the integrated action of `f` on `v` is the Hecke operator of `f`:
`∫ f(g) ρ(g) v dμ(g) = ∑ᶠ q : G ⧸ U, f q.out • ρ q.out v`. -/
theorem integratedAction_eq_heckeOp (hμ : μ (U.toCompactOpens hU) = 1)
    (f : compactlySupported A G A)
    (hf : ∀ u ∈ U, ∀ y, (f : LocallyConstant G A) (y * u) = (f : LocallyConstant G A) y)
    {v : V} (hv : ∀ u ∈ U, ρ u v = v) :
    μ.integratedAction ρ f v = ρ.heckeOp (U : Subgroup G) (f : LocallyConstant G A) v := by
  classical
  have hInv : ∀ u ∈ U, ∀ y, (ρ.orbitIntegrand f v : LocallyConstant G V) (y * u) =
      (ρ.orbitIntegrand f v : LocallyConstant G V) y := by
    intro u hu y
    have hρ : ρ (y * u) v = ρ y v := by
      rw [map_mul, mul_apply_eq_comp, hv u hu]
    rw [Representation.orbitIntegrand_apply, Representation.orbitIntegrand_apply,
      hf u hu y, hρ]
  rw [integratedAction_apply, Representation.heckeOp_def,
    μ.integral_eq_finsum_of_mul_right_invariant U hU hμ _ hInv]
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
identification of right `U`-invariant test functions with finitely supported functions on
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

/-- **Hecke convolution is convolution at volume one.** For a compact open subgroup `U` with
`μ(U) = 1`, convolution against `μ` of the test functions of two Hecke functions at level `U`
is the test function of their product in the Hecke function algebra. -/
theorem convolution_toCompactlySupported (μ : TauCeti.HaarMeasureWithValues A G)
    (hμ : μ (U.toCompactOpens hU) = 1) (f f' : (U : Subgroup G).HeckeFunctionAlgebra A) :
    μ.convolution (f.toCompactlySupported U hU) (f'.toCompactlySupported U hU) =
      (f * f').toCompactlySupported U hU := by
  classical
  have hr : ∀ u ∈ U, ∀ y, (f.toCompactlySupported U hU : LocallyConstant G A) (y * u) =
      (f.toCompactlySupported U hU : LocallyConstant G A) y := by
    intro u hu y
    rw [toCompactlySupported_apply, toCompactlySupported_apply]
    exact f.isHeckeFunction.mul_right y hu
  have hl : ∀ u ∈ U, ∀ y, (f'.toCompactlySupported U hU : LocallyConstant G A) (u * y) =
      (f'.toCompactlySupported U hU : LocallyConstant G A) y := by
    intro u hu y
    rw [toCompactlySupported_apply, toCompactlySupported_apply]
    exact f'.isHeckeFunction.mul_left y hu
  have hRHS : ∀ x : G, ((f * f').toCompactlySupported U hU : LocallyConstant G A) x =
      ∑ᶠ q : G ⧸ (U : Subgroup G), f q.out * f' (q.out⁻¹ * x) := fun x ↦ by
    rw [toCompactlySupported_apply, mul_apply]
  ext x
  rw [hRHS, μ.convolution_apply_eq_heckeConv U hU hμ _ _ hr hl, Subgroup.heckeConv_def]
  exact finsum_congr fun q ↦ by
    rw [toCompactlySupported_apply, toCompactlySupported_apply]

omit [T2Space G] in
/-- **The Hecke operator is the integrated action at volume one.** For a compact open subgroup
`U` with `μ(U) = 1`, a smooth representation `ρ` and a `U`-fixed vector `v`, the integrated
action of the test function of a Hecke function `f` at level `U` on `v` is the Hecke operator
of `f`. -/
theorem integratedAction_toCompactlySupported (μ : TauCeti.HaarMeasureWithValues A G)
    (hμ : μ (U.toCompactOpens hU) = 1) {V : Type*} [AddCommMonoid V] [Module A V]
    (ρ : Representation A G V) [ρ.IsSmooth] (f : (U : Subgroup G).HeckeFunctionAlgebra A)
    {v : V} (hv : ∀ u ∈ U, ρ u v = v) :
    μ.integratedAction ρ (f.toCompactlySupported U hU) v =
      ρ.heckeOp (U : Subgroup G) f v := by
  classical
  have hr : ∀ u ∈ U, ∀ y, (f.toCompactlySupported U hU : LocallyConstant G A) (y * u) =
      (f.toCompactlySupported U hU : LocallyConstant G A) y := by
    intro u hu y
    rw [toCompactlySupported_apply, toCompactlySupported_apply]
    exact f.isHeckeFunction.mul_right y hu
  rw [μ.integratedAction_eq_heckeOp U hU ρ hμ _ hr hv, Representation.heckeOp_def,
    Representation.heckeOp_def]
  exact finsum_congr fun q ↦ by rw [toCompactlySupported_apply]

end Subgroup.HeckeFunctionAlgebra
