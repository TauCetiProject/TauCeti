/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Integral
public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
public import TauCeti.RepresentationTheory.HeckeAlgebra.GelfandTrick
public import TauCeti.RepresentationTheory.Smooth.Hecke.Action
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.RepresentationTheory.HeckeAlgebra.Level
import TauCeti.RepresentationTheory.HeckeOperator.Integral
import TauCeti.Topology.Algebra.Group.FiniteType

/-!
# Convolution and the integrated action at a compact open level

Let `G` be a Hausdorff topological group, `A` a commutative semiring, `μ` an `A`-valued Haar
measure on `G` and `U` a compact open subgroup. For a test function that is invariant under
right translation by `U`, integration against `μ` is `μ(U)` times the sum over the cosets
`G ⧸ U` (`TauCeti.HaarMeasureWithValues.integral_eq_smul_finsum_of_mul_right_invariant`): the
integrand is constant on each coset, and each coset has volume `μ(U)`. Two consequences
express the finite coset sums of the Hecke function algebra through the convolution algebra
of test functions, with the same factor `μ(U)`:

* the convolution of a right `U`-invariant test function with a left `U`-invariant one is
  `μ(U)` times the Hecke convolution `(f₁ * f₂)(x) = ∑ᶠ q : G ⧸ U, f₁ q.out * f₂ (q.out⁻¹ * x)`
  (`TauCeti.HaarMeasureWithValues.convolution_apply_eq_mul_heckeConv`);
* the integrated action of a right `U`-invariant test function on a `U`-fixed vector of a
  smooth representation is `μ(U)` times its Hecke operator
  (`TauCeti.HaarMeasureWithValues.integratedAction_eq_smul_heckeOp`).

At volume one (`μ(U) = 1`) the factor disappears; that is the normalization of
Bushnell–Henniart §4.2.

A Hecke function at the level `U` is sent by
`Subgroup.HeckeFunctionAlgebra.toCompactlySupported` to a test function: a Hecke function is
invariant under right translation by `U` and supported on finitely many cosets, so the
correspondence between right `U`-invariant test functions and finitely supported functions
on `G ⧸ U` sends it to a locally constant function with compact support. The map is bundled
as an `A`-linear map; it is injective, and sends `1` to the indicator of `U`; it respects the Hecke
structure compatibly: convolution against `μ` of two test functions is `μ(U)` times the
test function of their Hecke product, and the integrated action is `μ(U)` times the Hecke
operator, with the plain convolution and integrated action at volume one. In particular the
indicator of a double coset acts by `μ(U)` times a sum over its cosets
(`Subgroup.HeckeFunctionAlgebra.integratedAction_indicatorDoubleCoset`), and its integral is `μ(U)`
times their number (`Subgroup.HeckeFunctionAlgebra.integral_indicatorDoubleCoset`).
For an open subgroup `U` of volume one under a left-invariant measure `m`, with measurable open
sets and left translations, the Bochner integral `∫ g, f g • ρ g v ∂m` equals
`ρ.heckeOperator U.toSubgroup f v` for a Hecke function `f` at level `U` and a `U`-fixed vector `v`
in a representation `ρ` on a real Banach space
(`Subgroup.HeckeFunctionAlgebra.integral_smul_apply_eq_heckeOperator_of_volume_one`).
If `A` satisfies the strong rank condition, as every nontrivial commutative ring does, and the Hecke
functions at the level `U` form a finitely generated module, then `G` is compact
(`Subgroup.HeckeFunctionAlgebra.compactSpace_of_finite`), and likewise for the test functions that
are bi-invariant under `U`
(`Subgroup.HeckeFunctionAlgebra.compactSpace_of_finite_range_toCompactlySupported`).
The adjoint form of the integrated action, for an invariant sesquilinear pairing and an automorphism
sending every `g⁻¹` into the double coset of `g`, is
`Subgroup.IsHeckeFunction.integratedAction_adjoint_of_doubleCoset`.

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
theorem convolution_apply_eq_mul_heckeConv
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
    simp only [compactlySupported.sliceRight_apply, convolutionKernel_apply, mul_inv_rev,
      mul_assoc, hf₁ u hu, hf₂ u⁻¹ (U.inv_mem hu)]
  rw [convolution_apply, μ.integral_eq_smul_finsum_of_mul_right_invariant U hU _ hslice,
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
theorem integratedAction_eq_smul_heckeOp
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
    μ.integral_eq_smul_finsum_of_mul_right_invariant U hU _ hInv]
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

/- The finitely supported function on `G ⧸ U` attached to a Hecke function at level `U`,
as an `A`-linear map: it sends `f` to `q ↦ f q.out`. -/

private noncomputable def toFinsupp :
    (U : Subgroup G).HeckeFunctionAlgebra A →ₗ[A] (G ⧸ (U : Subgroup G) →₀ A) where
  toFun f := Finsupp.ofSupportFinite (fun q ↦ f q.out) (by
    simpa only [Function.support] using f.isHeckeFunction.finite_support)
  map_add' f f' := by
    ext q
    simp only [Finsupp.ofSupportFinite_coe, add_apply]
  map_smul' c f := by
    ext q
    simp only [Finsupp.ofSupportFinite_coe, smul_apply, RingHom.id_apply]

/-- The test function of a Hecke function at a compact open level `U`, as an `A`-linear map:
a Hecke function is invariant under right translation by `U` and supported on finitely many
cosets, so the correspondence between right `U`-invariant test functions and finitely
supported functions on `G ⧸ U` sends it to a locally constant function with compact support.
The map is the finitely supported function `q ↦ f q.out` on `G ⧸ U`, transported back along
`LocallyConstant.compactlySupportedRightInvariantEquiv` and included into the test
functions. -/
noncomputable def toCompactlySupported :
    (U : Subgroup G).HeckeFunctionAlgebra A →ₗ[A] LocallyConstant.compactlySupported A G A :=
  (Submodule.inclusion (LocallyConstant.compactlySupportedRightInvariant_le_compactlySupported
    (U : Subgroup G))).comp
    ((LocallyConstant.compactlySupportedRightInvariantEquiv U hU).symm.toLinearMap.comp
      (toFinsupp U))

omit [T2Space G] [ContinuousConstSMul G G] in
/-- The test function of a Hecke function takes the same values as the Hecke function. -/
@[simp]
theorem toCompactlySupported_apply (f : (U : Subgroup G).HeckeFunctionAlgebra A) (x : G) :
    (toCompactlySupported U hU f : LocallyConstant G A) x = f x := by
  unfold toCompactlySupported
  simp only [LinearMap.comp_apply, Submodule.coe_inclusion, LinearEquiv.coe_toLinearMap,
    toFinsupp, LinearMap.coe_mk, LocallyConstant.compactlySupportedRightInvariantEquiv_symm_apply]
  exact apply_out f x

omit [T2Space G] [ContinuousConstSMul G G] in
/-- The test function of a Hecke function is the Hecke function, as a function. -/
@[simp]
theorem coe_toCompactlySupported (f : (U : Subgroup G).HeckeFunctionAlgebra A) :
    ⇑(toCompactlySupported U hU f : LocallyConstant G A) = ⇑f :=
  funext fun x ↦ toCompactlySupported_apply U hU f x

omit [T2Space G] [ContinuousConstSMul G G] in
/-- The test function of a Hecke function is invariant under right translation by `U`. -/
theorem toCompactlySupported_mul_right (f : (U : Subgroup G).HeckeFunctionAlgebra A)
    {u : G} (hu : u ∈ U) (y : G) :
    (toCompactlySupported U hU f : LocallyConstant G A) (y * u) =
      (toCompactlySupported U hU f : LocallyConstant G A) y := by
  rw [toCompactlySupported_apply, toCompactlySupported_apply]
  exact f.isHeckeFunction.mul_right y hu

omit [T2Space G] [ContinuousConstSMul G G] in
/-- The test function of a Hecke function is invariant under left translation by `U`. -/
theorem toCompactlySupported_mul_left (f : (U : Subgroup G).HeckeFunctionAlgebra A)
    {u : G} (hu : u ∈ U) (y : G) :
    (toCompactlySupported U hU f : LocallyConstant G A) (u * y) =
      (toCompactlySupported U hU f : LocallyConstant G A) y := by
  rw [toCompactlySupported_apply, toCompactlySupported_apply]
  exact f.isHeckeFunction.mul_left y hu

omit [T2Space G] in
/-- The translation representation of `U` fixes the test function of a Hecke function at level
`U`. -/
theorem le_stabilizer_toCompactlySupported (f : (U : Subgroup G).HeckeFunctionAlgebra A) :
    (U : Subgroup G) ≤
      (TauCeti.compactlySupportedRep A G G A).stabilizer (toCompactlySupported U hU f) :=
  fun u hu ↦ Representation.mem_stabilizer.2 <| by
    ext x
    rw [TauCeti.compactlySupportedRep_apply_coe, smul_eq_mul]
    exact toCompactlySupported_mul_left U hU f (U.inv_mem hu) x

omit [T2Space G] [ContinuousConstSMul G G] in
/-- A Hecke function is determined by its test function. -/
theorem toCompactlySupported_injective :
    Function.Injective (toCompactlySupported (A := A) U hU) := by
  intro f f' h
  ext x
  have hx : (toCompactlySupported U hU f : LocallyConstant G A) x =
      (toCompactlySupported U hU f' : LocallyConstant G A) x := by rw [h]
  rwa [toCompactlySupported_apply, toCompactlySupported_apply] at hx

omit [T2Space G] [ContinuousConstSMul G G] in
include hU in
variable (A) in
/-- If the Hecke functions at a compact open level `U` form a finitely generated module over
coefficients `A` that satisfy the strong rank condition, for instance a nontrivial commutative ring,
then `G` is compact: there are only finitely many double cosets of `U`. -/
theorem compactSpace_of_finite [StrongRankCondition A]
    [Module.Finite A ((U : Subgroup G).HeckeFunctionAlgebra A)] : CompactSpace G := by
  have := IsHeckeTriple.top_of_isCompact_of_isOpen hU U.isOpen
  have := finite_doubleCoset_of_finite (U : Subgroup G) A
  exact (U : Subgroup G).compactSpace_of_finite_doubleCoset U hU hU

omit [T2Space G] [ContinuousConstSMul G G] in
variable (A) in
/-- If the test functions that are invariant under translation by a compact open subgroup `U` on
both sides form a finitely generated module over coefficients `A` that satisfy the strong rank
condition, for instance a nontrivial commutative ring, then `G` is compact. -/
theorem compactSpace_of_finite_range_toCompactlySupported [StrongRankCondition A]
    [Module.Finite A (LinearMap.range (toCompactlySupported (A := A) U hU))] : CompactSpace G :=
  have : Module.Finite A ((U : Subgroup G).HeckeFunctionAlgebra A) :=
    .equiv (LinearEquiv.ofInjective _ (toCompactlySupported_injective U hU)).symm
  compactSpace_of_finite A U hU

omit [T2Space G] [ContinuousConstSMul G G] in
/-- The Hecke function of a bi-invariant test function: a test function invariant under
translation by `U` on both sides is a Hecke function at level `U`, since its support meets
only finitely many cosets of `U`. -/
noncomputable def ofBiInvariant (F : LocallyConstant.compactlySupported A G A)
    (hL : ∀ g ∈ U, ∀ x, (F : LocallyConstant G A) (g * x) = (F : LocallyConstant G A) x)
    (hR : ∀ g ∈ U, ∀ x, (F : LocallyConstant G A) (x * g) = (F : LocallyConstant G A) x) :
    (U : Subgroup G).HeckeFunctionAlgebra A :=
  ⟨fun x ↦ (F : LocallyConstant G A) x, by
    rw [Subgroup.isHeckeFunction_iff]
    refine ⟨?_, fun g k hk ↦ ⟨hL k hk g, hR k hk g⟩⟩
    refine ((LocallyConstant.mem_compactlySupported.1 F.property).isCompact.image
      QuotientGroup.continuous_mk).finite_of_discrete.subset ?_
    rintro q hq
    exact ⟨q.out, subset_tsupport _ (by simpa using hq), Quotient.out_eq q⟩⟩

omit [T2Space G] [ContinuousConstSMul G G] in
/-- The Hecke function of a bi-invariant test function takes the values of that test function. -/
@[simp]
theorem ofBiInvariant_apply (F : LocallyConstant.compactlySupported A G A)
    (hL : ∀ g ∈ U, ∀ x, (F : LocallyConstant G A) (g * x) = (F : LocallyConstant G A) x)
    (hR : ∀ g ∈ U, ∀ x, (F : LocallyConstant G A) (x * g) = (F : LocallyConstant G A) x)
    (x : G) : ofBiInvariant U F hL hR x = (F : LocallyConstant G A) x := by
  simp only [ofBiInvariant, coe_mk]

omit [T2Space G] [ContinuousConstSMul G G] in
/-- The test function of the Hecke function of a bi-invariant test function is that test
function. -/
@[simp]
theorem toCompactlySupported_ofBiInvariant (F : LocallyConstant.compactlySupported A G A)
    (hL : ∀ g ∈ U, ∀ x, (F : LocallyConstant G A) (g * x) = (F : LocallyConstant G A) x)
    (hR : ∀ g ∈ U, ∀ x, (F : LocallyConstant G A) (x * g) = (F : LocallyConstant G A) x) :
    toCompactlySupported U hU (ofBiInvariant U F hL hR) = F := by
  ext x
  rw [toCompactlySupported_apply, ofBiInvariant_apply]

omit [T2Space G] [ContinuousConstSMul G G] in
/-- **The range of `toCompactlySupported` is the bi-invariant test functions.** A test function
is the test function of a Hecke function at the compact open level `U` if and only if it is
invariant under translation by `U` on both sides. -/
theorem mem_range_toCompactlySupported_iff (F : LocallyConstant.compactlySupported A G A) :
    F ∈ Set.range (fun f : (U : Subgroup G).HeckeFunctionAlgebra A ↦
        toCompactlySupported U hU f) ↔
      (∀ g ∈ U, ∀ x, (F : LocallyConstant G A) (g * x) = (F : LocallyConstant G A) x) ∧
        ∀ g ∈ U, ∀ x, (F : LocallyConstant G A) (x * g) = (F : LocallyConstant G A) x := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun g hg x ↦ by
        rw [toCompactlySupported_apply, toCompactlySupported_apply]
        exact f.isHeckeFunction.mul_left x hg,
      fun g hg x ↦ by
        rw [toCompactlySupported_apply, toCompactlySupported_apply]
        exact f.isHeckeFunction.mul_right x hg⟩
  · rintro ⟨hL, hR⟩
    exact ⟨ofBiInvariant U F hL hR, toCompactlySupported_ofBiInvariant U hU F hL hR⟩

omit [ContinuousConstSMul G G] in
/-- The test function of the unit Hecke function is the indicator of `U`. -/
theorem toCompactlySupported_one :
    toCompactlySupported U hU (1 : (U : Subgroup G).HeckeFunctionAlgebra A) =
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

/-- **Convolution is `μ(U)` times Hecke convolution.** For a compact open subgroup `U`,
convolution against `μ` of the test functions of two Hecke functions at level `U` is `μ(U)`
times the test function of their product in the Hecke function algebra. -/
theorem convolution_toCompactlySupported (μ : TauCeti.HaarMeasureWithValues A G)
    (f f' : (U : Subgroup G).HeckeFunctionAlgebra A) :
    μ.convolution (toCompactlySupported U hU f) (toCompactlySupported U hU f') =
      μ (U.toCompactOpens hU) • toCompactlySupported U hU (f * f') := by
  classical
  have hRHS : ∀ x : G, ((μ (U.toCompactOpens hU) • toCompactlySupported U hU (f * f') :
        LocallyConstant.compactlySupported A G A) : LocallyConstant G A) x =
      μ (U.toCompactOpens hU) * ((f * f') x) := fun x ↦ by
      rw [SetLike.val_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        toCompactlySupported_apply]
  ext x
  rw [hRHS, μ.convolution_apply_eq_mul_heckeConv U hU _ _
    (fun u hu y ↦ toCompactlySupported_mul_right U hU f hu y)
    (fun u hu y ↦ toCompactlySupported_mul_left U hU f' hu y)]
  simp only [mul_apply, Subgroup.heckeConv_def, coe_toCompactlySupported]

/-- **Hecke convolution is convolution at volume one.** For a compact open subgroup `U` with
`μ(U) = 1`, convolution against `μ` of the test functions of two Hecke functions at level `U`
is the test function of their product in the Hecke function algebra. -/
theorem convolution_toCompactlySupported_of_volume_one
    (μ : TauCeti.HaarMeasureWithValues A G) (hμ : μ (U.toCompactOpens hU) = 1)
    (f f' : (U : Subgroup G).HeckeFunctionAlgebra A) :
    μ.convolution (toCompactlySupported U hU f) (toCompactlySupported U hU f') =
      toCompactlySupported U hU (f * f') := by
  rw [convolution_toCompactlySupported U hU μ f f', hμ, one_smul]

omit [T2Space G] in
/-- **The integrated action is `μ(U)` times the Hecke operator.** For a compact open subgroup
`U`, a smooth representation `ρ` and a `U`-fixed vector `v`, the integrated action of the
test function of a Hecke function `f` at level `U` on `v` is `μ(U)` times the Hecke operator
of `f`. -/
theorem integratedAction_toCompactlySupported (μ : TauCeti.HaarMeasureWithValues A G)
    {V : Type*} [AddCommMonoid V] [Module A V]
    (ρ : Representation A G V) [ρ.IsSmooth] (f : (U : Subgroup G).HeckeFunctionAlgebra A)
    {v : V} (hv : ∀ u ∈ U, ρ u v = v) :
    μ.integratedAction ρ (toCompactlySupported U hU f) v =
      μ (U.toCompactOpens hU) • ρ.heckeOp (U : Subgroup G) f v := by
  classical
  rw [μ.integratedAction_eq_smul_heckeOp U hU ρ _
    (fun u hu y ↦ toCompactlySupported_mul_right U hU f hu y) hv]
  simp only [coe_toCompactlySupported]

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
    μ.integratedAction ρ (toCompactlySupported U hU f) v =
      ρ.heckeOp (U : Subgroup G) f v := by
  rw [integratedAction_toCompactlySupported U hU μ ρ f hv, hμ, one_smul]

omit [T2Space G] in
/-- **The integrated action of a double coset.** Let `U g U` be the disjoint union of the cosets
`t i U`. On a `U`-fixed vector `v` of a smooth representation the indicator of `U g U` acts by
`1_{U g U} · v = μ(U) • ∑ i, ρ(t i) v`. -/
theorem integratedAction_indicatorDoubleCoset (μ : TauCeti.HaarMeasureWithValues A G)
    {V : Type*} [AddCommMonoid V] [Module A V] (ρ : Representation A G V) [ρ.IsSmooth] {g : G}
    [(ConjAct.toConjAct g • (U : Subgroup G)).IsFiniteRelIndex (U : Subgroup G)]
    {ι : Type*} [Fintype ι] {t : ι → G}
    (ht : (U : Subgroup G).IsCosetSystem (U : Subgroup G) g t)
    {v : V} (hv : ∀ u ∈ U, ρ u v = v) :
    μ.integratedAction ρ
        (toCompactlySupported U hU (.indicatorDoubleCoset (U : Subgroup G) A g)) v =
      μ (U.toCompactOpens hU) • ∑ i, ρ (t i) v := by
  rw [integratedAction_toCompactlySupported U hU μ ρ _ hv, ρ.heckeOp_indicatorDoubleCoset,
    ρ.doubleCosetOperator_apply_eq_finsum_of_isCosetSystem ht
      (Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.2 hv),
    finsum_eq_sum_of_fintype]

omit [T2Space G] in
/-- **The volume of a double coset.** The integral of the indicator of `U g U` is `μ(U)` times the
number `[U : U ∩ g U g⁻¹]` of cosets `x U` in `U g U`. -/
theorem integral_indicatorDoubleCoset (μ : TauCeti.HaarMeasureWithValues A G) (g : G)
    [(ConjAct.toConjAct g • (U : Subgroup G)).IsFiniteRelIndex (U : Subgroup G)] :
    μ.integral (toCompactlySupported U hU (.indicatorDoubleCoset (U : Subgroup G) A g)) =
      μ (U.toCompactOpens hU) *
        (ConjAct.toConjAct g • (U : Subgroup G)).relIndex (U : Subgroup G) := by
  have ht := Subgroup.isCosetSystem_out_mul (U : Subgroup G) (U : Subgroup G) g
  have := ht.finite_of_isFiniteRelIndex
  have := Fintype.ofFinite (DoubleCoset.DecompQuotient (U : Subgroup G) (U : Subgroup G) g)
  have h := integratedAction_indicatorDoubleCoset U hU μ (.trivial A G A) ht
    (v := 1) fun _ _ ↦ by simp
  simpa [← ht.natCard_eq_relIndex] using h

open MeasureTheory in
omit [IsTopologicalGroup G] [T2Space G] [ContinuousConstSMul G G] in
/-- Suppose open sets and left translations are measurable, and a left-invariant measure gives
the open subgroup `U` volume one. The Hecke operator of a Hecke function on a `U`-fixed vector
in a representation on a real Banach space is the Bochner integral of the orbit weighted by
that function. -/
theorem integral_smul_apply_eq_heckeOperator_of_volume_one {E : Type*}
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableConstSMul G G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Module A E]
    (m : Measure G) [m.IsMulLeftInvariant] (hm : m (U : Set G) = 1)
    (ρ : Representation A G E) (f : (U : Subgroup G).HeckeFunctionAlgebra A)
    {v : E} (hv : ∀ u ∈ U, ρ u v = v) :
    ∫ g, f g • ρ g v ∂m = ρ.heckeOperator U.toSubgroup f v := by
  simpa only [Measure.real_def, hm, ENNReal.toReal_one, one_smul] using
    ρ.integral_smul_apply_eq_measureReal_smul_heckeOperator (U := U) m
      (fun g _ hu ↦ f.isHeckeFunction.mul_right g hu) f.isHeckeFunction.finite_support hv

end Subgroup.HeckeFunctionAlgebra

/-- **Adjointness of convolution operators at a compact open level.** Let `U` be a
compact open subgroup of a topological group `G`, `π` and `π'` smooth
representations of `G` over a commutative semiring `A` on modules `W` and `W'`, `B`
a pairing `W →ₛₗ[σ] W' →ₗ[A] Z` invariant under the diagonal action of `π` and `π'`,
and `f` a Hecke function at the level of the subgroup underlying `U`. Suppose an
automorphism `τ` of `G` sends every `g⁻¹` into the double coset of `g` at that level.
For an `A`-valued Haar measure `μ` with `μ(U) = 1` and `U`-fixed vectors `v, v'`, the
integrated action of the test function of the dual function `g ↦ σ (f g⁻¹)` is the
adjoint of the integrated action of the test function of `f`:
`B (π(f) v) v' = B v (π'(f*) v')`. The complex sesquilinear statements are the
specialization to `A = ℂ`, `σ = starRingEnd ℂ`, `W' = W` and `Z = ℂ`. -/
theorem Subgroup.IsHeckeFunction.integratedAction_adjoint_of_doubleCoset
    {G A W W' Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ContinuousConstSMul G G] [CommSemiring A]
    (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (μ : TauCeti.HaarMeasureWithValues A G) (hμ : μ (U.toCompactOpens hU) = 1)
    (τ : G ≃* G)
    (hτg : ∀ g : G, ∃ a ∈ (U : Subgroup G), ∃ b ∈ (U : Subgroup G), τ g⁻¹ = a * g * b)
    {σ : A →+* A}
    [AddCommMonoid W] [Module A W] [AddCommMonoid W'] [Module A W']
    [AddCommMonoid Z] [Module A Z]
    {f : G → A} (hf : ((U : Subgroup G)).IsHeckeFunction f)
    {π : Representation A G W} [π.IsSmooth] {π' : Representation A G W'} [π'.IsSmooth]
    (B : W →ₛₗ[σ] W' →ₗ[A] Z) {v : W} {v' : W'}
    (hv : ∀ u ∈ U, π u v = v) (hv' : ∀ u ∈ U, π' u v' = v')
    (hB : ∀ (g : G) (x : W) (y : W'), B (π g x) (π' g y) = B x y) :
    B (μ.integratedAction π
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported U hU ⟨f, hf⟩) v) v' =
      B v (μ.integratedAction π'
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported U hU
          ⟨fun g ↦ σ (f g⁻¹), hf.dual σ τ hτg⟩) v') := by
  rw [Subgroup.HeckeFunctionAlgebra.integratedAction_toCompactlySupported_of_volume_one
      U hU μ hμ π ⟨f, hf⟩ hv,
    Subgroup.HeckeFunctionAlgebra.integratedAction_toCompactlySupported_of_volume_one
      U hU μ hμ π' ⟨fun g ↦ σ (f g⁻¹), hf.dual σ τ hτg⟩ hv']
  exact hf.heckeOp_adjoint τ hτg B hv hv' hB
