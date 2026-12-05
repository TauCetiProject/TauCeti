/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.NormalizedIndicator
public import TauCeti.RepresentationTheory.HeckeAlgebra.Convolution
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Hecke functions as the corner of the Hecke algebra

Let `G` be a Hausdorff topological group, `A` a commutative semiring, `μ` an `A`-valued Haar
measure on `G` and `U` a compact open subgroup with `μ(U) = 1`. The normalized indicator
`e_U = TauCeti.HeckeAlgebra.normalizedIndicator μ U hU _` is then the indicator of `U`, an
idempotent of the Hecke algebra `H(G, A) = TauCeti.HeckeAlgebra μ`, and its corner
`e_U H(G, A) e_U` consists of the `U`-bi-invariant test functions
(`TauCeti.HeckeAlgebra.mem_corner_normalizedIndicator_iff`).

The Hecke functions at level `U`, realized as test functions by
`Subgroup.HeckeFunctionAlgebra.toCompactlySupported`, are exactly the `U`-bi-invariant test
functions (`Subgroup.HeckeFunctionAlgebra.mem_range_toCompactlySupported_iff`), and the
identification is an isomorphism of `A`-algebras from `𝓗(G, U; A)` onto the corner
(`Subgroup.HeckeFunctionAlgebra.toCornerAlgEquiv`).

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.1, pp. 33–34 and §4.2, pp. 35–37.
-/

public section

open Set TopologicalSpace LocallyConstant
open scoped Pointwise

namespace Subgroup.HeckeFunctionAlgebra

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [ContinuousConstSMul G G] (U : OpenSubgroup G) (hU : IsCompact (U : Set G))

/-- The normalized indicator of a compact open subgroup of volume one, as an element of the
Hecke algebra: it is the indicator of `U`. -/
noncomputable def normalizedIndicatorOne (μ : TauCeti.HaarMeasureWithValues A G)
    (hμ : μ (U.toCompactOpens hU) = 1) : TauCeti.HeckeAlgebra μ :=
  TauCeti.HeckeAlgebra.normalizedIndicator μ U hU (by rw [hμ]; exact isUnit_one)

/-- The normalized indicator of a compact open subgroup of volume one is idempotent. -/
theorem isIdempotentElem_normalizedIndicatorOne (μ : TauCeti.HaarMeasureWithValues A G)
    (hμ : μ (U.toCompactOpens hU) = 1) :
    IsIdempotentElem (normalizedIndicatorOne U hU μ hμ) :=
  TauCeti.HeckeAlgebra.isIdempotentElem_normalizedIndicator _

/-- A Hecke function at level `U`, as an element of the Hecke algebra `H(G, A)`: its underlying
test function is `Subgroup.HeckeFunctionAlgebra.toCompactlySupported`. -/
noncomputable def toHeckeAlgebra (μ : TauCeti.HaarMeasureWithValues A G)
    (f : (U : Subgroup G).HeckeFunctionAlgebra A) : TauCeti.HeckeAlgebra μ :=
  TauCeti.HeckeAlgebra.ofCompactlySupported (toCompactlySupported U hU f)

omit [T2Space G] in
/-- A Hecke function, as an element of the Hecke algebra, takes the same values as the Hecke
function. -/
@[simp]
theorem toHeckeAlgebra_apply (μ : TauCeti.HaarMeasureWithValues A G)
    (f : (U : Subgroup G).HeckeFunctionAlgebra A) (x : G) :
    (f.toHeckeAlgebra U hU μ).toCompactlySupported.val x = f x :=
  toCompactlySupported_apply U hU f x

omit [T2Space G] in
/-- At volume one, the normalized indicator takes the value `1` on `U` and `0` elsewhere. -/
theorem normalizedIndicatorOne_apply (μ : TauCeti.HaarMeasureWithValues A G)
    (hμ : μ (U.toCompactOpens hU) = 1) (x : G) :
    (normalizedIndicatorOne U hU μ hμ).toCompactlySupported.val x =
      (U : Set G).indicator (fun _ ↦ 1) x := by
  have h2 : ∀ h : IsUnit (μ (U.toCompactOpens hU)), (↑h.unit⁻¹ : A) = 1 := by
    intro h
    have h1 : (h.unit : A) = 1 := by
      rw [IsUnit.unit_spec]
      exact hμ
    have h3 : h.unit⁻¹ = 1 := inv_eq_one.2 (Units.ext h1)
    exact congrArg (fun u : Aˣ ↦ (u : A)) h3
  have happ := TauCeti.HeckeAlgebra.normalizedIndicator_apply (μ := μ) (U := U) (hU := hU)
    (h := by rw [hμ]; exact isUnit_one) x
  rw [h2] at happ
  exact happ

omit [T2Space G] in
/-- The unit Hecke function, as an element of the Hecke algebra, is the normalized indicator of
`U`: both are the indicator of `U`. -/
theorem toHeckeAlgebra_one (μ : TauCeti.HaarMeasureWithValues A G)
    (hμ : μ (U.toCompactOpens hU) = 1) :
    (1 : (U : Subgroup G).HeckeFunctionAlgebra A).toHeckeAlgebra U hU μ =
      normalizedIndicatorOne U hU μ hμ := by
  ext x
  rw [toHeckeAlgebra_apply, coe_one, normalizedIndicatorOne_apply U hU μ hμ]
  by_cases hx : x ∈ (U : Set G) <;> simp [hx]

omit [T2Space G] in
/-- Addition of Hecke functions is addition in the Hecke algebra. -/
theorem toHeckeAlgebra_add (μ : TauCeti.HaarMeasureWithValues A G)
    (f f' : (U : Subgroup G).HeckeFunctionAlgebra A) :
    (f + f').toHeckeAlgebra U hU μ = f.toHeckeAlgebra U hU μ + f'.toHeckeAlgebra U hU μ := by
  ext x
  simp

omit [T2Space G] in
/-- Scalar multiplication of Hecke functions is scalar multiplication in the Hecke algebra. -/
theorem toHeckeAlgebra_smul (μ : TauCeti.HaarMeasureWithValues A G) (c : A)
    (f : (U : Subgroup G).HeckeFunctionAlgebra A) :
    (c • f).toHeckeAlgebra U hU μ = c • f.toHeckeAlgebra U hU μ := by
  ext x
  simp

/-- Multiplication of Hecke functions is convolution in the Hecke algebra: this is
`Subgroup.HeckeFunctionAlgebra.convolution_toCompactlySupported` read in `H(G, A)`. -/
theorem toHeckeAlgebra_mul (μ : TauCeti.HaarMeasureWithValues A G)
    (hμ : μ (U.toCompactOpens hU) = 1) (f f' : (U : Subgroup G).HeckeFunctionAlgebra A) :
    (f * f').toHeckeAlgebra U hU μ = f.toHeckeAlgebra U hU μ * f'.toHeckeAlgebra U hU μ := by
  have h₁ : (f.toHeckeAlgebra U hU μ).toCompactlySupported =
      toCompactlySupported U hU f := rfl
  have h₂ : (f'.toHeckeAlgebra U hU μ).toCompactlySupported =
      toCompactlySupported U hU f' := rfl
  ext x
  rw [toHeckeAlgebra_apply, TauCeti.HeckeAlgebra.toCompactlySupported_mul, h₁, h₂,
    convolution_toCompactlySupported_of_volume_one U hU μ hμ f f',
    toCompactlySupported_apply]

/-- Membership in the corner cut out by the normalized indicator of a volume-one compact open
subgroup is bi-invariance. -/
theorem mem_corner_normalizedIndicatorOne_iff (μ : TauCeti.HaarMeasureWithValues A G)
    (hμ : μ (U.toCompactOpens hU) = 1) (F : TauCeti.HeckeAlgebra μ) :
    F ∈ Subsemigroup.corner (normalizedIndicatorOne U hU μ hμ) ↔
      (∀ g ∈ U, ∀ x, F.toCompactlySupported.val (g * x) = F.toCompactlySupported.val x) ∧
        ∀ g ∈ U, ∀ x, F.toCompactlySupported.val (x * g) = F.toCompactlySupported.val x := by
  unfold normalizedIndicatorOne
  exact TauCeti.HeckeAlgebra.mem_corner_normalizedIndicator_iff _ F

/-- A Hecke function at level `U`, as an element of the Hecke algebra, lies in the corner cut
out by the normalized indicator of `U`. -/
theorem mem_corner_toHeckeAlgebra (μ : TauCeti.HaarMeasureWithValues A G)
    (hμ : μ (U.toCompactOpens hU) = 1) (f : (U : Subgroup G).HeckeFunctionAlgebra A) :
    f.toHeckeAlgebra U hU μ ∈
      Subsemigroup.corner (normalizedIndicatorOne U hU μ hμ) :=
  (mem_corner_normalizedIndicatorOne_iff U hU μ hμ _).2
    ⟨fun g hg x ↦ by
        rw [toHeckeAlgebra_apply, toHeckeAlgebra_apply]
        exact f.isHeckeFunction.mul_left x hg,
      fun g hg x ↦ by
        rw [toHeckeAlgebra_apply, toHeckeAlgebra_apply]
        exact f.isHeckeFunction.mul_right x hg⟩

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

/-- **The range of `toHeckeAlgebra` is the corner.** An element of the Hecke algebra `H(G, A)`
is a Hecke function at the compact open level `U` if and only if it lies in the corner
`e_U H(G, A) e_U` cut out by the normalized indicator of `U`. -/
theorem mem_range_toHeckeAlgebra_iff (μ : TauCeti.HaarMeasureWithValues A G)
    (hμ : μ (U.toCompactOpens hU) = 1) (F : TauCeti.HeckeAlgebra μ) :
    F ∈ Set.range (toHeckeAlgebra U hU μ) ↔
      F ∈ Subsemigroup.corner (normalizedIndicatorOne U hU μ hμ) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact mem_corner_toHeckeAlgebra U hU μ hμ f
  · intro hF
    have hF' := (mem_corner_normalizedIndicatorOne_iff U hU μ hμ F).1 hF
    obtain ⟨f, hf⟩ := (mem_range_toCompactlySupported_iff U hU
      F.toCompactlySupported).2 hF'
    exact ⟨f, TauCeti.HeckeAlgebra.toCompactlySupported_injective μ hf⟩

/-- **Hecke functions are the corner of the Hecke algebra.** For a compact open subgroup `U`
with `μ(U) = 1`, the Hecke function algebra `𝓗(G, U; A)` is isomorphic, as an `A`-algebra, to
the corner `e_U H(G, A) e_U` of the Hecke algebra `H(G, A)` cut out by the normalized indicator
of `U`, through the realization of Hecke functions as test functions. -/
noncomputable def toCornerAlgEquiv (μ : TauCeti.HaarMeasureWithValues A G)
    (hμ : μ (U.toCompactOpens hU) = 1) :
    (U : Subgroup G).HeckeFunctionAlgebra A ≃ₐ[A]
      (isIdempotentElem_normalizedIndicatorOne U hU μ hμ).Corner where
  toFun f := ⟨f.toHeckeAlgebra U hU μ, mem_corner_toHeckeAlgebra U hU μ hμ f⟩
  invFun F := ofBiInvariant U F.val.toCompactlySupported
    (fun g hg x ↦
      ((mem_corner_normalizedIndicatorOne_iff U hU μ hμ F.val).1 F.property).1 g hg x)
    (fun g hg x ↦
      ((mem_corner_normalizedIndicatorOne_iff U hU μ hμ F.val).1 F.property).2 g hg x)
  left_inv f := by
    ext x
    rw [ofBiInvariant_apply, toHeckeAlgebra_apply]
  right_inv F := by
    apply Subtype.ext
    ext x
    rw [toHeckeAlgebra_apply, ofBiInvariant_apply]
  map_mul' f f' := Subtype.ext (toHeckeAlgebra_mul U hU μ hμ f f')
  map_add' f f' := Subtype.ext (toHeckeAlgebra_add U hU μ f f')
  map_smul' c f := Subtype.ext (toHeckeAlgebra_smul U hU μ c f)

/-- The forward map of the corner equivalence is `toHeckeAlgebra`, as an element of the
Hecke algebra. -/
@[simp]
theorem toCornerAlgEquiv_apply (μ : TauCeti.HaarMeasureWithValues A G)
    (hμ : μ (U.toCompactOpens hU) = 1) (f : (U : Subgroup G).HeckeFunctionAlgebra A) :
    ((toCornerAlgEquiv U hU μ hμ) f).val = f.toHeckeAlgebra U hU μ := by
  unfold toCornerAlgEquiv
  rfl

/-- The inverse map of the corner equivalence takes the values of the underlying test
function of the corner element. -/
@[simp]
theorem toCornerAlgEquiv_symm_apply (μ : TauCeti.HaarMeasureWithValues A G)
    (hμ : μ (U.toCompactOpens hU) = 1)
    (F : (isIdempotentElem_normalizedIndicatorOne U hU μ hμ).Corner) (x : G) :
    ((toCornerAlgEquiv U hU μ hμ).symm F) x =
      (F.val.toCompactlySupported : LocallyConstant G A) x :=
  ofBiInvariant_apply U _
    (fun g hg x ↦ ((mem_corner_normalizedIndicatorOne_iff U hU μ hμ F.val).1 F.property).1
      g hg x)
    (fun g hg x ↦ ((mem_corner_normalizedIndicatorOne_iff U hU μ hμ F.val).1 F.property).2
      g hg x) x

end Subgroup.HeckeFunctionAlgebra
