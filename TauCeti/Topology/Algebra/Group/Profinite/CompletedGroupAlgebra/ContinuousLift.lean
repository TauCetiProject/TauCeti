/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Module
public import TauCeti.Topology.Algebra.Module.Compact

/-!
# The universal property of the completed group algebra for continuous homomorphisms

Let `R` be a compact commutative ring and `Γ` a compact group. Every continuous homomorphism
`τ : Γ →* A` into the multiplicative monoid of a compact, totally disconnected topological
`R`-algebra `A` extends uniquely to a continuous `R`-algebra homomorphism

```text
continuousLift hA τ hτ : R[[Γ]] →ₐ[R] A,   of R Γ γ ↦ τ γ.
```

This is the universal property of `R[[Γ]]` as the completion of the group algebra `R[Γ]`
(Ribes–Zalesskii, Section 5.3). It applies to targets on which `τ` does not factor through any
finite quotient of `Γ`, such as `R[[Γ]]` itself with `τ γ = κ γ • of R Γ γ` for a continuous
character `κ : Γ → Rˣ`. The levelwise universal property `TauCeti.completedGroupAlgebra.lift`
does not reach these, since `τ` does not induce maps on the levels `R[Γ ⧸ U]`.

The construction lets `Γ` act on `A` by left multiplication through `τ`. This makes `A` a compact
module with a continuous `R`-linear action of `Γ`, so the completed group algebra acts on it
(`TauCeti.IsCompactModule.completedSMul`), and the lift sends `x` to `x • 1`. That the action of
`x` on `a` is `x • 1` times `a` follows from continuity: both sides are continuous and `R`-linear
in `x`, they agree on the group elements, and the group elements span a dense submodule of
`R[[Γ]]` (`TauCeti.completedGroupAlgebra.dense_span_range_of`). The same density argument shows
that continuous linear maps out of `R[[Γ]]` are determined by their values on the group elements
(`TauCeti.completedGroupAlgebra.linearMap_ext_of_continuous`), which gives uniqueness.

The target need not be compact. If `A` is a complete Hausdorff nonarchimedean topological
`R`-algebra, such as the ring of integers of `ℂ_p`, the field `ℂ_p` itself, or any complete
separated linearly topologised ring, then `τ` still extends uniquely
(`TauCeti.completedGroupAlgebra.continuousLiftOfCompleteSpace`). The values of `τ` form a compact
submonoid, so the subalgebra they generate is their `R`-span, and its closure is compact
(`IsCompact.closure_span`) and is therefore a compact module. The lift into that subalgebra,
followed by the inclusion, is the lift into `A`.

## Main definitions

* `TauCeti.completedGroupAlgebra.continuousLift`: the continuous `R`-algebra homomorphism
  `R[[Γ]] →ₐ[R] A` extending a continuous homomorphism `τ : Γ →* A` into a compact module.
* `TauCeti.completedGroupAlgebra.continuousLiftOfCompleteSpace`: the same lift for a complete
  Hausdorff nonarchimedean target.

## Main results

* `TauCeti.completedGroupAlgebra.continuousLift_of`,
  `TauCeti.completedGroupAlgebra.continuous_continuousLift`,
  `TauCeti.completedGroupAlgebra.eq_continuousLift`: the lift extends `τ`, is continuous, and is
  the only continuous `R`-algebra homomorphism extending `τ`.
* `TauCeti.completedGroupAlgebra.continuousLiftOfCompleteSpace_of`,
  `TauCeti.completedGroupAlgebra.continuous_continuousLiftOfCompleteSpace`,
  `TauCeti.completedGroupAlgebra.eq_continuousLiftOfCompleteSpace`: the same statements for a
  complete Hausdorff nonarchimedean target.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 5.3.
-/

public section

namespace TauCeti

namespace completedGroupAlgebra

universe u v w

section LeftMulAction

variable (R : Type u) [CommRing R] {Γ : Type v} [Group Γ] {A : Type w} [Ring A] [Algebra R A]
  (τ : Γ →* A)

/-- The action of `Γ` on `A` by left multiplication through `τ`: `γ • a = τ γ * a`. -/
private abbrev leftMulAction : DistribMulAction Γ A :=
  DistribMulAction.compHom A τ

/-- Under `leftMulAction τ`, the group element `γ` acts as left multiplication by `τ γ`. -/
private theorem leftMulAction_smul (γ : Γ) (a : A) :
    letI := leftMulAction τ
    γ • a = τ γ * a :=
  (rfl)

/-- Left multiplication through `τ` commutes with the scalars of `R`. -/
private theorem smulCommClass_leftMulAction :
    letI := leftMulAction τ
    SMulCommClass Γ R A :=
  letI := leftMulAction τ
  ⟨fun γ r a ↦ mul_smul_comm r (τ γ) a⟩

/-- Left multiplication through a continuous `τ` is a continuous action. -/
private theorem continuousSMul_leftMulAction [TopologicalSpace Γ] [TopologicalSpace A]
    [ContinuousMul A] (hτ : Continuous τ) :
    letI := leftMulAction τ
    ContinuousSMul Γ A :=
  letI := leftMulAction τ
  ⟨(hτ.comp continuous_fst).mul continuous_snd⟩

end LeftMulAction

section ContinuousLift

variable {R : Type u} [CommRing R] [TopologicalSpace R] [CompactSpace R]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] [SeparatelyContinuousMul Γ]
  {A : Type w} [Ring A] [Algebra R A] [TopologicalSpace A] [ContinuousMul A]
  (hA : IsCompactModule R A) (τ : Γ →* A) (hτ : Continuous τ)

include hA hτ in
/-- With `Γ` acting by left multiplication through `τ`, the action of `x : R[[Γ]]` on `a` is
right multiplication of `x • 1` by `a`. Both sides are continuous and `R`-linear in `x`, and they
agree on the group elements. -/
private theorem completedSMul_eq_mul (x : completedGroupAlgebra R Γ) (a : A) :
    letI := leftMulAction τ
    haveI := smulCommClass_leftMulAction R τ
    haveI := continuousSMul_leftMulAction τ hτ
    hA.completedSMul x a = hA.completedSMul x 1 * a := by
  let _ : DistribMulAction Γ A := leftMulAction τ
  have := smulCommClass_leftMulAction R τ
  have := continuousSMul_leftMulAction τ hτ
  have := hA.t2Space
  have hcont (m : A) : Continuous fun x : completedGroupAlgebra R Γ ↦ hA.completedSMul x m :=
    hA.continuous_completedSMul.comp (continuous_id.prodMk continuous_const)
  let f : completedGroupAlgebra R Γ →ₗ[R] A :=
    { toFun x := hA.completedSMul x a
      map_add' x y := hA.add_completedSMul x y a
      map_smul' r x := hA.smul_completedSMul r x a }
  let g : completedGroupAlgebra R Γ →ₗ[R] A :=
    { toFun x := hA.completedSMul x 1 * a
      map_add' x y := by rw [hA.add_completedSMul, add_mul]
      map_smul' r x := by rw [hA.smul_completedSMul, smul_mul_assoc, RingHom.id_apply] }
  have hfg : f = g := linearMap_ext_of_continuous (hcont a) ((hcont 1).mul continuous_const)
    fun γ ↦ by
      simp only [f, g, LinearMap.coe_mk, AddHom.coe_mk, hA.completedSMul_of,
        leftMulAction_smul, mul_one]
  exact LinearMap.congr_fun hfg x

/-- **The continuous lift.** A continuous homomorphism `τ : Γ →* A` into the multiplicative
monoid of a compact, totally disconnected topological `R`-algebra extends to an `R`-algebra
homomorphism `R[[Γ]] →ₐ[R] A` sending each group element `of R Γ γ` to `τ γ`
(`continuousLift_of`). It is continuous (`continuous_continuousLift`) and is the only continuous
`R`-algebra homomorphism extending `τ` (`eq_continuousLift`). -/
noncomputable def continuousLift : completedGroupAlgebra R Γ →ₐ[R] A :=
  letI := leftMulAction τ
  haveI := smulCommClass_leftMulAction R τ
  haveI := continuousSMul_leftMulAction τ hτ
  { toFun x := hA.completedSMul x 1
    map_one' := hA.one_completedSMul Γ 1
    map_mul' x y := by
      rw [hA.mul_completedSMul, completedSMul_eq_mul hA τ hτ x]
    map_zero' := hA.zero_completedSMul Γ 1
    map_add' x y := hA.add_completedSMul x y 1
    commutes' r := by
      rw [hA.completedSMul_algebraMap, Algebra.algebraMap_eq_smul_one] }

/-- The continuous lift, unfolded: `x` acts on `1` through left multiplication by `τ`. -/
private theorem continuousLift_apply (x : completedGroupAlgebra R Γ) :
    letI := leftMulAction τ
    haveI := smulCommClass_leftMulAction R τ
    haveI := continuousSMul_leftMulAction τ hτ
    continuousLift hA τ hτ x = hA.completedSMul x 1 :=
  (rfl)

/-- The continuous lift sends the group element `γ` to `τ γ`. -/
@[simp]
theorem continuousLift_of (γ : Γ) : continuousLift hA τ hτ (of R Γ γ) = τ γ := by
  let _ : DistribMulAction Γ A := leftMulAction τ
  have := smulCommClass_leftMulAction R τ
  have := continuousSMul_leftMulAction τ hτ
  rw [continuousLift_apply, hA.completedSMul_of, leftMulAction_smul, mul_one]

/-- The continuous lift is continuous. -/
theorem continuous_continuousLift : Continuous (continuousLift hA τ hτ) := by
  let _ : DistribMulAction Γ A := leftMulAction τ
  have := smulCommClass_leftMulAction R τ
  have := continuousSMul_leftMulAction τ hτ
  rw [funext (continuousLift_apply hA τ hτ)]
  exact hA.continuous_completedSMul.comp (continuous_id.prodMk continuous_const)

/-- **Uniqueness of the continuous lift.** A continuous `R`-algebra homomorphism `R[[Γ]] → A`
sending every group element `of R Γ γ` to `τ γ` is the continuous lift of `τ`. -/
theorem eq_continuousLift {φ : completedGroupAlgebra R Γ →ₐ[R] A} (hφ : Continuous φ)
    (h : ∀ γ : Γ, φ (of R Γ γ) = τ γ) : φ = continuousLift hA τ hτ :=
  have := hA.t2Space
  algHom_ext_of_continuous hφ (continuous_continuousLift hA τ hτ) fun γ ↦ by
    rw [h, continuousLift_of]

end ContinuousLift

section CompleteSpace

variable {R : Type u} [CommRing R] {Γ : Type v} [Group Γ]
  {A : Type w} [Ring A] [Algebra R A] [UniformSpace A] [IsTopologicalRing A] (τ : Γ →* A)

/-- The closed `R`-subalgebra of `A` generated by the values of `τ`. -/
private noncomputable def closedHull : Subalgebra R A :=
  (Algebra.adjoin R (Set.range τ)).topologicalClosure

/-- `τ` with values in the closed subalgebra its values generate. -/
private noncomputable def hullRestrict : Γ →* closedHull (R := R) τ :=
  τ.codRestrict (closedHull (R := R) τ) fun γ ↦
    Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin ⟨γ, rfl⟩)

private theorem coe_hullRestrict_apply (γ : Γ) : (hullRestrict (R := R) τ γ : A) = τ γ :=
  (rfl)

variable [TopologicalSpace Γ] (hτ : Continuous τ)

include hτ in
private theorem continuous_hullRestrict : Continuous (hullRestrict (R := R) τ) :=
  hτ.subtype_mk _

variable [TopologicalSpace R] [CompactSpace R] [CompactSpace Γ] [IsUniformAddGroup A]
  [CompleteSpace A] [T2Space A] [NonarchimedeanAddGroup A] [ContinuousSMul R A]

include hτ in
/-- The closed subalgebra generated by the values of a continuous `τ` is a compact module: the
values form a monoid, so the subalgebra they generate is their span, whose closure is compact. -/
private theorem isCompactModule_closedHull : IsCompactModule R (closedHull (R := R) τ) := by
  have hspan : (Algebra.adjoin R (Set.range τ) : Set A) = Submodule.span R (Set.range τ) := by
    simpa [MonoidHom.mclosure_range] using
      congrArg (fun N : Submodule R A ↦ (N : Set A)) (Algebra.adjoin_eq_span R (Set.range τ))
  have hc : IsCompact (closedHull (R := R) τ : Set A) := by
    rw [closedHull, Subalgebra.topologicalClosure_coe, hspan]
    exact (isCompact_range hτ).closure_span R
  exact ⟨inferInstanceAs (IsTopologicalAddGroup (closedHull (R := R) τ).toSubring),
    inferInstance, isCompact_iff_compactSpace.mp hc, inferInstance⟩

variable [SeparatelyContinuousMul Γ]

/-- **The continuous lift into a complete nonarchimedean algebra.** A continuous homomorphism
`τ : Γ →* A` into the multiplicative monoid of a complete Hausdorff nonarchimedean topological
`R`-algebra extends to an `R`-algebra homomorphism `R[[Γ]] →ₐ[R] A` sending each group element
`of R Γ γ` to `τ γ` (`continuousLiftOfCompleteSpace_of`). It is continuous
(`continuous_continuousLiftOfCompleteSpace`) and is the only continuous `R`-algebra homomorphism
extending `τ` (`eq_continuousLiftOfCompleteSpace`). Its values lie in the closed subalgebra
generated by the values of `τ`, which is compact. -/
noncomputable def continuousLiftOfCompleteSpace : completedGroupAlgebra R Γ →ₐ[R] A :=
  (closedHull τ).val.comp <|
    continuousLift (isCompactModule_closedHull τ hτ) (hullRestrict τ) (continuous_hullRestrict τ hτ)

/-- The continuous lift sends the group element `γ` to `τ γ`. -/
@[simp]
theorem continuousLiftOfCompleteSpace_of (γ : Γ) :
    continuousLiftOfCompleteSpace τ hτ (of R Γ γ) = τ γ := by
  rw [continuousLiftOfCompleteSpace, AlgHom.comp_apply, continuousLift_of, Subalgebra.coe_val,
    coe_hullRestrict_apply]

/-- The continuous lift into a complete nonarchimedean algebra is continuous. -/
theorem continuous_continuousLiftOfCompleteSpace :
    Continuous (continuousLiftOfCompleteSpace (R := R) τ hτ) :=
  continuous_subtypeVal.comp <| continuous_continuousLift (isCompactModule_closedHull τ hτ) _
    (continuous_hullRestrict τ hτ)

/-- **Uniqueness of the continuous lift into a complete nonarchimedean algebra.** A continuous
`R`-algebra homomorphism `R[[Γ]] → A` sending every group element `of R Γ γ` to `τ γ` is the
continuous lift of `τ`. -/
theorem eq_continuousLiftOfCompleteSpace {φ : completedGroupAlgebra R Γ →ₐ[R] A}
    (hφ : Continuous φ) (h : ∀ γ : Γ, φ (of R Γ γ) = τ γ) :
    φ = continuousLiftOfCompleteSpace τ hτ :=
  algHom_ext_of_continuous hφ (continuous_continuousLiftOfCompleteSpace τ hτ) fun γ ↦ by
    rw [h, continuousLiftOfCompleteSpace_of]

end CompleteSpace

end completedGroupAlgebra

end TauCeti
