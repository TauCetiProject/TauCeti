/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Module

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

## Main definitions

* `TauCeti.completedGroupAlgebra.continuousLift`: the continuous `R`-algebra homomorphism
  `R[[Γ]] →ₐ[R] A` extending a continuous homomorphism `τ : Γ →* A`.

## Main results

* `TauCeti.completedGroupAlgebra.linearMap_ext_of_continuous`,
  `TauCeti.completedGroupAlgebra.algHom_ext_of_continuous`: continuous linear maps and continuous
  algebra homomorphisms out of `R[[Γ]]` into a Hausdorff space agree once they agree on the group
  elements.
* `TauCeti.completedGroupAlgebra.isCompactModule`: over a compact, Hausdorff, totally disconnected
  ring, the completed group algebra of a group with finite open normal quotients is a compact
  module.
* `TauCeti.completedGroupAlgebra.continuousLift_of`,
  `TauCeti.completedGroupAlgebra.continuous_continuousLift`,
  `TauCeti.completedGroupAlgebra.eq_continuousLift`: the lift extends `τ`, is continuous, and is
  the only continuous `R`-algebra homomorphism extending `τ`.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 5.3.
-/

public section

namespace TauCeti

namespace completedGroupAlgebra

universe u v w

section Ext

variable {R : Type u} [CommRing R] [TopologicalSpace R] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  {M : Type w} [AddCommMonoid M] [Module R M] [TopologicalSpace M] [T2Space M]

/-- **Continuous linear maps out of `R[[Γ]]` are determined by the group elements.** Two
continuous `R`-linear maps from the completed group algebra to a Hausdorff module agree once they
agree on every group element, since the group elements span a dense submodule. -/
theorem linearMap_ext_of_continuous {f g : completedGroupAlgebra R Γ →ₗ[R] M}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ γ : Γ, f (of R Γ γ) = g (of R Γ γ)) :
    f = g :=
  LinearMap.coe_injective <| hf.ext_on (dense_span_range_of R Γ) hg <|
    LinearMap.eqOn_span' (Set.forall_mem_range.2 h)

/-- **Continuous algebra homomorphisms out of `R[[Γ]]` are determined by the group elements.**
Two continuous `R`-algebra homomorphisms from the completed group algebra to a Hausdorff
`R`-algebra agree once they agree on every group element. -/
theorem algHom_ext_of_continuous {A : Type w} [Semiring A] [Algebra R A] [TopologicalSpace A]
    [T2Space A] {f g : completedGroupAlgebra R Γ →ₐ[R] A} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ γ : Γ, f (of R Γ γ) = g (of R Γ γ)) : f = g :=
  AlgHom.toLinearMap_injective (linearMap_ext_of_continuous hf hg h)

end Ext

section IsCompactModule

variable (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [T2Space R] [TotallyDisconnectedSpace R] (Γ : Type v) [Group Γ] [TopologicalSpace Γ]
  [∀ U : OpenNormalSubgroup Γ, Finite (Γ ⧸ U.toSubgroup)]

/-- **The completed group algebra is a compact module.** Over a compact, Hausdorff, totally
disconnected ring `R`, such as `ℤ_p` or the ring of integers of a finite extension of `ℚ_p`, the
completed group algebra of a group whose open normal quotients are finite (for instance a compact
group) is a compact `R`-module. -/
theorem isCompactModule : IsCompactModule R (completedGroupAlgebra R Γ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end IsCompactModule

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

end completedGroupAlgebra

end TauCeti
