/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Ring

import TauCeti.RingTheory.Ideal.IsAugmentation

/-!
# Reduced topological `K⁰` at a basepoint

For a basepoint `x₀ : X`, the *augmentation* `TauCeti.TopologicalKZero.augmentation 𝕜 x₀` is the
ring homomorphism `K⁰(X) →+* ℤ` sending the class of a bundle to its rank at `x₀`. It is
restriction to the basepoint followed by the identification `K⁰(pt) ≃ ℤ`
(`TauCeti.TopologicalKZero.augmentation_eq_rankAddEquivInt_pullback`). The *reduced* group
`TauCeti.TopologicalKZero.reduced 𝕜 x₀` is its kernel, an ideal of `K⁰(X)`: the kernel of the
restriction `K⁰(X) → K⁰(pt)` to the basepoint
(`TauCeti.TopologicalKZero.mem_reduced_iff_pullback_eq_zero`). The augmentation is split by the
integer multiples of the unit, so `K⁰(X) ≃+ Kred(X) × ℤ`
(`TauCeti.TopologicalKZero.addEquivReducedProdInt`), with `a ↦ (a - ε(a), ε(a))`.

Only one copy of `ℤ` is split off. On a disconnected base a class of rank zero at `x₀` may have
nonzero rank on another component, so the reduced group contains every class of rank zero
(`TauCeti.TopologicalKZero.mem_reduced_of_rankHom_eq_zero`) but is larger in general; on a
preconnected base it is exactly the classes of rank zero
(`TauCeti.TopologicalKZero.mem_reduced_iff_rankHom_eq_zero`). Pullback along a based map sends
reduced classes to reduced classes, and the reduced group of a point, or of a contractible
paracompact R₁ space with real or complex scalars, is zero.

The reduced group is generally a nonunital ring, which is why it is carried as an ideal of `K⁰(X)`.
The base is an arbitrary topological space, and ranks need not be bounded.

## Main definitions

* `TauCeti.TopologicalKZero.augmentation`: the augmentation `K⁰(X) →+* ℤ` at a basepoint.
* `TauCeti.TopologicalKZero.reduced`: the reduced group `Kred(X)`, the kernel of the augmentation.
* `TauCeti.TopologicalKZero.addEquivReducedProdInt`: the decomposition `K⁰(X) ≃+ Kred(X) × ℤ`.

## Main results

* `TauCeti.TopologicalKZero.mem_reduced_iff_pullback_eq_zero`: a class is reduced exactly when its
  restriction to the basepoint vanishes.
* `TauCeti.TopologicalKZero.mem_reduced_iff_rankHom_eq_zero`: over a preconnected base, the
  reduced classes are the classes of rank zero.
* `TauCeti.TopologicalKZero.pullback_mem_reduced`: naturality along based maps.
* `TauCeti.TopologicalKZero.reduced_eq_bot` and
  `TauCeti.TopologicalKZero.reduced_eq_bot_of_contractibleSpace`: the reduced group of a point or
  of a contractible space vanishes.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §2.4, for the reduced group `Kred(X)` of a based
  space as the kernel of restriction to the basepoint, and the splitting `K(X) ≅ Kred(X) ⊕ ℤ`.
* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §2.1, p. 41, for the same over a
  compact Hausdorff base.
-/

public section

namespace TauCeti.TopologicalKZero

open FiniteRankAtlas

universe u v w

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

section Augmentation

variable (𝕜) in
/-- The augmentation `K⁰(X) →+* ℤ` at a basepoint `x₀`: the rank at `x₀`, as a ring
homomorphism. It sends the class of a bundle to the dimension of its fibre over `x₀`. -/
noncomputable def augmentation (x₀ : X) : TopologicalKZero 𝕜 X →+* ℤ :=
  (FunLike.evalRingHom (LocallyConstant X ℤ) x₀).comp (rankRingHom 𝕜 X)

/-- The augmentation at `x₀` is the rank at `x₀`. -/
theorem augmentation_apply (x₀ : X) (a : TopologicalKZero 𝕜 X) :
    augmentation 𝕜 x₀ a = rankHom 𝕜 X a x₀ := by
  rw [augmentation, RingHom.comp_apply, rankRingHom_apply, FunLike.evalRingHom_apply]

/-- The augmentation of the class of a bundle is the dimension of its fibre over the basepoint. -/
@[simp]
theorem augmentation_of (x₀ : X) (A : FiniteRankAtlas 𝕜 X) :
    augmentation 𝕜 x₀ (SplitK0.of A) = A.rank x₀ := by
  rw [augmentation_apply, rankHom_of_apply]

/-- The augmentation of a difference of trivial bundles is its rank at the basepoint. -/
@[simp]
theorem augmentation_trivialHom (x₀ : X) (r : LocallyConstant X ℤ) :
    augmentation 𝕜 x₀ (trivialHom 𝕜 X r) = r x₀ := by
  rw [augmentation_apply, rankHom_trivialHom]

/-- The augmentation of a pulled-back class at `x` is the augmentation of the class at `f x`. -/
@[simp]
theorem augmentation_pullback (f : C(X, Y)) (x : X) (a : TopologicalKZero 𝕜 Y) :
    augmentation 𝕜 x (pullback 𝕜 f a) = augmentation 𝕜 (f x) a := by
  rw [augmentation_apply, augmentation_apply, rankHom_pullback, LocallyConstant.coe_comap,
    Function.comp_apply]

/-- The augmentation is restriction to the basepoint, `K⁰(X) → K⁰(pt)`, followed by the
identification `K⁰(pt) ≃+ ℤ` by rank, for any one-point space `P`. -/
theorem augmentation_eq_rankAddEquivInt_pullback {P : Type w} [TopologicalSpace P] [Unique P]
    (x₀ : X) (a : TopologicalKZero 𝕜 X) :
    augmentation 𝕜 x₀ a = rankAddEquivInt 𝕜 P (pullback 𝕜 (ContinuousMap.const P x₀) a) := by
  rw [rankAddEquivInt_apply, ← augmentation_apply, augmentation_pullback,
    ContinuousMap.const_apply]

/-- On a preconnected base, the augmentation does not depend on the basepoint. -/
theorem augmentation_eq_of_preconnectedSpace [PreconnectedSpace X] (x₀ x₁ : X) :
    augmentation 𝕜 x₀ = augmentation (X := X) 𝕜 x₁ :=
  RingHom.ext fun a ↦ by
    rw [augmentation_apply, augmentation_apply]
    exact (rankHom 𝕜 X a).apply_eq_of_preconnectedSpace x₀ x₁

end Augmentation

section Reduced

variable (𝕜) in
/-- The reduced `K⁰` of `X` at a basepoint `x₀`, `Kred(X)`: the kernel of the augmentation, that is
the classes whose restriction to the basepoint vanishes
(`TauCeti.TopologicalKZero.mem_reduced_iff_pullback_eq_zero`). It is an ideal of `K⁰(X)`, in
general without unit. -/
noncomputable def reduced (x₀ : X) : Ideal (TopologicalKZero 𝕜 X) :=
  RingHom.ker (augmentation 𝕜 x₀)

/-- A class is reduced exactly when its augmentation vanishes. -/
@[simp]
theorem mem_reduced_iff {x₀ : X} {a : TopologicalKZero 𝕜 X} :
    a ∈ reduced 𝕜 x₀ ↔ augmentation 𝕜 x₀ a = 0 :=
  RingHom.mem_ker

/-- **Reduced `K⁰` is the kernel of restriction to the basepoint.** A class is reduced exactly when
its pullback to a one-point space `P` along the inclusion of the basepoint vanishes. -/
theorem mem_reduced_iff_pullback_eq_zero {P : Type w} [TopologicalSpace P] [Unique P] {x₀ : X}
    {a : TopologicalKZero 𝕜 X} :
    a ∈ reduced 𝕜 x₀ ↔ pullback 𝕜 (ContinuousMap.const P x₀) a = 0 := by
  rw [mem_reduced_iff, augmentation_eq_rankAddEquivInt_pullback (P := P),
    AddEquivClass.map_eq_zero_iff]

/-- Reduced `K⁰` is the kernel of restriction to the subspace `{x₀}`. -/
theorem ker_pullback_subtypeVal_singleton (x₀ : X) :
    (pullback 𝕜 (.subtypeVal {x₀})).ker = (reduced 𝕜 x₀).toAddSubgroup := by
  ext a
  have h : ContinuousMap.const ({x₀} : Set X) x₀ = .subtypeVal {x₀} :=
    ContinuousMap.ext fun x ↦ x.property.symm
  rw [AddMonoidHom.mem_ker, ← h, Submodule.mem_toAddSubgroup,
    mem_reduced_iff_pullback_eq_zero (P := ({x₀} : Set X))]

/-- A class of rank zero everywhere is reduced, at every basepoint. -/
theorem mem_reduced_of_rankHom_eq_zero {x₀ : X} {a : TopologicalKZero 𝕜 X}
    (h : rankHom 𝕜 X a = 0) : a ∈ reduced 𝕜 x₀ := by
  rw [mem_reduced_iff, augmentation_apply, h, FunLike.coe_zero, Pi.zero_apply]

/-- On a preconnected base, the reduced classes are exactly the classes of rank zero. -/
theorem mem_reduced_iff_rankHom_eq_zero [PreconnectedSpace X] {x₀ : X}
    {a : TopologicalKZero 𝕜 X} : a ∈ reduced 𝕜 x₀ ↔ rankHom 𝕜 X a = 0 := by
  refine ⟨fun h ↦ LocallyConstant.ext fun x ↦ ?_, mem_reduced_of_rankHom_eq_zero⟩
  rw [mem_reduced_iff, augmentation_apply] at h
  rw [(rankHom 𝕜 X a).apply_eq_of_preconnectedSpace x x₀, h, FunLike.coe_zero, Pi.zero_apply]

/-- An integer multiple of the unit is reduced only when it is zero. -/
theorem intCast_mem_reduced_iff {x₀ : X} {n : ℤ} :
    (n : TopologicalKZero 𝕜 X) ∈ reduced 𝕜 x₀ ↔ n = 0 := by
  rw [mem_reduced_iff, map_intCast, Int.cast_id]

/-- Subtracting its augmentation from a class gives a reduced class. -/
theorem sub_augmentation_mem_reduced (x₀ : X) (a : TopologicalKZero 𝕜 X) :
    a - augmentation 𝕜 x₀ a ∈ reduced 𝕜 x₀ :=
  (augmentation 𝕜 x₀).toIntAlgHom.sub_algebraMap_apply_mem_ker a

/-- **Naturality of reduced `K⁰`.** Pullback along a based map `f : (X, x₀) → (Y, y₀)` sends
reduced classes to reduced classes. -/
theorem pullback_mem_reduced {f : C(X, Y)} {x₀ : X} {y₀ : Y} (hf : f x₀ = y₀)
    {a : TopologicalKZero 𝕜 Y} (ha : a ∈ reduced 𝕜 y₀) : pullback 𝕜 f a ∈ reduced 𝕜 x₀ := by
  rw [mem_reduced_iff, augmentation_pullback, hf, ← mem_reduced_iff]
  exact ha

/-- The reduced `K⁰` of a space with at most one point is zero. -/
theorem reduced_eq_bot [Subsingleton X] (x₀ : X) : reduced 𝕜 x₀ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun a ha ↦ rankHom_injective ?_
  rw [map_zero]
  exact LocallyConstant.ext fun x ↦ by
    rw [Subsingleton.elim x x₀, ← augmentation_apply, FunLike.coe_zero, Pi.zero_apply,
      ← mem_reduced_iff]
    exact ha

/-- The reduced `K⁰` of a contractible paracompact R₁ space is zero, for real or complex scalars:
`K⁰` of such a space is `ℤ` by rank. -/
theorem reduced_eq_bot_of_contractibleSpace [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜] [R1Space X]
    [ParacompactSpace X] [ContractibleSpace X] (x₀ : X) : reduced 𝕜 x₀ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun a ha ↦ (addEquivIntOfContractibleSpace 𝕜 X).injective ?_
  rw [map_zero, addEquivIntOfContractibleSpace_apply a x₀, ← augmentation_apply,
    ← mem_reduced_iff]
  exact ha

end Reduced

section Decomposition

variable (𝕜) in
/-- **The basepoint splitting `K⁰(X) ≃+ Kred(X) × ℤ`.** A class `a` goes to the reduced class
`a - ε(a)` and its augmentation `ε(a)`, its rank at the basepoint; a pair `(b, n)` goes back to
`b + n`. Only one copy of `ℤ` is split off, however many components `X` has. This is the
splitting `AlgHom.equivProdKer` of the augmentation, with its factors swapped. -/
noncomputable def addEquivReducedProdInt (x₀ : X) : TopologicalKZero 𝕜 X ≃+ reduced 𝕜 x₀ × ℤ :=
  (augmentation 𝕜 x₀).toIntAlgHom.equivProdKer.toAddEquiv.trans AddEquiv.prodComm

/-- The reduced component of the splitting is the class minus its augmentation. -/
@[simp]
theorem coe_addEquivReducedProdInt_fst (x₀ : X) (a : TopologicalKZero 𝕜 X) :
    ((addEquivReducedProdInt 𝕜 x₀ a).1 : TopologicalKZero 𝕜 X) = a - augmentation 𝕜 x₀ a :=
  (augmentation 𝕜 x₀).toIntAlgHom.coe_equivProdKer_apply_snd a

/-- The integer component of the splitting is the augmentation. -/
@[simp]
theorem addEquivReducedProdInt_snd (x₀ : X) (a : TopologicalKZero 𝕜 X) :
    (addEquivReducedProdInt 𝕜 x₀ a).2 = augmentation 𝕜 x₀ a :=
  (augmentation 𝕜 x₀).toIntAlgHom.equivProdKer_apply_fst a

/-- The inverse of the splitting adds the reduced class and the integer multiple of the unit. -/
@[simp]
theorem addEquivReducedProdInt_symm_apply (x₀ : X) (p : reduced 𝕜 x₀ × ℤ) :
    (addEquivReducedProdInt 𝕜 x₀).symm p = p.1 + p.2 :=
  ((augmentation 𝕜 x₀).toIntAlgHom.equivProdKer_symm_apply p.swap).trans (add_comm _ _)

end Decomposition

end TauCeti.TopologicalKZero
