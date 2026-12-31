/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.AugmentedIwasawaAlgebra.Basic
public import TauCeti.RingTheory.Flat.Balanced.Basic
import TauCeti.RingTheory.Flat.Balanced.Projective

/-!
# The augmented Iwasawa algebra over a compact open subgroup

Let `φ : Γ → G` be an open embedding of a compact group into a topological group, for instance the
inclusion of a compact open subgroup `U`. This file describes the augmented Iwasawa algebra `A⟨G⟩`
as a right module over `A[[Γ]]`: it is free on any set of representatives of the left cosets of
the image of `Γ`, hence flat. The tensor product description `A[G] ⊗_{A[Γ]} A[[Γ]] ≃ A⟨G⟩`, which
follows, is in `TauCeti.RepresentationTheory.Smooth.AugmentedIwasawaAlgebra.TensorProduct`.

The basis is the analogue for `A⟨G⟩` of `TauCeti.completedGroupAlgebra.basisLeftTransversal`, the
basis of `R[[G]]` over `R[[H]]` for an open subgroup `H`. That result needs `H` to have finite
index, but no compactness. Here the index may be infinite, but the subgroup has to be compact: an
element of `A⟨G⟩` has compact support, so only finitely many of its coordinates are nonzero. When
`G` is compact, the two bases correspond under
`TauCeti.augmentedIwasawaAlgebra.completedGroupAlgebraEquiv`.

Right modules over a ring `R` are modules over `Rᵐᵒᵖ`, and the module structures depending on `φ`
are definitions, not instances.

## Main definitions

* `TauCeti.augmentedIwasawaAlgebra.rightModule A φ hφ`: the right `A[[Γ]]`-module `A⟨G⟩`.
* `TauCeti.augmentedIwasawaAlgebra.basisLeftTransversal hφ hS`: its basis given by a set `S` of
  representatives of the left cosets of the image of `Γ`.

## Main results

* `TauCeti.augmentedIwasawaAlgebra.smulCommClass_rightModule`,
  `TauCeti.augmentedIwasawaAlgebra.isScalarTower_rightModule`: the right action commutes with left
  multiplication by `A⟨G⟩` and is compatible with the action of `A`.
* `TauCeti.augmentedIwasawaAlgebra.free_rightModule`,
  `TauCeti.augmentedIwasawaAlgebra.balancedFlat_rightModule`: `A⟨G⟩` is free, hence flat, as a
  right module over the completed group algebra of a compact open subgroup.

## References

* J. Shotton, *The category of finitely presented smooth mod `p` representations of `GL₂(F)`*,
  Doc. Math. 25 (2020), 143–157, Lemma 3.3.
-/

public section

open MulOpposite Topology

universe u v

namespace TauCeti.augmentedIwasawaAlgebra

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]

section Module

variable (φ : Γ →* G) (hφ : Continuous φ)

variable (A) in
/-- The right `A[[Γ]]`-module structure on `A⟨G⟩`, as a module over `A[[Γ]]ᵐᵒᵖ`: `op a` acts by
right multiplication by the image of `a`. It depends on `φ` and is not an instance. -/
@[instance_reducible]
noncomputable def rightModule :
    Module (completedGroupAlgebra A Γ)ᵐᵒᵖ (augmentedIwasawaAlgebra A G) :=
  Module.compHom _ (ofCompleted (A := A) φ hφ).toRingHom.op

/-- The right action of `rightModule` is right multiplication by the image in `A⟨G⟩`. -/
@[simp]
theorem rightModule_smul (a : (completedGroupAlgebra A Γ)ᵐᵒᵖ) (x : augmentedIwasawaAlgebra A G) :
    letI := rightModule A φ hφ
    a • x = x * ofCompleted φ hφ a.unop :=
  (rfl)

/-- The right `A[[Γ]]`-action of `rightModule` commutes with left multiplication by `A⟨G⟩`, so
`A⟨G⟩` is a bimodule and `A⟨G⟩ ⊗_{A[[Γ]]} W` is a left `A⟨G⟩`-module
(`TauCeti.BalancedTensorProduct.leftModule`). -/
theorem smulCommClass_rightModule :
    letI := rightModule A φ hφ
    SMulCommClass (augmentedIwasawaAlgebra A G) (completedGroupAlgebra A Γ)ᵐᵒᵖ
      (augmentedIwasawaAlgebra A G) :=
  SMul.comp.smulCommClass' (α := augmentedIwasawaAlgebra A G) (β := augmentedIwasawaAlgebra A G)
    (ofCompleted (A := A) φ hφ).toRingHom.op

/-- The right `A[[Γ]]`-action of `rightModule` is compatible with the action of `A`. -/
theorem isScalarTower_rightModule :
    letI := rightModule A φ hφ
    IsScalarTower A (completedGroupAlgebra A Γ)ᵐᵒᵖ (augmentedIwasawaAlgebra A G) :=
  letI := rightModule A φ hφ
  ⟨fun r a x ↦ by simp only [rightModule_smul, unop_smul, map_smul, mul_smul_comm]⟩

end Module

variable {φ : Γ →* G} (hφ : IsOpenEmbedding φ) {S : Set G}

/-- The coordinate of `t * a` at `s`, for `s` and `t` in a set of representatives of the left
cosets of the image of `Γ` and `a ∈ A[[Γ]]`. -/
private theorem restrict_of_inv_mul_of_mul [DecidableEq S]
    (hS : Subgroup.IsComplement S (φ.range : Set G)) (s t : S) (a : completedGroupAlgebra A Γ) :
    cosetCompletion.restrict hφ.isOpenMap hφ.injective (cosetCompletion.of A G (s : G)⁻¹ *
      (cosetCompletion.of A G (t : G) * cosetCompletion.ofCompleted φ hφ.continuous a)) =
      if t = s then a else 0 := by
  rw [← mul_assoc, ← map_mul, cosetCompletion.restrict_mul_ofCompleted]
  split_ifs with h
  · rw [h, inv_mul_cancel, map_one, cosetCompletion.restrict_one, one_mul]
  · rw [cosetCompletion.restrict_of_notMem, zero_mul]
    exact fun hmem ↦ h ((Subgroup.isComplement_subgroup_right_iff_bijective.1 hS).1
      (QuotientGroup.eq.2 hmem)).symm

/-- The coordinates of a finite sum `∑ t * a t`. -/
private theorem restrict_of_inv_mul_sum [DecidableEq S]
    (hS : Subgroup.IsComplement S (φ.range : Set G)) (s : S) (F : Finset S)
    (a : S → completedGroupAlgebra A Γ) :
    cosetCompletion.restrict hφ.isOpenMap hφ.injective (cosetCompletion.of A G (s : G)⁻¹ *
      ((∑ t ∈ F, of A G (t : G) * ofCompleted φ hφ.continuous (a t) :
        augmentedIwasawaAlgebra A G) : cosetCompletion A G)) = if s ∈ F then a s else 0 := by
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, coe_of, coe_ofCompleted,
    Finset.mul_sum, map_sum, restrict_of_inv_mul_of_mul hφ hS, Finset.sum_ite_eq']

section Basis

variable (hS : Subgroup.IsComplement S (φ.range : Set G))

/-- **The coset basis of the augmented Iwasawa algebra.** Let `φ : Γ → G` be an open embedding of
a compact group, for instance the inclusion of a compact open subgroup. The elements of a set `S`
of representatives of the left cosets of its image form a basis of `A⟨G⟩` as a right
`A[[Γ]]`-module. The coordinate of `x` at `s` is the restriction of `s⁻¹ * x` to `Γ`
(`basisLeftTransversal_repr_apply`). -/
noncomputable def basisLeftTransversal :
    letI := rightModule A φ hφ.continuous
    Module.Basis S (completedGroupAlgebra A Γ)ᵐᵒᵖ (augmentedIwasawaAlgebra A G) :=
  letI := rightModule A φ hφ.continuous
  .mk (v := fun s : S ↦ of A G (s : G))
    (by
      classical
      refine linearIndependent_iff'.2 fun F a ha s hs ↦ unop_injective ?_
      simp only [rightModule_smul] at ha
      have h := restrict_of_inv_mul_sum hφ hS s F fun t ↦ (a t).unop
      rwa [ha, ZeroMemClass.coe_zero, mul_zero, map_zero, ite_eq_left hs, eq_comm] at h)
    (by
      rintro x -
      obtain ⟨F, a, rfl⟩ := exists_eq_sum hφ hS x
      exact Submodule.sum_mem _ fun s _ ↦
        Submodule.smul_mem _ (op (a s)) (Submodule.subset_span ⟨s, rfl⟩))

/-- The basis vector of `basisLeftTransversal` at `s` is the group element `s`. -/
@[simp]
theorem basisLeftTransversal_apply (s : S) :
    letI := rightModule A φ hφ.continuous
    basisLeftTransversal (A := A) hφ hS s = of A G (s : G) :=
  letI := rightModule A φ hφ.continuous
  Module.Basis.mk_apply ..

/-- The coordinate of `x` at `s` for `basisLeftTransversal` is the restriction of `s⁻¹ * x`. -/
@[simp]
theorem basisLeftTransversal_repr_apply (x : augmentedIwasawaAlgebra A G) (s : S) :
    letI := rightModule A φ hφ.continuous
    (basisLeftTransversal hφ hS).repr x s =
      op (cosetCompletion.restrict hφ.isOpenMap hφ.injective (cosetCompletion.of A G (s : G)⁻¹ *
        (x : cosetCompletion A G))) := by
  classical
  let _ := rightModule A φ hφ.continuous
  have hx := (basisLeftTransversal hφ hS).linearCombination_repr x
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, rightModule_smul,
    basisLeftTransversal_apply] at hx
  have h := restrict_of_inv_mul_sum hφ hS s ((basisLeftTransversal hφ hS).repr x).support
    fun t ↦ ((basisLeftTransversal hφ hS).repr x t).unop
  rw [hx] at h
  rw [h]
  split_ifs with hs
  · rw [op_unop]
  · rw [op_zero, Finsupp.notMem_support_iff.1 hs]

end Basis

section Free

include hφ

/-- **The augmented Iwasawa algebra is free** as a right module over the completed group algebra of
a compact open subgroup. -/
theorem free_rightModule :
    letI := rightModule A φ hφ.continuous
    Module.Free (completedGroupAlgebra A Γ)ᵐᵒᵖ (augmentedIwasawaAlgebra A G) :=
  letI := rightModule A φ hφ.continuous
  .of_basis (basisLeftTransversal hφ (φ.range.exists_isComplement_left 1).choose_spec.1)

/-- **The augmented Iwasawa algebra is flat** as a right module over the completed group algebra of
a compact open subgroup. -/
theorem balancedFlat_rightModule :
    letI := rightModule A φ hφ.continuous
    Module.BalancedFlat (completedGroupAlgebra A Γ)ᵐᵒᵖ (augmentedIwasawaAlgebra A G) :=
  letI := rightModule A φ hφ.continuous
  have := free_rightModule (A := A) hφ
  inferInstance

end Free

end TauCeti.augmentedIwasawaAlgebra
