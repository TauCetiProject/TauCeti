/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic
public import TauCeti.RepresentationTheory.Smooth.AugmentedIwasawaAlgebra.Basic
public import TauCeti.RingTheory.Flat.Balanced.Basic
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.RingTheory.Flat.Balanced.Projective

/-!
# The augmented Iwasawa algebra over a compact open subgroup

Let `φ : Γ → G` be an open embedding of a compact group into a topological group, for instance the
inclusion of a compact open subgroup `U`. This file describes the augmented Iwasawa algebra `A⟨G⟩`
as a right module over `A[[Γ]]`: it is free on any set of representatives of the left cosets of
the image of `Γ`, hence flat, and multiplication is an isomorphism
`A[G] ⊗_{A[Γ]} A[[Γ]] ≃ A⟨G⟩`. Since the target does not depend on `Γ`, the tensor products for
different compact open subgroups are canonically isomorphic, compatibly with one another and with
the maps from `G` and from the completed group algebras.

Right modules over a ring `R` are modules over `Rᵐᵒᵖ`, and the module structures depending on `φ`
are definitions, not instances.

## Main definitions

* `TauCeti.augmentedIwasawaAlgebra.rightModule A φ hφ`: the right `A[[Γ]]`-module `A⟨G⟩`.
* `TauCeti.augmentedIwasawaAlgebra.basisLeftTransversal hφ hS`: its basis given by a set `S` of
  representatives of the left cosets of the image of `Γ`.
* `TauCeti.augmentedIwasawaAlgebra.tensorEquiv hφ`: the isomorphism
  `A[G] ⊗_{A[Γ]} A[[Γ]] ≃ A⟨G⟩`, `m ⊗ x ↦ m * x`.

## Main results

* `TauCeti.augmentedIwasawaAlgebra.free_rightModule`,
  `TauCeti.augmentedIwasawaAlgebra.balancedFlat_rightModule`: `A⟨G⟩` is free, hence flat, as a
  right module over the completed group algebra of a compact open subgroup.

## References

* J. Shotton, *The category of finitely presented smooth mod `p` representations of `GL₂(F)`*,
  Doc. Math. 25 (2020), 143–157, Proposition 3.2 and Lemma 3.3.
-/

public section

open MulOpposite Topology

universe u v

namespace TauCeti.augmentedIwasawaAlgebra

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] [SeparatelyContinuousMul Γ]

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
theorem rightModule_smul (a : (completedGroupAlgebra A Γ)ᵐᵒᵖ) (x : augmentedIwasawaAlgebra A G) :
    letI := rightModule A φ hφ
    a • x = x * ofCompleted φ hφ a.unop :=
  (rfl)

end Module

variable {φ : Γ →* G} (hφ : IsOpenEmbedding φ) {S : Set G}

/-- The coordinate of `t * a` at `s`, for `s` and `t` in a set of representatives of the left
cosets of the image of `Γ` and `a ∈ A[[Γ]]`. -/
private theorem restrict_of_inv_mul_of_mul [DecidableEq S]
    (hS : Subgroup.IsComplement S (φ.range : Set G)) (s t : S) (a : completedGroupAlgebra A Γ) :
    cosetCompletion.restrict hφ (cosetCompletion.of A G (s : G)⁻¹ *
      (cosetCompletion.of A G (t : G) * cosetCompletion.ofCompleted φ hφ.continuous a)) =
      if t = s then a else 0 := by
  rw [← mul_assoc, ← map_mul]
  split_ifs with h
  · rw [h, inv_mul_cancel, map_one, one_mul, cosetCompletion.restrict_ofCompleted]
  · refine ((cosetCompletion.isSupportedOn_of (Set.mem_singleton _)).mul
      (cosetCompletion.isSupportedOn_ofCompleted φ hφ.continuous a)).restrict_eq_zero hφ ?_
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl, y, hy, rfl⟩ hmem
    refine h ((Subgroup.isComplement_subgroup_right_iff_bijective.1 hS).1 ?_).symm
    exact QuotientGroup.eq.2 ((Subgroup.mul_mem_cancel_right _ hy).1 hmem)

/-- The coordinates of a finite sum `∑ t * a t`. -/
private theorem restrict_of_inv_mul_sum [DecidableEq S]
    (hS : Subgroup.IsComplement S (φ.range : Set G)) (s : S) (F : Finset S)
    (a : S → completedGroupAlgebra A Γ) :
    cosetCompletion.restrict hφ (cosetCompletion.of A G (s : G)⁻¹ *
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
      op (cosetCompletion.restrict hφ (cosetCompletion.of A G (s : G)⁻¹ *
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

/-! ### The tensor product description -/

section TensorProduct

variable (φ) in
/-- The right `A[Γ]`-module structure on `A[G]` through `φ : Γ → G`, as a module over
`A[Γ]ᵐᵒᵖ`: `op a` acts by right multiplication by the image of `a`. It depends on `φ` and is not an
instance. -/
@[instance_reducible]
noncomputable def groupAlgebraRightModule :
    Module (MonoidAlgebra A Γ)ᵐᵒᵖ (MonoidAlgebra A G) :=
  Module.compHom _ (MonoidAlgebra.mapDomainRingHom A φ).op

variable (A Γ) in
/-- The left `A[Γ]`-module structure on `A[[Γ]]`: multiplication by the image of an element of
`A[Γ]`. -/
@[instance_reducible]
noncomputable def groupAlgebraLeftModule : Module (MonoidAlgebra A Γ) (completedGroupAlgebra A Γ) :=
  Module.compHom _ (MonoidAlgebra.lift A _ Γ (completedGroupAlgebra.of A Γ)).toRingHom

/-- The two maps from `A[Γ]` to `A⟨G⟩`, through `A[G]` and through `A[[Γ]]`, agree. -/
private theorem lift_of_mapDomain (hφ : Continuous φ) (a : MonoidAlgebra A Γ) :
    MonoidAlgebra.lift A _ G (of A G) (MonoidAlgebra.mapDomain φ a) =
      ofCompleted φ hφ (MonoidAlgebra.lift A _ Γ (completedGroupAlgebra.of A Γ) a) := by
  rw [MonoidAlgebra.lift_mapDomain, ← AlgHom.comp_apply]
  congr 1
  ext γ
  simp

/-- The multiplication map `A[G] ⊗_{A[Γ]} A[[Γ]] → A⟨G⟩`, `m ⊗ x ↦ m * x`. -/
private noncomputable def tensorHom (hφ : Continuous φ) :
    letI := groupAlgebraRightModule (A := A) φ
    letI := groupAlgebraLeftModule A Γ
    BalancedTensorProduct A (MonoidAlgebra A Γ) (MonoidAlgebra A G) (completedGroupAlgebra A Γ)
      →ₗ[A] augmentedIwasawaAlgebra A G :=
  letI := groupAlgebraRightModule (A := A) φ
  letI := groupAlgebraLeftModule A Γ
  BalancedTensorProduct.lift
    ((LinearMap.mul A (augmentedIwasawaAlgebra A G)).compl₁₂
      (MonoidAlgebra.lift A _ G (of A G)).toLinearMap (ofCompleted φ hφ).toLinearMap)
    fun a m x ↦ by
      change MonoidAlgebra.lift A _ G (of A G) (m * MonoidAlgebra.mapDomain φ a) *
          ofCompleted φ hφ x = MonoidAlgebra.lift A _ G (of A G) m * ofCompleted φ hφ
            (MonoidAlgebra.lift A _ Γ (completedGroupAlgebra.of A Γ) a * x)
      rw [map_mul, map_mul, lift_of_mapDomain hφ, mul_assoc]

private theorem tensorHom_tmul (hφ : Continuous φ) (m : MonoidAlgebra A G)
    (x : completedGroupAlgebra A Γ) :
    letI := groupAlgebraRightModule (A := A) φ
    letI := groupAlgebraLeftModule A Γ
    tensorHom hφ (BalancedTensorProduct.tmul A (MonoidAlgebra A Γ) m x) =
      MonoidAlgebra.lift A _ G (of A G) m * ofCompleted φ hφ x :=
  letI := groupAlgebraRightModule (A := A) φ
  letI := groupAlgebraLeftModule A Γ
  BalancedTensorProduct.lift_tmul _ _ m x

omit [TopologicalSpace G] [ContinuousMul G] [CompactSpace Γ] [SeparatelyContinuousMul Γ] in
/-- Every element of `A[G] ⊗_{A[Γ]} A[[Γ]]` is a finite sum `∑ s ⊗ a s` over representatives of the
left cosets of the image of `Γ`. -/
private theorem exists_eq_sum_tmul (hS : Subgroup.IsComplement S (φ.range : Set G)) :
    letI := groupAlgebraRightModule (A := A) φ
    letI := groupAlgebraLeftModule A Γ
    Function.Surjective (Finsupp.lsum A fun s : S ↦ BalancedTensorProduct.mk A (MonoidAlgebra A Γ)
      (M := MonoidAlgebra A G) (N := completedGroupAlgebra A Γ)
        (MonoidAlgebra.single (s : G) 1)) := by
  let _ := groupAlgebraRightModule (A := A) φ
  let _ := groupAlgebraLeftModule A Γ
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro z -
  induction z using BalancedTensorProduct.induction_on with
  | ha x y hx hy => exact add_mem hx hy
  | ht m x =>
    induction m using MonoidAlgebra.induction_linear with
    | zero => rw [BalancedTensorProduct.zero_tmul]; exact zero_mem _
    | add m m' h h' => rw [BalancedTensorProduct.add_tmul]; exact add_mem h h'
    | single g c =>
      obtain ⟨⟨s, _, γ, rfl⟩, rfl⟩ := hS.2 g
      have h : MonoidAlgebra.single ((s : G) * φ γ) c =
          op (MonoidAlgebra.single γ c) • MonoidAlgebra.single (s : G) (1 : A) := by
        change _ = MonoidAlgebra.single (s : G) (1 : A) *
          MonoidAlgebra.mapDomain φ (MonoidAlgebra.single γ c)
        rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, one_mul]
      refine ⟨Finsupp.single s (MonoidAlgebra.single γ c • x), ?_⟩
      rw [Finsupp.lsum_single, BalancedTensorProduct.mk_apply, ← BalancedTensorProduct.balance, h]

/-- **The tensor product description of the augmented Iwasawa algebra.** For an open embedding
`φ : Γ → G` of a compact group, for instance the inclusion of a compact open subgroup,
multiplication is an isomorphism `A[G] ⊗_{A[Γ]} A[[Γ]] ≃ A⟨G⟩`. -/
noncomputable def tensorEquiv :
    letI := groupAlgebraRightModule (A := A) φ
    letI := groupAlgebraLeftModule A Γ
    BalancedTensorProduct A (MonoidAlgebra A Γ) (MonoidAlgebra A G) (completedGroupAlgebra A Γ)
      ≃ₗ[A] augmentedIwasawaAlgebra A G :=
  letI := groupAlgebraRightModule (A := A) φ
  letI := groupAlgebraLeftModule A Γ
  LinearEquiv.ofBijective (tensorHom hφ.continuous) <| by
    classical
    obtain ⟨S, hS, -⟩ := φ.range.exists_isComplement_left 1
    have hsum (a : S →₀ completedGroupAlgebra A Γ) :
        tensorHom hφ.continuous (Finsupp.lsum A (fun s : S ↦ BalancedTensorProduct.mk A
          (MonoidAlgebra A Γ) (MonoidAlgebra.single (s : G) 1)) a) =
          ∑ s ∈ a.support, of A G (s : G) * ofCompleted φ hφ.continuous (a s) := by
      simp only [Finsupp.lsum_apply, Finsupp.sum, map_sum, BalancedTensorProduct.mk_apply,
        tensorHom_tmul, MonoidAlgebra.lift_single, one_smul]
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
      obtain ⟨a, rfl⟩ := exists_eq_sum_tmul hS z
      rw [hsum] at hz
      suffices a = 0 by rw [this, map_zero]
      ext1 s
      have h := restrict_of_inv_mul_sum hφ hS s a.support a
      rw [hz, ZeroMemClass.coe_zero, mul_zero, map_zero] at h
      by_contra hs
      rw [ite_eq_left (Finsupp.mem_support_iff.2 hs)] at h
      exact hs h.symm
    · intro x
      obtain ⟨F, a, rfl⟩ := exists_eq_sum hφ hS x
      refine ⟨∑ s ∈ F, BalancedTensorProduct.tmul A _ (MonoidAlgebra.single (s : G) 1) (a s), ?_⟩
      simp only [map_sum, tensorHom_tmul, MonoidAlgebra.lift_single, one_smul]

/-- `tensorEquiv` sends `m ⊗ x` to the product of the images of `m` and `x` in `A⟨G⟩`. -/
@[simp]
theorem tensorEquiv_tmul (m : MonoidAlgebra A G) (x : completedGroupAlgebra A Γ) :
    letI := groupAlgebraRightModule (A := A) φ
    letI := groupAlgebraLeftModule A Γ
    tensorEquiv hφ (BalancedTensorProduct.tmul A (MonoidAlgebra A Γ) m x) =
      MonoidAlgebra.lift A _ G (of A G) m * ofCompleted φ hφ.continuous x :=
  tensorHom_tmul hφ.continuous m x

end TensorProduct

end TauCeti.augmentedIwasawaAlgebra
