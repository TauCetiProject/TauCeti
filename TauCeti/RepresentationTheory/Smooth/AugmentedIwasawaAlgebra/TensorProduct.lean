/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.MapDomain.RightModule
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic
public import TauCeti.RepresentationTheory.Induction.Mackey.Topology
public import TauCeti.RepresentationTheory.Smooth.AugmentedIwasawaAlgebra.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Restrict
import TauCeti.LinearAlgebra.TensorProduct.Balanced.MonoidAlgebra
import TauCeti.RepresentationTheory.Smooth.AugmentedIwasawaAlgebra.Coset.Basis

/-!
# The augmented Iwasawa algebra as a tensor product

Let `φ : Γ → G` be an open embedding of a compact group into a topological group, for instance the
inclusion of a compact open subgroup `U`. This file shows that multiplication is an isomorphism
`A[G] ⊗_{A[Γ]} A[[Γ]] ≃ A⟨G⟩`, and transports the algebra structure of `A⟨G⟩` to the tensor product.
Both factors map to the tensor product by algebra homomorphisms.

Since `A⟨G⟩` does not depend on `Γ`, the algebras for different compact open subgroups are
canonically isomorphic. The comparison isomorphisms are compatible with the maps from `A[G]` and
from the completed group algebras, and satisfy the cocycle identity.

The product is not the componentwise product of the tensor factors. To multiply `h ⊗ x` by `g ⊗ y`
for a compact open subgroup `U`, put `U_g = U ∩ gUg⁻¹` and write `x = ∑ t * x_t` over
representatives `t` of `U ⧸ U_g`, with `x_t ∈ A[[U_g]]`. Then
`(h ⊗ x) * (g ⊗ y) = ∑ h t g ⊗ (g⁻¹ x_t g) y`. The left side does not mention the representatives,
so the right side does not depend on them.

The module structures on the two factors are definitions, not instances, and the one on `A[G]`
depends on `φ`. The abbreviations `tensorProduct` and `tmul` fix them, so that tensor products for
different `φ` can occur in one statement.

## Main definitions

* `TauCeti.augmentedIwasawaAlgebra.tensorProduct A φ`: the tensor product `A[G] ⊗_{A[Γ]} A[[Γ]]`.
* `TauCeti.augmentedIwasawaAlgebra.tensorEquiv hφ`: the linear isomorphism to `A⟨G⟩`,
  `m ⊗ x ↦ m * x`.
* `TauCeti.augmentedIwasawaAlgebra.tensorRing A hφ`,
  `TauCeti.augmentedIwasawaAlgebra.tensorAlgebra A hφ`: the algebra structure on the tensor
  product.
* `TauCeti.augmentedIwasawaAlgebra.tensorAlgEquiv hφ`: `tensorEquiv hφ` as an isomorphism of
  algebras.
* `TauCeti.augmentedIwasawaAlgebra.tensorIncludeLeft hφ`,
  `TauCeti.augmentedIwasawaAlgebra.tensorIncludeRight hφ`: the algebra homomorphisms from the
  factors.
* `TauCeti.augmentedIwasawaAlgebra.tensorComparison hφ hψ`: the isomorphism between the algebras
  for two compact open subgroups.

## Main results

* `TauCeti.augmentedIwasawaAlgebra.tensorComparison_trans`: the cocycle identity.
* `TauCeti.augmentedIwasawaAlgebra.tensorComparison_tmul_map`: compatibility with the maps from
  `A[G]` and from the completed group algebras.
* `TauCeti.augmentedIwasawaAlgebra.tmul_mul_tmul_eq_sum`: the product of `h ⊗ x` and `g ⊗ y` for any
  decomposition of `x`.
* `TauCeti.augmentedIwasawaAlgebra.tmul_mul_tmul_eq_sum_mackeySubgroup`: the double coset formula
  for a compact open subgroup, and `TauCeti.augmentedIwasawaAlgebra.sum_tmul_mackeySubgroup_eq`: its
  independence of the representatives.

## References

* J. Shotton, *The category of finitely presented smooth mod `p` representations of `GL₂(F)`*,
  Doc. Math. 25 (2020), 143–157, Proposition 3.2.
-/

public section

open MulOpposite Topology

universe u v

namespace TauCeti.augmentedIwasawaAlgebra

variable {A : Type u} [CommRing A] {G : Type v} [Group G] {Γ : Type*} [Group Γ]
  [TopologicalSpace Γ]

/-! ### The tensor product and its isomorphism with the algebra -/

variable (A) in
/-- The tensor product `A[G] ⊗_{A[Γ]} A[[Γ]]` along a homomorphism `φ : Γ → G`, with `A[Γ]` acting
on `A[G]` by right multiplication through `φ` and on `A[[Γ]]` by left multiplication. -/
abbrev tensorProduct (φ : Γ →* G) : Type _ :=
  letI := MonoidAlgebra.mapDomainRightModule A φ
  letI := completedGroupAlgebra.groupAlgebraLeftModule A Γ
  BalancedTensorProduct A (MonoidAlgebra A Γ) (MonoidAlgebra A G) (completedGroupAlgebra A Γ)

/-- The pure tensor `m ⊗ x` in `A[G] ⊗_{A[Γ]} A[[Γ]]`. -/
noncomputable abbrev tmul (φ : Γ →* G) (m : MonoidAlgebra A G) (x : completedGroupAlgebra A Γ) :
    tensorProduct A φ :=
  letI := MonoidAlgebra.mapDomainRightModule A φ
  letI := completedGroupAlgebra.groupAlgebraLeftModule A Γ
  BalancedTensorProduct.tmul A (MonoidAlgebra A Γ) m x

variable [TopologicalSpace G] [ContinuousMul G] [CompactSpace Γ] {φ : Γ →* G}

/-- The multiplication map `A[G] ⊗_{A[Γ]} A[[Γ]] → A⟨G⟩`, `m ⊗ x ↦ m * x`. -/
private noncomputable def tensorHom (hφ : Continuous φ) :
    tensorProduct A φ →ₗ[A] augmentedIwasawaAlgebra A G :=
  letI := MonoidAlgebra.mapDomainRightModule A φ
  letI := completedGroupAlgebra.groupAlgebraLeftModule A Γ
  BalancedTensorProduct.lift
    ((LinearMap.mul A (augmentedIwasawaAlgebra A G)).compl₁₂
      (MonoidAlgebra.lift A _ G (of A G)).toLinearMap (ofCompleted φ hφ).toLinearMap)
    fun a m x ↦ by
      simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply,
        MonoidAlgebra.mapDomainRightModule_smul, unop_op,
        completedGroupAlgebra.groupAlgebraLeftModule_smul, map_mul, lift_of_mapDomain φ hφ,
        mul_assoc]

private theorem tensorHom_tmul (hφ : Continuous φ) (m : MonoidAlgebra A G)
    (x : completedGroupAlgebra A Γ) :
    tensorHom hφ (tmul φ m x) = MonoidAlgebra.lift A _ G (of A G) m * ofCompleted φ hφ x :=
  letI := MonoidAlgebra.mapDomainRightModule A φ
  letI := completedGroupAlgebra.groupAlgebraLeftModule A Γ
  BalancedTensorProduct.lift_tmul _ _ m x

variable (hφ : IsOpenEmbedding φ)

/-- **The tensor product description of the augmented Iwasawa algebra.** For an open embedding
`φ : Γ → G` of a compact group, for instance the inclusion of a compact open subgroup,
multiplication is an isomorphism `A[G] ⊗_{A[Γ]} A[[Γ]] ≃ A⟨G⟩`. -/
noncomputable def tensorEquiv : tensorProduct A φ ≃ₗ[A] augmentedIwasawaAlgebra A G :=
  letI := MonoidAlgebra.mapDomainRightModule A φ
  letI := completedGroupAlgebra.groupAlgebraLeftModule A Γ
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
      obtain ⟨a, rfl⟩ := BalancedTensorProduct.surjective_lsum_mk_single φ
        (φ.coe_range ▸ hS.mul_eq) z
      rw [hsum] at hz
      -- The images of the representatives are the coset basis, so the coefficients vanish.
      let _ := rightModule A φ hφ.continuous
      have ha := linearIndependent_iff'.1 (basisLeftTransversal (A := A) hφ hS).linearIndependent
        a.support (fun s ↦ op (a s)) (by
          simpa only [basisLeftTransversal_apply, rightModule_smul, unop_op] using hz)
      suffices a = 0 by rw [this, map_zero]
      ext1 s
      by_contra hs
      exact hs (op_injective (ha s (Finsupp.mem_support_iff.2 hs)))
    · intro x
      obtain ⟨F, a, rfl⟩ := exists_eq_sum hφ hS x
      refine ⟨∑ s ∈ F, tmul φ (MonoidAlgebra.single (s : G) 1) (a s), ?_⟩
      simp only [map_sum, tensorHom_tmul, MonoidAlgebra.lift_single, one_smul]

/-- `tensorEquiv` sends `m ⊗ x` to the product of the images of `m` and `x` in `A⟨G⟩`. -/
@[simp]
theorem tensorEquiv_tmul (m : MonoidAlgebra A G) (x : completedGroupAlgebra A Γ) :
    tensorEquiv hφ (tmul φ m x) =
      MonoidAlgebra.lift A _ G (of A G) m * ofCompleted φ hφ.continuous x :=
  tensorHom_tmul hφ.continuous m x

/-! ### The algebra structure -/

variable (A) in
/-- The ring structure on `A[G] ⊗_{A[Γ]} A[[Γ]]` for which `tensorEquiv` is multiplicative. The
addition is that of the tensor product. It depends on `φ` and is not an instance. -/
@[expose, instance_reducible]
noncomputable def tensorRing : Ring (tensorProduct A φ) where
  __ := (inferInstance : AddCommGroup (tensorProduct A φ))
  mul z w := (tensorEquiv hφ).symm (tensorEquiv hφ z * tensorEquiv hφ w)
  one := (tensorEquiv hφ).symm 1
  mul_assoc z w t := congrArg (tensorEquiv hφ).symm <|
    (congrArg (· * tensorEquiv hφ t) ((tensorEquiv hφ).apply_symm_apply _)).trans <|
      (mul_assoc _ _ _).trans <|
        congrArg (tensorEquiv hφ z * ·) ((tensorEquiv hφ).apply_symm_apply _).symm
  one_mul z := (tensorEquiv hφ).symm_apply_eq.2 <|
    (congrArg (· * tensorEquiv hφ z) ((tensorEquiv hφ).apply_symm_apply 1)).trans (one_mul _)
  mul_one z := (tensorEquiv hφ).symm_apply_eq.2 <|
    (congrArg (tensorEquiv hφ z * ·) ((tensorEquiv hφ).apply_symm_apply 1)).trans (mul_one _)
  left_distrib z w t := (congrArg (tensorEquiv hφ).symm <| by rw [map_add, mul_add]).trans
    (map_add (tensorEquiv hφ).symm _ _)
  right_distrib z w t := (congrArg (tensorEquiv hφ).symm <| by rw [map_add, add_mul]).trans
    (map_add (tensorEquiv hφ).symm _ _)
  zero_mul z := (tensorEquiv hφ).symm_apply_eq.2 <| by simp only [map_zero, zero_mul]
  mul_zero z := (tensorEquiv hφ).symm_apply_eq.2 <| by simp only [map_zero, mul_zero]

/-- `tensorEquiv` is multiplicative for `tensorRing`. -/
private theorem tensorEquiv_mul (z w : tensorProduct A φ) :
    letI := tensorRing A hφ
    tensorEquiv hφ (z * w) = tensorEquiv hφ z * tensorEquiv hφ w :=
  (tensorEquiv hφ).apply_symm_apply _

variable (A) in
/-- The `A`-algebra structure on `A[G] ⊗_{A[Γ]} A[[Γ]]` with the multiplication of `tensorRing` and
the scalar action of the tensor product. -/
@[expose, instance_reducible]
noncomputable def tensorAlgebra :
    letI := tensorRing A hφ
    Algebra A (tensorProduct A φ) :=
  letI := tensorRing A hφ
  Algebra.ofModule
    (fun a z w ↦ (tensorEquiv hφ).injective <| by
      rw [map_smul, tensorEquiv_mul, tensorEquiv_mul, map_smul, smul_mul_assoc])
    (fun a z w ↦ (tensorEquiv hφ).injective <| by
      rw [map_smul, tensorEquiv_mul, tensorEquiv_mul, map_smul, mul_smul_comm])

/-- **The augmented Iwasawa algebra is the tensor product as an algebra**: `tensorEquiv` as an
isomorphism of algebras. -/
noncomputable def tensorAlgEquiv :
    letI := tensorRing A hφ
    letI := tensorAlgebra A hφ
    tensorProduct A φ ≃ₐ[A] augmentedIwasawaAlgebra A G :=
  letI := tensorRing A hφ
  letI := tensorAlgebra A hφ
  AlgEquiv.ofLinearEquiv (tensorEquiv hφ) (tensorEquiv_mul hφ)

/-- The map underlying `tensorAlgEquiv` is `tensorEquiv`. -/
@[simp]
theorem tensorAlgEquiv_apply (z : tensorProduct A φ) :
    letI := tensorRing A hφ
    letI := tensorAlgebra A hφ
    tensorAlgEquiv hφ z = tensorEquiv hφ z :=
  (rfl)

/-- The algebra homomorphism `A[G] → A[G] ⊗_{A[Γ]} A[[Γ]]`, `m ↦ m ⊗ 1`. -/
noncomputable def tensorIncludeLeft :
    letI := tensorRing A hφ
    letI := tensorAlgebra A hφ
    MonoidAlgebra A G →ₐ[A] tensorProduct A φ :=
  letI := tensorRing A hφ
  letI := tensorAlgebra A hφ
  (tensorAlgEquiv hφ).symm.toAlgHom.comp (MonoidAlgebra.lift A _ G (of A G))

@[simp]
theorem tensorIncludeLeft_apply (m : MonoidAlgebra A G) :
    letI := tensorRing A hφ
    letI := tensorAlgebra A hφ
    tensorIncludeLeft hφ m = tmul φ m 1 :=
  letI := tensorRing A hφ
  letI := tensorAlgebra A hφ
  (tensorAlgEquiv hφ).symm_apply_eq.2 <| by simp

/-- The algebra homomorphism `A[[Γ]] → A[G] ⊗_{A[Γ]} A[[Γ]]`, `x ↦ 1 ⊗ x`. -/
noncomputable def tensorIncludeRight :
    letI := tensorRing A hφ
    letI := tensorAlgebra A hφ
    completedGroupAlgebra A Γ →ₐ[A] tensorProduct A φ :=
  letI := tensorRing A hφ
  letI := tensorAlgebra A hφ
  (tensorAlgEquiv hφ).symm.toAlgHom.comp (ofCompleted φ hφ.continuous)

@[simp]
theorem tensorIncludeRight_apply (x : completedGroupAlgebra A Γ) :
    letI := tensorRing A hφ
    letI := tensorAlgebra A hφ
    tensorIncludeRight hφ x = tmul φ 1 x :=
  letI := tensorRing A hφ
  letI := tensorAlgebra A hφ
  (tensorAlgEquiv hφ).symm_apply_eq.2 <| by simp

/-- A pure tensor `m ⊗ x` is the product of `m ⊗ 1` and `1 ⊗ x`. -/
theorem tmul_one_mul_one_tmul (m : MonoidAlgebra A G) (x : completedGroupAlgebra A Γ) :
    letI := tensorRing A hφ
    tmul φ m 1 * tmul φ 1 x = tmul φ m x :=
  letI := tensorRing A hφ
  (tensorEquiv hφ).injective <| by
    simp only [tensorEquiv_mul, tensorEquiv_tmul, map_one, one_mul, mul_one]

/-! ### Comparison between compact open subgroups -/

section Comparison

variable {Δ Ξ : Type*} [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ] {ψ : Δ →* G}
  (hψ : IsOpenEmbedding ψ) [Group Ξ] [TopologicalSpace Ξ] [CompactSpace Ξ]

/-- **The comparison isomorphism** between the tensor products `A[G] ⊗_{A[Γ]} A[[Γ]]` and
`A[G] ⊗_{A[Δ]} A[[Δ]]` for two compact open subgroups: both are `A⟨G⟩`. -/
noncomputable def tensorComparison :
    letI := tensorRing A hφ
    letI := tensorAlgebra A hφ
    letI := tensorRing A hψ
    letI := tensorAlgebra A hψ
    tensorProduct A φ ≃ₐ[A] tensorProduct A ψ :=
  letI := tensorRing A hφ
  letI := tensorAlgebra A hφ
  letI := tensorRing A hψ
  letI := tensorAlgebra A hψ
  (tensorAlgEquiv hφ).trans (tensorAlgEquiv hψ).symm

/-- The comparison isomorphism is the one compatible with the isomorphisms to `A⟨G⟩`. -/
@[simp]
theorem tensorEquiv_tensorComparison (z : tensorProduct A φ) :
    letI := tensorRing A hφ
    letI := tensorAlgebra A hφ
    letI := tensorRing A hψ
    letI := tensorAlgebra A hψ
    tensorEquiv hψ (tensorComparison hφ hψ z) = tensorEquiv hφ z :=
  (tensorEquiv hψ).apply_symm_apply _

/-- **The cocycle identity** for the comparison isomorphisms of three compact open subgroups. -/
@[simp]
theorem tensorComparison_trans {χ : Ξ →* G} (hχ : IsOpenEmbedding χ) :
    letI := tensorRing A hφ
    letI := tensorAlgebra A hφ
    letI := tensorRing A hψ
    letI := tensorAlgebra A hψ
    letI := tensorRing A hχ
    letI := tensorAlgebra A hχ
    (tensorComparison (A := A) hφ hψ).trans (tensorComparison hψ hχ) = tensorComparison hφ hχ :=
  letI := tensorRing A hφ
  letI := tensorAlgebra A hφ
  letI := tensorRing A hψ
  letI := tensorAlgebra A hψ
  letI := tensorRing A hχ
  letI := tensorAlgebra A hχ
  AlgEquiv.ext fun z ↦ (tensorEquiv hχ).injective <| by
    rw [AlgEquiv.trans_apply, tensorEquiv_tensorComparison, tensorEquiv_tensorComparison,
      tensorEquiv_tensorComparison]

/-- **Compatibility of the comparison with the maps from the factors.** If `α : Ξ → Γ` and
`β : Ξ → Δ` have the same composite to `G`, for instance the inclusions of the intersection of two
compact open subgroups, then the comparison sends `m ⊗ α_*(x)` to `m ⊗ β_*(x)`. -/
theorem tensorComparison_tmul_map (α : Ξ →* Γ) (hα : Continuous α) (β : Ξ →* Δ)
    (hβ : Continuous β) (h : φ.comp α = ψ.comp β) (m : MonoidAlgebra A G)
    (x : completedGroupAlgebra A Ξ) :
    letI := tensorRing A hφ
    letI := tensorAlgebra A hφ
    letI := tensorRing A hψ
    letI := tensorAlgebra A hψ
    tensorComparison hφ hψ (tmul φ m (completedGroupAlgebra.map A α hα x)) =
      tmul ψ m (completedGroupAlgebra.map A β hβ x) :=
  (tensorEquiv hψ).injective <| by
    simp only [tensorEquiv_tensorComparison, tensorEquiv_tmul, ofCompleted_map, h]

/-- The comparison isomorphisms are compatible with the maps from `A[G]`. -/
@[simp]
theorem tensorComparison_tmul_one (m : MonoidAlgebra A G) :
    letI := tensorRing A hφ
    letI := tensorAlgebra A hφ
    letI := tensorRing A hψ
    letI := tensorAlgebra A hψ
    tensorComparison hφ hψ (tmul φ m 1) = tmul ψ m 1 :=
  (tensorEquiv hψ).injective <| by
    simp only [tensorEquiv_tensorComparison, tensorEquiv_tmul, map_one]

end Comparison

/-! ### The product of pure tensors -/

/-- **The product of pure tensors.** Let `α` and `χ` be homomorphisms from a compact group `Δ` to
`Γ` with `φ(α(δ)) g = g φ(χ(δ))`, for instance the inclusion of `Γ ∩ gΓg⁻¹` and conjugation by
`g⁻¹`. If `x = ∑ t_i * α_*(x_i)`, then `(h ⊗ x) * (g ⊗ y) = ∑ h φ(t_i) g ⊗ χ_*(x_i) * y`. -/
theorem tmul_mul_tmul_eq_sum {Δ ι : Type*} [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ]
    (α : Δ →* Γ) (hα : Continuous α) (χ : Δ →* Γ) (hχ : Continuous χ) {g : G}
    (hg : ∀ δ, φ (α δ) * g = g * φ (χ δ)) (h : G) (s : Finset ι) (t : ι → Γ)
    (a : ι → completedGroupAlgebra A Δ) (y : completedGroupAlgebra A Γ) :
    letI := tensorRing A hφ
    tmul φ (MonoidAlgebra.single h 1)
        (∑ i ∈ s, completedGroupAlgebra.of A Γ (t i) * completedGroupAlgebra.map A α hα (a i)) *
      tmul φ (MonoidAlgebra.single g 1) y =
      ∑ i ∈ s, tmul φ (MonoidAlgebra.single (h * φ (t i) * g) 1)
        (completedGroupAlgebra.map A χ hχ (a i) * y) := by
  refine (tensorEquiv hφ).injective ?_
  have hmove (i : ι) : ofCompleted (φ.comp α) (hφ.continuous.comp hα) (a i) * of A G g =
      of A G g * ofCompleted (φ.comp χ) (hφ.continuous.comp hχ) (a i) :=
    ofCompleted_mul_of _ _ _ _ hg (a i)
  rw [tensorEquiv_mul, map_sum]
  simp only [tensorEquiv_tmul, MonoidAlgebra.lift_single, one_smul, map_sum, map_mul,
    ofCompleted_of, ofCompleted_map, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_assoc]
  rw [← mul_assoc (ofCompleted _ _ (a i)), hmove, mul_assoc]

section Mackey

variable {U : Subgroup G} [CompactSpace U] (hU : IsOpen (U : Set G)) (h g : G)
  (x y : completedGroupAlgebra A U)

/-- **The double coset formula for the product.** Let `U` be a compact open subgroup of `G`, let
`g : G`, put `U_g = U ∩ gUg⁻¹`, and let `T` be a set of representatives of `U ⧸ U_g`. Then
`(h ⊗ x) * (g ⊗ y) = ∑ h t g ⊗ (g⁻¹ x_t g) y`, summed over `t ∈ T`, where `x_t ∈ A[[U_g]]` is the
restriction of `t⁻¹ * x`, so that `x = ∑ t * x_t`. -/
theorem tmul_mul_tmul_eq_sum_mackeySubgroup {T : Set U} [Fintype T]
    (hT : Subgroup.IsComplement T ((mackeySubgroup g U U).subgroupOf U : Set U)) :
    haveI : ((mackeySubgroup g U U).subgroupOf U).FiniteIndex :=
      OpenSubgroup.finiteIndex_toSubgroup ⟨_, U.isOpen_mackeySubgroup_subgroupOf U hU g⟩
    letI := tensorRing A (φ := U.subtype) hU.isOpenEmbedding_subtypeVal
    tmul U.subtype (MonoidAlgebra.single h 1) x * tmul U.subtype (MonoidAlgebra.single g 1) y =
      ∑ t : T, tmul U.subtype (MonoidAlgebra.single (h * (t : U) * g) 1)
        (completedGroupAlgebra.map A (mackeyToH g U U) (U.continuous_mackeyToH U g)
          (completedGroupAlgebra.restrict A (U.isOpen_mackeySubgroup_subgroupOf U hU g)
            (completedGroupAlgebra.of A U (t : U)⁻¹ * x)) * y) := by
  let W : OpenSubgroup U := ⟨_, U.isOpen_mackeySubgroup_subgroupOf U hU g⟩
  have : ((mackeySubgroup g U U).subgroupOf U).FiniteIndex := W.finiteIndex_toSubgroup
  have : CompactSpace ((mackeySubgroup g U U).subgroupOf U) := W.compactSpace_toSubgroup
  conv_lhs =>
    rw [← completedGroupAlgebra.sum_of_mul_map_restrict A
      (U.isOpen_mackeySubgroup_subgroupOf U hU g) hT x]
  exact tmul_mul_tmul_eq_sum (φ := U.subtype) hU.isOpenEmbedding_subtypeVal _
    (Subgroup.continuous_subtype _) (mackeyToH g U U) (U.continuous_mackeyToH U g)
    (fun δ ↦ by simp [mul_assoc]) h Finset.univ (fun t : T ↦ (t : U)) _ y

/-- **The double coset formula does not depend on the representatives**: two sets of
representatives of `U ⧸ (U ∩ gUg⁻¹)` give the same sum in
`tmul_mul_tmul_eq_sum_mackeySubgroup`. -/
theorem sum_tmul_mackeySubgroup_eq {S T : Set U} [Fintype S] [Fintype T]
    (hS : Subgroup.IsComplement S ((mackeySubgroup g U U).subgroupOf U : Set U))
    (hT : Subgroup.IsComplement T ((mackeySubgroup g U U).subgroupOf U : Set U)) :
    haveI : ((mackeySubgroup g U U).subgroupOf U).FiniteIndex :=
      OpenSubgroup.finiteIndex_toSubgroup ⟨_, U.isOpen_mackeySubgroup_subgroupOf U hU g⟩
    letI term (t : U) : tensorProduct A U.subtype :=
      tmul U.subtype (MonoidAlgebra.single (h * t * g) 1)
        (completedGroupAlgebra.map A (mackeyToH g U U) (U.continuous_mackeyToH U g)
          (completedGroupAlgebra.restrict A (U.isOpen_mackeySubgroup_subgroupOf U hU g)
            (completedGroupAlgebra.of A U t⁻¹ * x)) * y)
    ∑ s : S, term s = ∑ t : T, term t :=
  (tmul_mul_tmul_eq_sum_mackeySubgroup hU h g x y hS).symm.trans
    (tmul_mul_tmul_eq_sum_mackeySubgroup hU h g x y hT)

end Mackey

end TauCeti.augmentedIwasawaAlgebra
