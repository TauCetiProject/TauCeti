/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PontryaginDual.Functoriality
public import TauCeti.Topology.Algebra.RestrictedProduct.PontryaginDual
import TauCeti.Topology.Algebra.RestrictedProduct.Congr.Right

/-!
# Pontryagin duals of products and direct sums

Restriction to the factors identifies the characters of an arbitrary product of topological
groups with finitely supported families of characters. For compact factors this identification
is a topological isomorphism onto the discrete direct sum of the duals. Dually, the direct sum
of discrete groups has as its dual the full product of the compact duals.

These are the extreme cases of `PontryaginDual.restrictedProductMulEquiv` and
`PontryaginDual.restrictedProductContinuousMulEquiv`, with reference subgroups the whole group
and the trivial subgroup respectively. We realize a direct sum as a restricted product with
trivial reference subgroups for arbitrary index types.
-/

public section

open Filter Set
open scoped RestrictedProduct

namespace PontryaginDual

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]

/-- Algebraic duality of products: the characters of the full product correspond to finitely
supported families of characters, by restriction to each factor. -/
noncomputable def piMulEquivRestrictedProduct :
    PontryaginDual (∀ i, G i) ≃*
      (Πʳ i, [PontryaginDual (G i), (⊥ : Subgroup (PontryaginDual (G i)))]) :=
  let e := (TauCeti.restrictedProductTopContinuousMulEquiv (G := G) cofinite).pontryaginDual
  (e.toMulEquiv.trans (restrictedProductMulEquiv fun _ ↦ ⊤)).trans
    (TauCeti.restrictedProductCongrRight (fun i ↦ (⊤ : Subgroup (G i)).pontryaginAnnihilator)
      (fun _ ↦ ⊥) (fun _ ↦ MulEquiv.refl _) (.of_forall fun i ↦ by
        simpa only [Subgroup.pontryaginAnnihilator_top, MulEquiv.coe_refl] using
          (Set.bijOn_id ((⊥ : Subgroup (PontryaginDual (G i))) : Set (PontryaginDual (G i))))))

/-- Each coordinate of the product-dual isomorphism is restriction along the single-factor
inclusion. -/
@[simp]
theorem piMulEquivRestrictedProduct_apply_apply [DecidableEq ι]
    (χ : PontryaginDual (∀ i, G i)) (i : ι) (x : G i) :
    piMulEquivRestrictedProduct χ i x = χ (Pi.mulSingle i x) := by
  simp only [piMulEquivRestrictedProduct, MulEquiv.trans_apply,
    TauCeti.restrictedProductCongrRight_apply, MulEquiv.refl_apply, restrictedProductMulEquiv_apply,
    restrictMulSingle_apply_apply]
  -- The algebraic equivalence uses the underlying map of the continuous dual equivalence.
  change (TauCeti.restrictedProductTopContinuousMulEquiv cofinite).pontryaginDual χ
    (RestrictedProduct.mulSingle (fun i ↦ (⊤ : Subgroup (G i))) i x) = χ (Pi.mulSingle i x)
  rw [ContinuousMulEquiv.pontryaginDual_apply]
  congr 1
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [RestrictedProduct.mulSingle_eq_of_ne _ _ hj, Pi.mulSingle_eq_of_ne hj]

/-- Reconstruct a character of the product by taking the finite product of the local values. -/
@[simp]
theorem piMulEquivRestrictedProduct_symm_apply_apply
    (ψ : Πʳ i, [PontryaginDual (G i), (⊥ : Subgroup (PontryaginDual (G i)))])
    (x : ∀ i, G i) :
    piMulEquivRestrictedProduct.symm ψ x = ∏ᶠ i, ψ i (x i) := by
  simp only [piMulEquivRestrictedProduct, MulEquiv.symm_trans, MulEquiv.trans_apply]
  -- The underlying inverse of the dual equivalence is precomposition by the inverse.
  let e := (TauCeti.restrictedProductTopContinuousMulEquiv (G := G) cofinite).pontryaginDual
  have he : e.toMulEquiv.symm = e.symm.toMulEquiv := rfl
  rw [he]
  simp [e, ContinuousMulEquiv.pontryaginDual_symm_apply]

/-- Every continuous character of a product depends on only finitely many coordinates. -/
theorem exists_finset_forall_eq_of_pi (χ : PontryaginDual (∀ i, G i)) :
    ∃ S : Finset ι, ∀ x y : ∀ i, G i, (∀ i ∈ S, x i = y i) → χ x = χ y := by
  classical
  let ψ := piMulEquivRestrictedProduct χ
  have hf : {i | ψ i ≠ 1}.Finite :=
    mem_cofinite.mp (ψ.eventually.mono fun _ hi ↦ Subgroup.mem_bot.mp hi)
  refine ⟨hf.toFinset, fun x y hxy ↦ ?_⟩
  have hsupport (z : ∀ i, G i) : Function.mulSupport (fun i ↦ ψ i (z i)) ⊆ hf.toFinset := by
    intro i hi
    by_contra hn
    have he : ψ i = 1 := by simpa using hn
    exact hi (by simp [he])
  rw [← piMulEquivRestrictedProduct.symm_apply_apply χ,
    piMulEquivRestrictedProduct_symm_apply_apply, piMulEquivRestrictedProduct_symm_apply_apply,
    finprod_eq_prod_of_mulSupport_subset _ (hsupport x),
    finprod_eq_prod_of_mulSupport_subset _ (hsupport y)]
  exact Finset.prod_congr rfl fun i hi ↦ congrArg (ψ i) (hxy i hi)

/-- For compact factors, the product-dual isomorphism is an isomorphism of topological groups.
The target, a direct sum of discrete duals, is discrete. -/
noncomputable def piContinuousMulEquivRestrictedProduct [∀ i, CompactSpace (G i)] :
    PontryaginDual (∀ i, G i) ≃ₜ*
      (Πʳ i, [PontryaginDual (G i), (⊥ : Subgroup (PontryaginDual (G i)))]) where
  toMulEquiv := piMulEquivRestrictedProduct
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- The compact-product duality isomorphism has the general algebraic product-dual isomorphism
as its underlying multiplicative equivalence. -/
@[simp]
theorem coe_piContinuousMulEquivRestrictedProduct [∀ i, CompactSpace (G i)] :
    (piContinuousMulEquivRestrictedProduct (G := G) : PontryaginDual (∀ i, G i) ≃*
      (Πʳ i, [PontryaginDual (G i), (⊥ : Subgroup (PontryaginDual (G i)))])) =
        piMulEquivRestrictedProduct :=
  (rfl)

/-- The compact-product duality isomorphism acts by restriction to the individual factor. -/
@[simp]
theorem piContinuousMulEquivRestrictedProduct_apply_apply [∀ i, CompactSpace (G i)]
    [DecidableEq ι] (χ : PontryaginDual (∀ i, G i)) (i : ι) (x : G i) :
    piContinuousMulEquivRestrictedProduct χ i x = χ (Pi.mulSingle i x) :=
  piMulEquivRestrictedProduct_apply_apply χ i x

/-- The inverse compact-product duality isomorphism is evaluation by a finite product. -/
@[simp]
theorem piContinuousMulEquivRestrictedProduct_symm_apply_apply [∀ i, CompactSpace (G i)]
    (ψ : Πʳ i, [PontryaginDual (G i), (⊥ : Subgroup (PontryaginDual (G i)))])
    (x : ∀ i, G i) :
    piContinuousMulEquivRestrictedProduct.symm ψ x = ∏ᶠ i, ψ i (x i) :=
  piMulEquivRestrictedProduct_symm_apply_apply ψ x

/-- The dual of the direct sum of discrete groups is the full product of their duals, with
its product topology. -/
noncomputable def restrictedProductBotContinuousMulEquivPi [∀ i, DiscreteTopology (G i)] :
    PontryaginDual (Πʳ i, [G i, (⊥ : Subgroup (G i))]) ≃ₜ*
      (∀ i, PontryaginDual (G i)) := by
  let e := TauCeti.restrictedProductCongrRightContinuousMulEquiv
    (fun i ↦ (⊥ : Subgroup (G i)).pontryaginAnnihilator) (fun _ ↦ ⊤)
    (fun i ↦ ContinuousMulEquiv.refl (PontryaginDual (G i))) (.of_forall fun i ↦ by
      simpa only [Subgroup.pontryaginAnnihilator_bot, ContinuousMulEquiv.coe_refl] using
        (Set.bijOn_id ((⊤ : Subgroup (PontryaginDual (G i))) : Set (PontryaginDual (G i)))))
  exact ((restrictedProductContinuousMulEquiv (fun _ ↦ ⊥)
    (fun _ ↦ isOpen_discrete _) (.of_forall fun i ↦ by simp [Subgroup.coe_bot])).trans e).trans
      (TauCeti.restrictedProductTopContinuousMulEquiv cofinite)

/-- Direct-sum duality restricts a character to each coordinate. -/
@[simp]
theorem restrictedProductBotContinuousMulEquivPi_apply_apply [∀ i, DiscreteTopology (G i)]
    [DecidableEq ι] (χ : PontryaginDual (Πʳ i, [G i, (⊥ : Subgroup (G i))]))
    (i : ι) (x : G i) :
    restrictedProductBotContinuousMulEquivPi χ i x =
      χ (RestrictedProduct.mulSingle (fun i ↦ (⊥ : Subgroup (G i))) i x) := by
  simp [restrictedProductBotContinuousMulEquivPi]

/-- Direct-sum duality assembles local characters by the finite product of their values. -/
@[simp]
theorem restrictedProductBotContinuousMulEquivPi_symm_apply_apply [∀ i, DiscreteTopology (G i)]
    (ψ : ∀ i, PontryaginDual (G i)) (x : Πʳ i, [G i, (⊥ : Subgroup (G i))]) :
    restrictedProductBotContinuousMulEquivPi.symm ψ x = ∏ᶠ i, ψ i (x i) := by
  simp [restrictedProductBotContinuousMulEquivPi]
  rfl

end PontryaginDual
