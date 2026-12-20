/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PontryaginDual.Functoriality
public import TauCeti.Topology.Algebra.RestrictedProduct.PontryaginDual
import TauCeti.Topology.Algebra.RestrictedProduct.Congr.Basic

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
  let e := (Filter.restrictedProductTopContinuousMulEquiv (G := G) cofinite).pontryaginDual
  (e.toMulEquiv.trans (restrictedProductMulEquiv fun _ ↦ ⊤)).trans
    (TauCeti.restrictedProductCongr (fun i ↦ (⊤ : Subgroup (G i)).pontryaginAnnihilator)
      (fun _ ↦ ⊥) (.of_forall fun _ ↦ Subgroup.pontryaginAnnihilator_top))

/-- Each coordinate of the product-dual isomorphism is restriction along the single-factor
inclusion. -/
@[simp]
theorem piMulEquivRestrictedProduct_apply_apply [DecidableEq ι]
    (χ : PontryaginDual (∀ i, G i)) (i : ι) (x : G i) :
    piMulEquivRestrictedProduct χ i x = χ (Pi.mulSingle i x) := by
  simp only [piMulEquivRestrictedProduct, MulEquiv.trans_apply,
    TauCeti.restrictedProductCongr_apply, restrictedProductMulEquiv_apply,
    restrictMulSingle_apply_apply]
  -- The algebraic equivalence uses the underlying map of the continuous dual equivalence.
  change (Filter.restrictedProductTopContinuousMulEquiv cofinite).pontryaginDual χ
    (RestrictedProduct.mulSingle (fun i ↦ (⊤ : Subgroup (G i))) i x) = χ (Pi.mulSingle i x)
  rw [ContinuousMulEquiv.pontryaginDual_apply]
  congr 1
  ext j
  simp only [Filter.restrictedProductTopContinuousMulEquiv_apply,
    RestrictedProduct.coe_mulSingle_apply]

/-- Reconstruct a character of the product by taking the finite product of the local values. -/
@[simp]
theorem _root_.RestrictedProduct.piMulEquivRestrictedProduct_symm_apply_apply
    (ψ : Πʳ i, [PontryaginDual (G i), (⊥ : Subgroup (PontryaginDual (G i)))])
    (x : ∀ i, G i) :
    piMulEquivRestrictedProduct.symm ψ x = ∏ᶠ i, ψ i (x i) := by
  simp only [piMulEquivRestrictedProduct, MulEquiv.symm_trans, MulEquiv.trans_apply]
  -- The underlying inverse of the dual equivalence is precomposition by the inverse.
  let e := (Filter.restrictedProductTopContinuousMulEquiv (G := G) cofinite).pontryaginDual
  have he : e.toMulEquiv.symm = e.symm.toMulEquiv := rfl
  rw [he]
  simp [e, ContinuousMulEquiv.pontryaginDual_symm_apply]

/-- Every continuous character of a product depends on only finitely many coordinates. -/
theorem exists_finset_forall_eq_of_pi (χ : PontryaginDual (∀ i, G i)) :
    ∃ S : Finset ι, ∀ x y : ∀ i, G i, (∀ i ∈ S, x i = y i) → χ x = χ y := by
  classical
  set ψ := piMulEquivRestrictedProduct χ with hψ
  have hf : {i | ψ i ≠ 1}.Finite :=
    mem_cofinite.mp (ψ.eventually.mono fun _ hi ↦ Subgroup.mem_bot.mp hi)
  refine ⟨hf.toFinset, fun x y hxy ↦ ?_⟩
  rw [← piMulEquivRestrictedProduct.symm_apply_apply χ,
    RestrictedProduct.piMulEquivRestrictedProduct_symm_apply_apply,
    RestrictedProduct.piMulEquivRestrictedProduct_symm_apply_apply]
  rw [← hψ]
  apply finprod_congr
  intro i
  by_cases he : ψ i = 1
  · simp [he]
  · rw [hxy i (hf.mem_toFinset.mpr he)]

/-- If all but finitely many factors are compact, product duality is an isomorphism of
topological groups. In particular, for compact factors the target is discrete. -/
noncomputable def piContinuousMulEquivRestrictedProduct
    (h : ∀ᶠ i in cofinite, CompactSpace (G i)) :
    PontryaginDual (∀ i, G i) ≃ₜ*
      (Πʳ i, [PontryaginDual (G i), (⊥ : Subgroup (PontryaginDual (G i)))]) :=
  (((Filter.restrictedProductTopContinuousMulEquiv (G := G) cofinite).pontryaginDual.trans
    (restrictedProductContinuousMulEquiv (fun _ ↦ ⊤) (fun _ ↦ isOpen_univ)
      (h.mono fun i hi ↦ by
        let := hi
        exact isCompact_univ))).trans
    (TauCeti.restrictedProductCongrContinuousMulEquiv
      (fun i ↦ (⊤ : Subgroup (G i)).pontryaginAnnihilator) (fun _ ↦ ⊥)
      (.of_forall fun _ ↦ Subgroup.pontryaginAnnihilator_top)))

/-- The topological product-duality isomorphism has the general algebraic product-dual
isomorphism as its underlying multiplicative equivalence. -/
@[simp]
theorem coe_piContinuousMulEquivRestrictedProduct (h : ∀ᶠ i in cofinite, CompactSpace (G i)) :
    (piContinuousMulEquivRestrictedProduct (G := G) h : PontryaginDual (∀ i, G i) ≃*
      (Πʳ i, [PontryaginDual (G i), (⊥ : Subgroup (PontryaginDual (G i)))])) =
        piMulEquivRestrictedProduct := by
  apply MulEquiv.ext
  intro χ
  apply RestrictedProduct.ext
  intro i
  simp [piContinuousMulEquivRestrictedProduct, piMulEquivRestrictedProduct]

/-- The topological product-duality isomorphism acts by restriction to the individual factor. -/
@[simp]
theorem piContinuousMulEquivRestrictedProduct_apply_apply [DecidableEq ι]
    (χ : PontryaginDual (∀ i, G i)) (h : ∀ᶠ i in cofinite, CompactSpace (G i))
    (i : ι) (x : G i) :
    piContinuousMulEquivRestrictedProduct h χ i x = χ (Pi.mulSingle i x) := by
  have he := DFunLike.congr_fun (coe_piContinuousMulEquivRestrictedProduct h) χ
  rw [MulEquiv.coe_toMulEquiv] at he
  rw [he, piMulEquivRestrictedProduct_apply_apply]

/-- The inverse topological product-duality isomorphism is evaluation by a finite product. -/
@[simp]
theorem _root_.RestrictedProduct.piContinuousMulEquivRestrictedProduct_symm_apply_apply
    (ψ : Πʳ i, [PontryaginDual (G i), (⊥ : Subgroup (PontryaginDual (G i)))])
    (h : ∀ᶠ i in cofinite, CompactSpace (G i)) (x : ∀ i, G i) :
    (piContinuousMulEquivRestrictedProduct h).symm ψ x = ∏ᶠ i, ψ i (x i) := by
  -- Both inverse maps use the same inverse function of the underlying multiplicative
  -- equivalence, so the algebraic coercion lemma also applies to this inverse evaluation.
  change (piContinuousMulEquivRestrictedProduct h : PontryaginDual (∀ i, G i) ≃*
    (Πʳ i, [PontryaginDual (G i), (⊥ : Subgroup (PontryaginDual (G i)))])).symm ψ x = _
  rw [coe_piContinuousMulEquivRestrictedProduct,
    RestrictedProduct.piMulEquivRestrictedProduct_symm_apply_apply]

/-- The dual of the direct sum of groups that are discrete at all but finitely many indices is
the full product of their duals, with its product topology. -/
noncomputable def restrictedProductBotContinuousMulEquivPi
    (h : ∀ᶠ i in cofinite, DiscreteTopology (G i)) :
    PontryaginDual (Πʳ i, [G i, (⊥ : Subgroup (G i))]) ≃ₜ*
      (∀ i, PontryaginDual (G i)) := by
  classical
  let B (i : ι) : Subgroup (G i) := if DiscreteTopology (G i) then ⊥ else ⊤
  have hB : ∀ᶠ i in cofinite, B i = ⊥ := h.mono fun i hi ↦ ite_eq_left hi
  have hBo (i : ι) : IsOpen (B i : Set (G i)) := by
    by_cases hi : DiscreteTopology (G i)
    · let := hi
      exact isOpen_discrete _
    · simp [B, hi]
  have hBc : ∀ᶠ i in cofinite, IsCompact (B i : Set (G i)) := hB.mono fun i hi ↦ by
    simp [hi, Subgroup.coe_bot]
  have hAnn : ∀ᶠ i in cofinite, (B i).pontryaginAnnihilator = ⊤ :=
    hB.mono fun i hi ↦ by simp [hi]
  let e := TauCeti.restrictedProductCongrContinuousMulEquiv B (fun _ ↦ ⊥) hB
  let e' := TauCeti.restrictedProductCongrContinuousMulEquiv
    (fun i ↦ (B i).pontryaginAnnihilator) (fun _ ↦ ⊤) hAnn
  exact ((e.pontryaginDual.trans (restrictedProductContinuousMulEquiv B hBo hBc)).trans e').trans
    (Filter.restrictedProductTopContinuousMulEquiv cofinite)

/-- Direct-sum duality restricts a character to each coordinate. -/
@[simp]
theorem restrictedProductBotContinuousMulEquivPi_apply_apply [DecidableEq ι]
    (χ : PontryaginDual (Πʳ i, [G i, (⊥ : Subgroup (G i))]))
    (h : ∀ᶠ i in cofinite, DiscreteTopology (G i)) (i : ι) (x : G i) :
    restrictedProductBotContinuousMulEquivPi h χ i x =
      χ (RestrictedProduct.mulSingle (fun i ↦ (⊥ : Subgroup (G i))) i x) := by
  simp only [restrictedProductBotContinuousMulEquivPi, ContinuousMulEquiv.trans_apply,
    Filter.restrictedProductTopContinuousMulEquiv_apply,
    TauCeti.restrictedProductCongrContinuousMulEquiv_apply,
    restrictedProductContinuousMulEquiv_apply, restrictMulSingle_apply_apply,
    ContinuousMulEquiv.pontryaginDual_apply]
  congr 1
  ext j
  simp only [TauCeti.restrictedProductCongrContinuousMulEquiv_apply,
    RestrictedProduct.coe_mulSingle_apply]

/-- Direct-sum duality assembles local characters by the finite product of their values. -/
@[simp]
theorem restrictedProductBotContinuousMulEquivPi_symm_apply_apply
    (h : ∀ᶠ i in cofinite, DiscreteTopology (G i))
    (ψ : ∀ i, PontryaginDual (G i)) (x : Πʳ i, [G i, (⊥ : Subgroup (G i))]) :
    (restrictedProductBotContinuousMulEquivPi h).symm ψ x = ∏ᶠ i, ψ i (x i) := by
  simp [restrictedProductBotContinuousMulEquivPi]

end PontryaginDual
