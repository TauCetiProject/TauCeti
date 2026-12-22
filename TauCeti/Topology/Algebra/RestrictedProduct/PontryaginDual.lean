/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.RestrictedProduct.CharacterFactorization
public import TauCeti.Topology.Algebra.RestrictedProduct.Box
import TauCeti.Topology.Algebra.RestrictedProduct.ContinuousRng
import TauCeti.Topology.Circle.Arc

/-!
# Duality of restricted products

Let `G i` be topological groups with subgroups `B i`, compact for all but finitely many `i`.
Restriction of characters to the factors is a topological isomorphism
`PontryaginDual.restrictedProductContinuousMulEquiv` from the Pontryagin dual of
`Πʳ i, [G i, B i]` onto `Πʳ i, [PontryaginDual (G i), (B i).pontryaginAnnihilator]`, where the
dual carries the compact-open topology and the target the restricted-product topology. The
underlying group isomorphism is `PontryaginDual.restrictedProductMulEquiv`.

## Main results

* `PontryaginDual.continuous_restrictedProductMulEquiv`: restriction to the factors is
  continuous when cofinitely many `B i` are compact; openness of the `B i` is not needed.
* `PontryaginDual.continuous_restrictedProductMulEquiv_symm`: the inverse, assembling local
  characters by a finite product, is always continuous.
* `PontryaginDual.restrictedProductContinuousMulEquiv`: the resulting isomorphism of topological
  groups.

## Implementation notes

No local compactness, commutativity or Hausdorff assumption is made on the factors. Forward
continuity uses that, for a set `T` of indices on which `B i` is compact, the characters trivial
on `B i` for every `i ∈ T` are those mapping the compact box `∏_(i∈T) B i × ∏_(i∉T) {1}` into the
half circle `Circle.centeredArc (π / 2)`, which contains no nontrivial subgroup. Convergence in
the restricted product is then coordinatewise. For the inverse, a compact subset of the
restricted product has all coordinates in every open superset of `B i` outside a finite
set `S`. Thus characters trivial on `B i` also vanish on those coordinates, and the
compact-open neighbourhoods are controlled factor by factor.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, thesis (1950), §3.2.
-/

public section

open Filter Set Topology
open scoped RestrictedProduct

namespace PontryaginDual

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  (B : ∀ i, Subgroup (G i))

/-- For any set `T` of indices, the characters of the restricted product whose restriction to
`G i` is trivial on `B i` for every `i ∈ T` are exactly those mapping the box
`∏_(i∈T) B i × ∏_(i∉T) {1}` into the half circle. -/
private theorem setOf_forall_restrictMulSingle_mem_eq_setOf_mapsTo (T : Set ι)
    [DecidablePred (· ∈ T)] :
    {χ : PontryaginDual (Πʳ i, [G i, B i]) |
        ∀ i ∈ T, restrictMulSingle B i χ ∈ (B i).pontryaginAnnihilator} =
      {χ : PontryaginDual (Πʳ i, [G i, B i]) |
        MapsTo χ (RestrictedProduct.box fun i ↦ if i ∈ T then (B i : Set (G i)) else {1})
          (Circle.centeredArc (Real.pi / 2))} := by
  classical
  ext χ
  simp only [mem_ofPred_eq]
  refine ⟨fun h x hx ↦ ?_, fun h i hi ↦ ?_⟩
  · -- Every local factor of `χ x` is trivial.
    rw [← (restrictedProductMulEquiv B).symm_apply_apply χ,
      restrictedProductMulEquiv_symm_apply_apply,
      finprod_eq_one_of_forall_eq_one fun i ↦ ?_]
    · exact Circle.one_mem_centeredArc (by positivity)
    have hxi := RestrictedProduct.mem_box.mp hx i
    rw [restrictedProductMulEquiv_apply]
    by_cases hi : i ∈ T
    · rw [ite_eq_left hi] at hxi
      exact Subgroup.mem_pontryaginAnnihilator.mp (h i hi) _ hxi
    · rw [ite_eq_right hi, mem_singleton_iff] at hxi
      rw [hxi, _root_.map_one]
  · -- `χ` maps `B i`, placed in the `i`-th factor, into the box and hence the half circle.
    rw [← SetLike.mem_coe, Subgroup.coe_pontryaginAnnihilator_eq_setOf_mapsTo]
    refine fun b hb ↦ ?_
    rw [restrictMulSingle_apply_apply]
    refine h (RestrictedProduct.mem_box.mpr fun j ↦ ?_)
    rcases eq_or_ne j i with rfl | hj
    · simpa [ite_eq_left hi] using hb
    · split_ifs <;> simp [RestrictedProduct.mulSingle_eq_of_ne _ _ hj]

/-- For a set `T` of indices on which every `B i` is compact, the characters of the restricted
product whose restriction to `G i` is trivial on `B i` for every `i ∈ T` form an open set. -/
private theorem isOpen_setOf_forall_restrictMulSingle_mem {T : Set ι}
    (hT : ∀ i ∈ T, IsCompact (B i : Set (G i))) :
    IsOpen {χ : PontryaginDual (Πʳ i, [G i, B i]) |
      ∀ i ∈ T, restrictMulSingle B i χ ∈ (B i).pontryaginAnnihilator} := by
  classical
  rw [setOf_forall_restrictMulSingle_mem_eq_setOf_mapsTo]
  refine isOpen_setOfPred_mapsTo (RestrictedProduct.isCompact_box (fun i ↦ ?_)
    (.of_forall fun i ↦ ?_)) (Circle.isOpen_centeredArc _)
  · split_ifs with hi
    exacts [hT i hi, isCompact_singleton]
  · split_ifs
    · exact subset_rfl
    · exact singleton_subset_iff.mpr (B i).one_mem

/-- Restriction of characters to the factors is continuous from the Pontryagin dual of a
restricted product to the restricted product of the duals, as soon as cofinitely many reference
subgroups are compact. No openness of the reference subgroups is needed. -/
theorem continuous_restrictedProductMulEquiv
    (hBc : ∀ᶠ i in cofinite, IsCompact (B i : Set (G i))) :
    Continuous (restrictedProductMulEquiv B) := by
  refine continuous_iff_continuousAt.mpr fun χ ↦ ?_
  -- Near `χ`, every character is trivial on `B i` wherever `χ` is and `B i` is compact.
  let T : Set ι := {i | IsCompact (B i : Set (G i)) ∧
    restrictMulSingle B i χ ∈ (B i).pontryaginAnnihilator}
  have hT : cofinite ≤ 𝓟 T :=
    le_principal_iff.mpr (hBc.and (eventually_restrictMulSingle_mem_pontryaginAnnihilator B χ))
  have hnhds := (isOpen_setOf_forall_restrictMulSingle_mem B (T := T) fun _ hi ↦ hi.1).mem_nhds
    fun _ hi ↦ hi.2
  refine (TauCeti.tendsto_restrictedProduct_iff_of_eventually_mem (l := 𝓝 χ)
    (f := restrictedProductMulEquiv B) hT (mem_of_superset hnhds fun φ hφ i hi ↦ by
      simpa only [restrictedProductMulEquiv_apply, SetLike.mem_coe] using hφ i hi)).mpr fun i ↦ ?_
  simp only [restrictedProductMulEquiv_apply]
  exact (map_continuous (restrictMulSingle B i)).tendsto χ

/-- Uniformly on a compact set `K`, the quotient of a local character `φ i` by `ψ i`, evaluated
at the `i`-th coordinate, tends to `1` as `φ` tends to `ψ` in the restricted product. -/
private theorem tendsto_restrictedProduct_div_apply_nhds_one {𝓕 : Filter ι}
    (ψ : Πʳ i, [PontryaginDual (G i), (B i).pontryaginAnnihilator]_[𝓕]) {K : Set (Πʳ i, [G i, B i])}
    (hK : IsCompact K) (i : ι) :
    Tendsto (fun p : (Πʳ i, [PontryaginDual (G i), (B i).pontryaginAnnihilator]_[𝓕]) ×
        (Πʳ i, [G i, B i]) ↦ (p.1 i / ψ i) (p.2 i)) (𝓝 ψ ×ˢ 𝓟 K) (𝓝 1) := by
  intro V hV
  have hcont : Continuous fun φ : Πʳ i, [PontryaginDual (G i), (B i).pontryaginAnnihilator]_[𝓕] ↦
      φ i / ψ i :=
    (RestrictedProduct.continuous_eval i).div_const _
  have hlim : Tendsto (fun φ : Πʳ i, [PontryaginDual (G i), (B i).pontryaginAnnihilator]_[𝓕] ↦
      φ i / ψ i) (𝓝 ψ) (𝓝 1) := by
    simpa using hcont.tendsto ψ
  have hev := hlim.eventually
    (eventually_mapsTo_of_mem_nhds_one (hK.image (RestrictedProduct.continuous_eval i)) hV)
  exact eventually_prod_principal_iff.mpr (hev.mono fun φ hφ x hx ↦ hφ (mem_image_of_mem _ hx))

/-- Assembling local characters by a finite product is continuous from the restricted product of
the duals to the Pontryagin dual of a restricted product. -/
theorem continuous_restrictedProductMulEquiv_symm :
    Continuous (restrictedProductMulEquiv B).symm := by
  classical
  refine RestrictedProduct.continuous_dom.mpr fun T hT ↦ ?_
  let inc := RestrictedProduct.inclusion (fun i ↦ PontryaginDual (G i))
    (fun i ↦ (B i).pontryaginAnnihilator) hT
  refine continuous_iff_continuousAt.mpr fun ψ ↦ ?_
  refine (ContinuousMonoidHom.isInducing_toContinuousMap _ Circle).tendsto_nhds_iff.mpr
    (ContinuousMap.tendsto_nhds_compactOpen.mpr fun K hK U hU hKU ↦ ?_)
  -- Outside a finite set, coordinates of points of K belong to every open superset
  -- of the reference subgroup, which makes all its annihilating characters trivial there.
  have hgood := (RestrictedProduct.eventually_forall_mem_open_of_isCompact hK).and
    (le_principal_iff.mp hT)
  set S := (mem_cofinite.mp hgood).toFinset
  have hS (i : ι) (hi : i ∉ S) :
      (∀ x ∈ K, ∀ V : Set (G i), IsOpen V → (B i : Set (G i)) ⊆ V → x i ∈ V) ∧
        i ∈ T := by
    simpa [S] using hi
  -- Separate the compact image of `K` from the complement of `U`.
  obtain ⟨V, hV, hVU⟩ := compact_open_separated_mul_right
    (hK.image (map_continuous ((restrictedProductMulEquiv B).symm (inc ψ)))) hU hKU.image_subset
  have hprod := tendsto_finsetProd S fun i _ ↦ tendsto_restrictedProduct_div_apply_nhds_one B ψ hK i
  rw [Finset.prod_const_one] at hprod
  have hsmall := eventually_prod_principal_iff.mp (hprod hV)
  filter_upwards [hsmall] with φ hφV x hx
  have heval (θ : Πʳ i, [PontryaginDual (G i), (B i).pontryaginAnnihilator]_[𝓟 T]) :
      (restrictedProductMulEquiv B).symm (inc θ) x = ∏ i ∈ S, θ i (x i) := by
    simp only [restrictedProductMulEquiv_symm_apply_apply, inc, RestrictedProduct.inclusion_apply]
    refine finprod_eq_prod_of_mulSupport_subset _ fun i hi ↦ ?_
    by_contra hn
    have hne : θ i (x i) ≠ 1 := hi
    let V : Set (G i) := θ i ⁻¹' {θ i (x i)}ᶜ
    have hVo : IsOpen V := isClosed_singleton.isOpen_compl.preimage (map_continuous (θ i))
    have hBV : (B i : Set (G i)) ⊆ V := fun y hy ↦ by
      simpa [V, Subgroup.mem_pontryaginAnnihilator.mp
        (eventually_principal.mp θ.eventually i (hS i hn).2) y hy] using hne.symm
    have hxV := (hS i hn).1 x hx V hVo hBV
    simp [V] at hxV
  have heq : (restrictedProductMulEquiv B).symm (inc φ) x =
      (restrictedProductMulEquiv B).symm (inc ψ) x * ∏ i ∈ S, (φ i / ψ i) (x i) := by
    simp only [heval φ, heval ψ, div_eq_mul_inv, mul_apply,
      inv_apply, Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_inv_cancel_comm_assoc]
  -- `PontryaginDual _` is a non-reducible `def` for `_ →ₜ* Circle`, so rewriting through
  -- `ContinuousMonoidHom.toContinuousMap` produces an ill-typed motive; restate the
  -- compact-open goal as plain evaluation of the character instead.
  change (restrictedProductMulEquiv B).symm (inc φ) x ∈ U
  rw [heq]
  exact hVU (mul_mem_mul (mem_image_of_mem _ hx) (hφV x hx))

/-- **Duality of restricted products.** For topological groups `G i` with subgroups `B i`,
compact for all but finitely many `i`, restriction to the factors is an isomorphism of
topological groups from the Pontryagin dual of `Πʳ i, [G i, B i]` onto the restricted product of
the duals `PontryaginDual (G i)` with respect to the annihilators of the `B i`. -/
noncomputable def restrictedProductContinuousMulEquiv
    (hBc : ∀ᶠ i in cofinite, IsCompact (B i : Set (G i))) :
    PontryaginDual (Πʳ i, [G i, B i]) ≃ₜ*
      (Πʳ i, [PontryaginDual (G i), (B i).pontryaginAnnihilator]) where
  toMulEquiv := restrictedProductMulEquiv B
  continuous_toFun := continuous_restrictedProductMulEquiv B hBc
  continuous_invFun := continuous_restrictedProductMulEquiv_symm B

/-- The underlying group isomorphism is `PontryaginDual.restrictedProductMulEquiv`. -/
@[simp]
theorem coe_restrictedProductContinuousMulEquiv
    (hBc : ∀ᶠ i in cofinite, IsCompact (B i : Set (G i))) :
    (restrictedProductContinuousMulEquiv B hBc :
        PontryaginDual (Πʳ i, [G i, B i]) ≃*
          (Πʳ i, [PontryaginDual (G i), (B i).pontryaginAnnihilator])) =
      restrictedProductMulEquiv B :=
  (rfl)

/-- Each coordinate of the image of a character is its restriction to the corresponding factor. -/
@[simp]
theorem restrictedProductContinuousMulEquiv_apply
    (hBc : ∀ᶠ i in cofinite, IsCompact (B i : Set (G i)))
    (χ : PontryaginDual (Πʳ i, [G i, B i])) (i : ι) :
    restrictedProductContinuousMulEquiv B hBc χ i = restrictMulSingle B i χ :=
  restrictedProductMulEquiv_apply B χ i

/-- The inverse isomorphism evaluates a family of local characters by the finite product of the
local values. -/
@[simp]
theorem restrictedProductContinuousMulEquiv_symm_apply_apply
    (hBc : ∀ᶠ i in cofinite, IsCompact (B i : Set (G i)))
    (ψ : Πʳ i, [PontryaginDual (G i), (B i).pontryaginAnnihilator]) (x : Πʳ i, [G i, B i]) :
    (restrictedProductContinuousMulEquiv B hBc).symm ψ x = ∏ᶠ i, ψ i (x i) :=
  restrictedProductMulEquiv_symm_apply_apply B ψ x

end PontryaginDual
