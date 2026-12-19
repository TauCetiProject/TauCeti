/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Covering.AutomorphyBundle

/-!
# Fibrewise exactness of automorphy bundles

Injectivity, surjectivity and exactness of bundle morphisms can be checked on the equivariant
operator families upstairs.
-/

public section

open CategoryTheory
open TauCeti.AutomorphicBundles (AutomorphyFactor)

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G) {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section Exactness

variable {r s t : ℕ}
  (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
  (hJ : ∀ g, Continuous fun y ↦ (J g y).val)
  (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
  (hK : ∀ g, Continuous fun y ↦ (K g y).val)
  (L : AutomorphyFactor G E ((Fin t → 𝕜) →L[𝕜] Fin t → 𝕜)ˣ)
  (hL : ∀ g, Continuous fun y ↦ (L g y).val)

private theorem deckChange_unit_inv (y : E) :
    K (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y =
      (K (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
        (Function.surjInv hp.surjective (p y)))⁻¹ := by
  have h := K.map_inv_smul (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y
  rw [hp.deckChange_surjInv_right_smul_self y, ← hp.deckChange_symm] at h
  rw [h, inv_inv]

/-- A morphism of automorphy bundles is fibrewise injective iff its equivariant operator family is
pointwise injective. -/
theorem injective_fiberMap_iff_automorphyHomEquiv
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) :
    (∀ x, Function.Injective (a.fiberMap x)) ↔
      ∀ y, Function.Injective ((hp.automorphyHomEquiv J hJ K hK a).val y) :=
  ⟨fun h y ↦ by
      rw [hp.automorphyHomEquiv_apply]
      exact (ContinuousLinearEquiv.unitsEquiv 𝕜 _ (K _ _)).bijective.1.comp
        ((h (p y)).comp (ContinuousLinearEquiv.unitsEquiv 𝕜 _ (J _ _)).bijective.1),
   fun h x ↦ hp.automorphyHomEquiv_apply_fiberMap J hJ K hK a x ▸ h _⟩

/-- A morphism of automorphy bundles is fibrewise surjective iff its equivariant operator family is
pointwise surjective. -/
theorem surjective_fiberMap_iff_automorphyHomEquiv
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) :
    (∀ x, Function.Surjective (a.fiberMap x)) ↔
      ∀ y, Function.Surjective ((hp.automorphyHomEquiv J hJ K hK a).val y) :=
  ⟨fun h y ↦ by
      rw [hp.automorphyHomEquiv_apply]
      exact (ContinuousLinearEquiv.unitsEquiv 𝕜 _ (K _ _)).bijective.2.comp
        ((h (p y)).comp (ContinuousLinearEquiv.unitsEquiv 𝕜 _ (J _ _)).bijective.2),
   fun h x ↦ hp.automorphyHomEquiv_apply_fiberMap J hJ K hK a x ▸ h _⟩

/-- Exactness `range = ker` of a composable pair of automorphy bundle morphisms is equivalent to
pointwise exactness of their equivariant operator families. -/
theorem range_fiberMap_eq_ker_iff_automorphyHomEquiv
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK)
    (b : hp.automorphyFiniteRankCore K hK ⟶ hp.automorphyFiniteRankCore L hL) :
    (∀ x, LinearMap.range (a.fiberMap x).toLinearMap =
        LinearMap.ker (b.fiberMap x).toLinearMap) ↔
      ∀ y, LinearMap.range ((hp.automorphyHomEquiv J hJ K hK a).val y).toLinearMap =
        LinearMap.ker ((hp.automorphyHomEquiv K hK L hL b).val y).toLinearMap := by
  refine ⟨fun h y ↦ ?_, fun h x ↦ by
    rw [← hp.automorphyHomEquiv_apply_fiberMap J hJ K hK a x,
      ← hp.automorphyHomEquiv_apply_fiberMap K hK L hL b x]
    exact h _⟩
  let uJ := J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y
  let uK := K (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
    (Function.surjInv hp.surjective (p y))
  let uL := L (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
    (Function.surjInv hp.surjective (p y))
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    hp.automorphyHomEquiv_apply, ContinuousLinearMap.comp_apply, hp.deckChange_unit_inv K y]
  constructor
  · rintro ⟨w, hw⟩
    have hm : b.fiberMap (p y) (a.fiberMap (p y) (uJ.val w)) = 0 := by
      have hmem : a.fiberMap (p y) (uJ.val w) ∈ LinearMap.range (a.fiberMap (p y)).toLinearMap :=
        ⟨uJ.val w, rfl⟩
      rw [h (p y)] at hmem; exact hmem
    have hK1 : uK⁻¹.val (uK.val (a.fiberMap (p y) (uJ.val w))) = a.fiberMap (p y) (uJ.val w) :=
      DFunLike.congr_fun (Units.inv_mul uK) (a.fiberMap (p y) (uJ.val w))
    rw [← hw, hK1, hm, map_zero]
  · intro hv
    obtain ⟨w, hw⟩ : uK⁻¹.val v ∈ LinearMap.range (a.fiberMap (p y)).toLinearMap :=
      (h (p y)).symm ▸ (ContinuousLinearEquiv.unitsEquiv 𝕜 _ uL).bijective.1 (by simpa using hv)
    refine ⟨uJ⁻¹.val w, ?_⟩
    have hJ1 : uJ.val (uJ⁻¹.val w) = w := DFunLike.congr_fun (Units.mul_inv uJ) w
    have hK1 : uK.val (uK⁻¹.val v) = v := DFunLike.congr_fun (Units.mul_inv uK) v
    simp only [ContinuousLinearMap.coe_coe] at hw
    rw [hJ1, hw, hK1]

end Exactness

end IsQuotientCoveringMap
