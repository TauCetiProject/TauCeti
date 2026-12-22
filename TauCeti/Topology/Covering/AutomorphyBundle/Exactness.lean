/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Covering.AutomorphyBundle
import Mathlib.Algebra.Exact.Basic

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
  let z := Function.surjInv hp.surjective (p y)
  let g := hp.deckChange z y (p y)
  have ha := (hp.automorphyHomEquiv J hJ K hK a).property.2 g z
  have hb := (hp.automorphyHomEquiv K hK L hL b).property.2 g z
  dsimp only [g, z] at ha hb
  rw [hp.deckChange_surjInv_left_smul_surjInv y, hp.automorphyHomEquiv_apply_fiberMap] at ha hb
  refine (LinearMap.exact_iff.mp (Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := (ContinuousLinearEquiv.unitsEquiv 𝕜 _ (J g z)).toLinearEquiv)
    (e₂ := (ContinuousLinearEquiv.unitsEquiv 𝕜 _ (K g z)).toLinearEquiv)
    (e₃ := (ContinuousLinearEquiv.unitsEquiv 𝕜 _ (L g z)).toLinearEquiv)
    ?_ ?_ (LinearMap.exact_iff.mpr (h (p y)).symm))).symm
  · exact congrArg ContinuousLinearMap.toLinearMap ha
  · exact congrArg ContinuousLinearMap.toLinearMap hb

end Exactness

end IsQuotientCoveringMap
