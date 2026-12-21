/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Hom

/-!
# Comparing proper and ordinary costandards

The comparison is an isomorphism precisely when every map from the ordinary
costandard to an excluded envelope that kills the marked image is zero. It suffices to
test maps to ordinary costandards within the stratum.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] {L E : I → ModuleCat.{v} R}
  {ι : ∀ j, L j ⟶ E j} {i : I}
  (h : ∀ j, ¬j ≤ i → ∀ f : E i ⟶ E j, ι i ≫ f = 0)

/-- The comparison inclusion, given that the marked submodule lies in the costandard. -/
def properCostandardToCostandard : properCostandard ι i ⟶ costandard E i :=
  costandardLift E i (properCostandardι ι i) fun j hj f ↦
    properCostandardι_comp_eq_zero ι i (fun hj' ↦ hj hj'.le) f (h j hj f)

@[reassoc (attr := simp)]
theorem properCostandardToCostandard_ι :
    properCostandardToCostandard h ≫ costandardι E i = properCostandardι ι i :=
  costandardLift_ι _ _ _ _

instance : Mono (properCostandardToCostandard h) :=
  mono_of_mono_fac (properCostandardToCostandard_ι h)

@[reassoc (attr := simp)]
theorem properCostandardSocle_toCostandard :
    properCostandardSocle ι i ≫ properCostandardToCostandard h =
      costandardLift E i (ι i) h := by
  apply (cancel_mono (costandardι E i)).mp
  simp

/-- The comparison is invertible iff the ordinary costandard already satisfies
the strict support test modulo the distinguished submodule. -/
theorem isIso_properCostandardToCostandard_iff
    (hE : ∀ j, ¬j < i → Injective (E j)) :
    IsIso (properCostandardToCostandard h) ↔
      ∀ j, ¬j < i → ∀ f : costandard E i ⟶ E j, costandardLift E i (ι i) h ≫ f = 0 → f = 0 := by
  constructor
  · intro he j hj f hf
    have := hE j hj
    apply (cancel_epi (properCostandardToCostandard h)).mp
    rw [Limits.comp_zero]
    apply properCostandard_hom_eq_zero ι i hj
    rw [← Category.assoc, properCostandardSocle_toCostandard, hf]
  · intro hu
    let g := properCostandardLiftOfComp ι i _ hu (costandardι E i) (𝟙 (L i))
      (by rw [costandardLift_ι, Category.id_comp])
    have hg : g ≫ properCostandardι ι i = costandardι E i :=
      properCostandardLiftOfComp_ι _ _ _ _ _ _ _
    refine ⟨g, (cancel_mono (properCostandardι ι i)).mp ?_,
      (cancel_mono (costandardι E i)).mp ?_⟩
    · rw [Category.assoc, hg, properCostandardToCostandard_ι, Category.id_comp]
    · rw [Category.assoc, properCostandardToCostandard_ι, hg, Category.id_comp]

/-- It suffices to test the ordinary costandards in the same stratum. -/
theorem isIso_properCostandardToCostandard_iff_forall_costandard_hom_eq_zero
    (hE : ∀ j, ¬j < i → Injective (E j)) :
    IsIso (properCostandardToCostandard h) ↔
      ∀ j, j ≤ i → i ≤ j → ∀ f : costandard E i ⟶ costandard E j,
        costandardLift E i (ι i) h ≫ f = 0 → f = 0 := by
  rw [isIso_properCostandardToCostandard_iff h hE]
  constructor
  · intro hu j _ hij f hf
    apply Limits.zero_of_comp_mono (costandardι E j)
    exact hu j (not_lt_of_ge hij) _ (by rw [← Category.assoc, hf, Limits.zero_comp])
  · intro hu j hj f hf
    have := hE j hj
    by_cases hji : j ≤ i
    · have hij := not_lt_iff_le_imp_ge.mp hj hji
      have hk (k : I) (hkj : ¬k ≤ j) (g : E j ⟶ E k) : f ≫ g = 0 :=
        have := hE k (fun hki ↦ hkj (hki.le.trans hij))
        costandard_hom_eq_zero E i k (fun hki ↦ hkj (hki.trans hij)) _
      have he := hu j hji hij (costandardLift E j f hk)
        (Limits.zero_of_comp_mono (costandardι E j) (by rw [Category.assoc, costandardLift_ι, hf]))
      rw [← costandardLift_ι E j f hk, he, Limits.zero_comp]
    · exact costandard_hom_eq_zero E i j hji f

end TauCeti.StratifiedAlgebras
