/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Support
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Support
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Comparing proper and ordinary costandards

The strict support of the quotient by the marked image gives weak lower support
for the proper costandard. The comparison is an isomorphism precisely when every map from the
ordinary costandard to an excluded envelope that kills the marked image is zero. It suffices to
test maps to ordinary costandards within the stratum.

This dualizes the comparison of ordinary and proper standards
from [Tau Ceti #62448](https://github.com/TauCetiProject/TauCeti/pull/62448).
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

section Comparison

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

end Comparison

section

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i}

/-- The weak support bound only needs injectives containing the labelled simples at
excluded labels. The marked image at `j` is supported at `j`, and its cokernel has strict
lower support when tested at each excluded label. -/
theorem supportedOn_properCostandard_of_mono [Preorder I] (j : I)
    (hu : ∀ i, ¬ i ≤ j → ∃ u : D.L i ⟶ E i, Mono u)
    (hE : ∀ i, ¬ i ≤ j → Injective (E i)) :
    D.supportedOn {i | i ≤ j} (properCostandard ι j) := by
  refine (D.supportedOn _).prop_X₂_of_exact (ShortComplex.exact_cokernel
    (properCostandardSocle ι j)) ((D.supportedOn_simple_iff _ j).mpr le_rfl) ?_
  refine (D.supportedOn_iff _ _).mpr fun i hi ↦ ?_
  obtain ⟨u, hmono⟩ := hu i hi
  have := hE i hi
  exact hom_cokernel_properCostandardSocle_eq_zero_of_mono u (fun h ↦ hi h.le)

/-- A proper costandard is supported on the weak lower set of its label. -/
theorem supportedOn_properCostandard [Preorder I] [∀ k, Injective (E k)]
    (hι : ∀ k, IsEssentialMono (ι k)) (j : I) :
    D.supportedOn {k | k ≤ j} (properCostandard ι j) :=
  supportedOn_properCostandard_of_mono j (fun i _ ↦ ⟨ι i, (hι i).mono⟩)
    (fun _ _ ↦ inferInstance)

end

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] {L E : I → ModuleCat.{v} R}
  {ι : ∀ j, L j ⟶ E j} {i : I}
  (h : ∀ j, ¬j ≤ i → ∀ f : E i ⟶ E j, ι i ≫ f = 0)

/-- The comparison is invertible if every ambient test for the proper costandard
vanishes on the ordinary costandard. This direction needs no injectivity. -/
theorem isIso_properCostandardToCostandard_of_forall_costandardι_comp_eq_zero
    (hu : ∀ j, ¬j < i → ∀ f : E i ⟶ E j, ι i ≫ f = 0 → costandardι E i ≫ f = 0) :
    IsIso (properCostandardToCostandard h) := by
  let g := properCostandardLift ι i (costandardι E i) hu
  have hg : g ≫ properCostandardι ι i = costandardι E i := properCostandardLift_ι _ _ _ _
  refine ⟨g, (cancel_mono (properCostandardι ι i)).mp ?_,
    (cancel_mono (costandardι E i)).mp ?_⟩
  · rw [Category.assoc, hg, properCostandardToCostandard_ι, Category.id_comp]
  · rw [Category.assoc, properCostandardToCostandard_ι, hg, Category.id_comp]

/-- At each excluded injective, an invertible comparison gives detection on the
marked image. -/
theorem costandard_hom_eq_zero_of_isIso_properCostandardToCostandard
    [IsIso (properCostandardToCostandard h)] {j : I} (hj : ¬j < i) [Injective (E j)]
    (f : costandard E i ⟶ E j) (hf : costandardLift E i (ι i) h ≫ f = 0) : f = 0 := by
  apply (cancel_epi (properCostandardToCostandard h)).mp
  rw [Limits.comp_zero]
  apply properCostandard_hom_eq_zero ι i hj
  rw [← Category.assoc, properCostandardSocle_toCostandard, hf]

/-- The comparison is invertible iff the ordinary costandard already satisfies
the strict support test modulo the distinguished submodule. -/
theorem isIso_properCostandardToCostandard_iff
    (hE : ∀ j, ¬j < i → Injective (E j)) :
    IsIso (properCostandardToCostandard h) ↔
      ∀ j, ¬j < i → ∀ f : costandard E i ⟶ E j, costandardLift E i (ι i) h ≫ f = 0 → f = 0 := by
  constructor
  · intro he j hj f hf
    have := hE j hj
    exact costandard_hom_eq_zero_of_isIso_properCostandardToCostandard h hj f hf
  · intro hu
    apply isIso_properCostandardToCostandard_of_forall_costandardι_comp_eq_zero h
    intro j hj f hf
    exact hu j hj _ (by rw [← Category.assoc, costandardLift_ι, hf])

/-- It suffices to test the ordinary costandards in the same stratum.
Only the ambient modules in that stratum must be injective. -/
theorem isIso_properCostandardToCostandard_iff_forall_eq_zero_of_costandardLift_comp_eq_zero
    (hE : ∀ j, j ≤ i → i ≤ j → Injective (E j)) :
    IsIso (properCostandardToCostandard h) ↔
      ∀ j, j ≤ i → i ≤ j → ∀ f : costandard E i ⟶ costandard E j,
        costandardLift E i (ι i) h ≫ f = 0 → f = 0 := by
  constructor
  · intro he j hji hij f hf
    have := hE j hji hij
    apply Limits.zero_of_comp_mono (costandardι E j)
    exact costandard_hom_eq_zero_of_isIso_properCostandardToCostandard h (not_lt_of_ge hij) _
      (by rw [← Category.assoc, hf, Limits.zero_comp])
  · intro hu
    apply isIso_properCostandardToCostandard_of_forall_costandardι_comp_eq_zero h
    intro j hj f hf
    by_cases hji : j ≤ i
    · have hij := not_lt_iff_le_imp_ge.mp hj hji
      have hk : ∀ k, ¬k ≤ j → ∀ g : E j ⟶ E k, (costandardι E i ≫ f) ≫ g = 0 :=
        fun _ hkj ↦ costandardι_comp_comp_eq_zero hij hkj f
      have he := hu j hji hij (costandardLift E j (costandardι E i ≫ f) hk)
        (Limits.zero_of_comp_mono (costandardι E j) (by
          rw [Category.assoc, costandardLift_ι, ← Category.assoc, costandardLift_ι, hf]))
      rw [← costandardLift_ι E j (costandardι E i ≫ f) hk, he, Limits.zero_comp]
    · exact costandardι_comp_eq_zero E i hji f

end TauCeti.StratifiedAlgebras
