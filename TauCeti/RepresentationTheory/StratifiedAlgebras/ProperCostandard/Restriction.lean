/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Comparison
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Hom

/-!
# Restricting maps of costandards

Suppose `i ≤ j` and both marked maps factor through their respective ordinary
costandards. Every map of ordinary costandards then restricts to the proper
costandards when the marked source is simple and the target mark is an
essential embedding into an injective module. All maps between proper
costandards then arise this way. If both marks are injective envelopes of
simple modules, restriction kills precisely the nonisomorphisms, without
a length assumption.

This dualizes the descent of maps between standards to proper standards
from [Tau Ceti #62448](https://github.com/TauCetiProject/TauCeti/pull/62448).
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] {L E : I → ModuleCat.{v} R}
  {ι : ∀ j, L j ⟶ E j} {i j : I}
  (hi : ∀ k, ¬k ≤ i → ∀ f : E i ⟶ E k, ι i ≫ f = 0)
  (hj : ∀ k, ¬k ≤ j → ∀ f : E j ⟶ E k, ι j ≫ f = 0)
  [Simple (L i)] (ej : IsEssentialMono (ι j))
  (hij : i ≤ j)

variable [Injective (E j)] (f : costandard E i ⟶ costandard E j)

include ej hij in
/-- Each map restricts uniquely along the comparisons. -/
theorem existsUnique_properCostandardMap :
    ∃! g : properCostandard ι i ⟶ properCostandard ι j,
      g ≫ properCostandardToCostandard hj = properCostandardToCostandard hi ≫ f := by
  obtain ⟨_, u, hu, huι⟩ := exists_costandard_ambient_extension (u := ι i) ej f
  let b := properCostandardLift ι j (properCostandardι ι i ≫ u)
    (fun _ hk _ hv ↦ properCostandardι_comp_comp_eq_zero hij huι hk hv)
  have hb : b ≫ properCostandardToCostandard hj = properCostandardToCostandard hi ≫ f := by
    apply (cancel_mono (costandardι E j)).mp
    rw [Category.assoc, properCostandardToCostandard_ι, Category.assoc]
    rw [← hu, ← Category.assoc, properCostandardToCostandard_ι]
    exact properCostandardLift_ι _ _ _ _
  exact ⟨b, hb, fun _ he ↦ (cancel_mono _).mp (he.trans hb.symm)⟩

/-- Restriction of maps from a weakly lower label. -/
noncomputable def properCostandardMap : properCostandard ι i ⟶ properCostandard ι j :=
  (existsUnique_properCostandardMap hi hj ej hij f).choose

@[reassoc (attr := simp)]
theorem properCostandardMap_toCostandard :
    properCostandardMap hi hj ej hij f ≫ properCostandardToCostandard hj =
      properCostandardToCostandard hi ≫ f :=
  (existsUnique_properCostandardMap hi hj ej hij f).choose_spec.1

@[simp]
theorem properCostandardMap_zero :
    properCostandardMap hi hj ej hij 0 = 0 := by
  apply (cancel_mono (properCostandardToCostandard hj)).mp
  simp

@[simp]
theorem properCostandardMap_add (g : costandard E i ⟶ costandard E j) :
    properCostandardMap hi hj ej hij (f + g) =
      properCostandardMap hi hj ej hij f + properCostandardMap hi hj ej hij g := by
  apply (cancel_mono (properCostandardToCostandard hj)).mp
  simp [Preadditive.add_comp, Preadditive.comp_add]

@[simp]
theorem properCostandardMap_id [Simple (L j)] :
    properCostandardMap hj hj ej le_rfl (𝟙 _) = 𝟙 _ := by
  apply (cancel_mono (properCostandardToCostandard hj)).mp
  simp

/-- Restriction commutes with composition along increasing labels. -/
theorem properCostandardMap_comp {k : I} [Injective (E k)] [Simple (L j)]
    (hk : ∀ l, ¬l ≤ k → ∀ g : E k ⟶ E l, ι k ≫ g = 0)
    (ek : IsEssentialMono (ι k)) (hjk : j ≤ k) (g : costandard E j ⟶ costandard E k) :
    properCostandardMap hi hk ek (hij.trans hjk) (f ≫ g) =
      properCostandardMap hi hj ej hij f ≫ properCostandardMap hj hk ek hjk g := by
  apply (cancel_mono (properCostandardToCostandard hk)).mp
  simp

/-- Every map of proper costandards extends to the ordinary costandards. -/
theorem properCostandardMap_surjective :
    Function.Surjective (properCostandardMap hi hj ej hij) := by
  intro g
  let u := Injective.factorThru (g ≫ properCostandardι ι j) (properCostandardι ι i)
  have hb : properCostandardι ι i ≫ u = g ≫ properCostandardι ι j :=
    Injective.comp_factorThru _ _
  refine ⟨costandardLift E j (costandardι E i ≫ u) (fun _ hk ↦
    costandardι_comp_comp_eq_zero hij hk u), ?_⟩
  apply (cancel_mono (properCostandardToCostandard hj)).mp
  apply (cancel_mono (costandardι E j)).mp
  simp [hb]

/-- Restriction detects precisely the action on the marked source image. -/
theorem properCostandardMap_eq_zero_iff :
    properCostandardMap hi hj ej hij f = 0 ↔ costandardLift E i (ι i) hi ≫ f = 0 := by
  rw [← properCostandardSocle_comp_eq_zero_iff (not_lt_of_ge hij),
    ← Limits.comp_eq_zero_iff_of_mono (properCostandardToCostandard hj),
    Category.assoc, properCostandardMap_toCostandard, ← Category.assoc,
    properCostandardSocle_toCostandard]

/-- For labels `i ≤ j`, if both marked maps are injective envelopes of simple
modules, restriction kills exactly the nonisomorphisms. -/
theorem properCostandardMap_eq_zero_iff_not_isIso [Simple (L j)] [Injective (E i)]
    (ei : IsEssentialMono (ι i)) :
    properCostandardMap hi hj ej hij f = 0 ↔ ¬IsIso f := by
  rw [properCostandardMap_eq_zero_iff]
  constructor
  · intro hf he
    have := (isEssentialMono_costandardLift i (ι i) hi ei).mono
    exact id_ne_zero (L i) ((Limits.comp_eq_zero_iff_of_mono
      (costandardLift E i (ι i) hi ≫ f)).mp (by rwa [Category.id_comp]))
  · intro hn
    by_contra hf
    have hne : f ≠ 0 := fun h ↦ hf (by simp [h])
    exact hn (isIso_of_costandardLift_comp_ne_zero hi ej f ei
      (fun _ hk ↦ hk.trans (le_of_costandard_hom_ne_zero E hne)) hf)

end TauCeti.StratifiedAlgebras
