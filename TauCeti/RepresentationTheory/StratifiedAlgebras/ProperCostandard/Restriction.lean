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

For labels in one stratum every map of costandards restricts to the proper
costandards. All maps between proper costandards arise this way. The kernel
consists precisely of the nonisomorphisms, without a length assumption.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] {L E : I → ModuleCat.{v} R}
  {ι : ∀ j, L j ⟶ E j} {i j : I}
  (hi : ∀ k, ¬k ≤ i → ∀ f : E i ⟶ E k, ι i ≫ f = 0)
  (hj : ∀ k, ¬k ≤ j → ∀ f : E j ⟶ E k, ι j ≫ f = 0)
  [Simple (L i)] [Simple (L j)] (ej : IsEssentialMono (ι j))
  (hij : i ≤ j)

variable [Injective (E j)] (f : costandard E i ⟶ costandard E j)

include ej hij in
/-- Each map restricts uniquely along the comparisons. -/
theorem existsUnique_properCostandardMap :
    ∃! g : properCostandard ι i ⟶ properCostandard ι j,
      g ≫ properCostandardToCostandard hj = properCostandardToCostandard hi ≫ f := by
  obtain ⟨a, ha⟩ := exists_costandard_socle_map hi ej f
  let g := properCostandardToCostandard hi ≫ f ≫ costandardι E j
  have hg : properCostandardSocle ι i ≫ g = a ≫ ι j := by
    rw [← ha, ← properCostandardSocle_toCostandard hi, Category.assoc]
  let u := Injective.factorThru (f ≫ costandardι E j) (costandardι E i)
  have hu : costandardι E i ≫ u = f ≫ costandardι E j := Injective.comp_factorThru _ _
  have he : properCostandardι ι i ≫ u = g := by
    rw [← properCostandardToCostandard_ι hi, Category.assoc, hu]
  have ht (k : I) (hk : ¬k < j) (v : E j ⟶ E k) (hv : ι j ≫ v = 0) : g ≫ v = 0 := by
    rw [← he, Category.assoc]
    apply properCostandardι_comp_eq_zero ι i (fun h ↦ hk (lt_of_lt_of_le h hij))
    rw [← properCostandardSocle_ι ι i, Category.assoc, ← Category.assoc (properCostandardι ι i),
      he, ← Category.assoc, hg,
      Category.assoc, hv, Limits.comp_zero]
  let b := properCostandardLift ι j g ht
  have hb : b ≫ properCostandardToCostandard hj = properCostandardToCostandard hi ≫ f := by
    apply (cancel_mono (costandardι E j)).mp
    rw [Category.assoc, properCostandardToCostandard_ι, Category.assoc]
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
theorem properCostandardMap_id :
    properCostandardMap hj hj ej le_rfl (𝟙 _) = 𝟙 _ := by
  apply (cancel_mono (properCostandardToCostandard hj)).mp
  simp

/-- Restriction commutes with composition along increasing labels. -/
theorem properCostandardMap_comp {k : I} [Injective (E k)] [Simple (L k)]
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
  rw [properCostandardMap_toCostandard, Category.assoc, costandardLift_ι,
    properCostandardToCostandard_ι_assoc, hb,
    Category.assoc, properCostandardToCostandard_ι]

/-- Restriction detects precisely the action on the marked source image. -/
theorem properCostandardMap_eq_zero_iff :
    properCostandardMap hi hj ej hij f = 0 ↔ costandardLift E i (ι i) hi ≫ f = 0 := by
  rw [← properCostandardSocle_comp_eq_zero_iff (not_lt_of_ge hij),
    ← Limits.comp_eq_zero_iff_of_mono (properCostandardToCostandard hj),
    Category.assoc, properCostandardMap_toCostandard, ← Category.assoc,
    properCostandardSocle_toCostandard]

/-- In a single stratum restriction kills exactly the nonisomorphisms. -/
theorem properCostandardMap_eq_zero_iff_not_isIso [Injective (E i)]
    (ei : IsEssentialMono (ι i)) (hji : j ≤ i) :
    properCostandardMap hi hj ej hij f = 0 ↔ ¬IsIso f := by
  rw [properCostandardMap_eq_zero_iff]
  constructor
  · intro hf he
    have := (isEssentialMono_costandardLift i (ι i) hi ei).mono
    exact id_ne_zero (L i) ((Limits.comp_eq_zero_iff_of_mono
      (costandardLift E i (ι i) hi ≫ f)).mp (by rwa [Category.id_comp]))
  · exact fun hn ↦ by_contra fun hf ↦ hn (isIso_of_costandardLift_comp_ne_zero hi ej f ei hji hf)

end TauCeti.StratifiedAlgebras
