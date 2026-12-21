/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.CategoryTheory.Abelian.Injective.SimpleSocle
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Envelope
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Maps between costandards

An ambient map restricts along increasing labels. Suppose both ambient modules
have essential simple socles and the source ambient module is injective.
For a weakly lower target, a map nonzero on the source socle is then invertible.
For an injective ambient module, endomorphisms of a costandard
act surjectively on its essential simple socle. This action is faithful exactly when
every nonzero endomorphism of the costandard is invertible.

This dualizes the simple-head action on endomorphisms of standards
from [Tau Ceti #62448](https://github.com/TauCetiProject/TauCeti/pull/62448).
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {E : I → ModuleCat.{v} R} {i j : I}
  {S T : ModuleCat.{v} R} {u : S ⟶ E i} {v : T ⟶ E j}

/-- An ambient map carries the costandard into the costandard at a higher label. -/
theorem costandardι_comp_comp_eq_zero [Preorder I] {k : I} (hij : i ≤ j) (hk : ¬k ≤ j)
    (g : E i ⟶ E j) (f : E j ⟶ E k) : (costandardι E i ≫ g) ≫ f = 0 := by
  rw [Category.assoc]
  exact costandardι_comp_eq_zero E i (fun hki ↦ hk (hki.trans hij)) _

section

variable [LE I] (h : ∀ j, ¬j ≤ i → ∀ f : E i ⟶ E j, u ≫ f = 0)

/-- Any endomorphism of the simple socle extends to the ordinary costandard. -/
theorem costandardLift_simpleSocleEndHom_surjective [Simple S] [Injective (E i)]
    (hi : IsEssentialMono u) :
    Function.Surjective (isEssentialMono_costandardLift i u h hi).simpleSocleEndHom := by
  apply IsEssentialMono.simpleSocleEndHom_surjective_of_extension
  intro a
  have := hi.mono
  let g := Injective.factorThru (a.asHom ≫ u) u
  have hg : u ≫ g = a.asHom ≫ u := Injective.comp_factorThru _ _
  refine ⟨End.of (costandardLift E i (costandardι E i ≫ g)
    (fun _ hk f ↦ by rw [Category.assoc]; exact costandardι_comp_eq_zero E i hk (g ≫ f))), ?_⟩
  exact (cancel_mono (costandardι E i)).mp (by simp [hg])

/-- For the diagonal test, detecting endomorphisms on the socle is equivalent
to the division condition on the endomorphism ring. -/
theorem forall_eq_zero_of_costandardLift_comp_eq_zero_iff_forall_isIso_of_ne_zero
    [Simple S] [Injective (E i)]
    (hi : IsEssentialMono u) :
    (∀ f : costandard E i ⟶ costandard E i, costandardLift E i u h ≫ f = 0 → f = 0) ↔
      ∀ f : costandard E i ⟶ costandard E i, f ≠ 0 → IsIso f := by
  have hu := isEssentialMono_costandardLift i u h hi
  rw [← hu.simpleSocleEndHom_injective_iff (costandardLift_simpleSocleEndHom_surjective h hi),
    injective_iff_map_eq_zero]
  constructor
  · intro ht f hf
    exact End.ext (ht f.asHom ((hu.simpleSocleEndHom_eq_zero_iff_comp_eq_zero f).mp hf))
  · intro ht f hf
    exact End.ext_iff.mp (ht (End.of f) ((hu.simpleSocleEndHom_eq_zero_iff_comp_eq_zero _).mpr hf))

variable [Simple S] (ej : IsEssentialMono v)

include ej h in
/-- A map of costandards carries the distinguished simple into the essential target subobject. -/
theorem exists_costandard_socle_map (f : costandard E i ⟶ costandard E j) :
    ∃ a : S ⟶ T, costandardLift E i u h ≫ f ≫ costandardι E j = a ≫ v := by
  let g := f ≫ costandardι E j
  exact ⟨ej.simpleSocleHom (costandardLift E i u h) g, (ej.simpleSocleHom_comp _ g).symm⟩

variable [Injective (E j)] (f : costandard E i ⟶ costandard E j)

include ej in
/-- A map of costandards extends to an ambient map whose composite with any map
from a simple object factors through the essential target subobject. -/
theorem exists_costandard_ambient_extension :
    ∃ (a : S ⟶ T) (g : E i ⟶ E j),
      costandardι E i ≫ g = f ≫ costandardι E j ∧ u ≫ g = a ≫ v := by
  let g := Injective.factorThru (f ≫ costandardι E j) (costandardι E i)
  have hg : costandardι E i ≫ g = f ≫ costandardι E j := Injective.comp_factorThru _ _
  exact ⟨ej.simpleSocleHom u g, g, hg, (ej.simpleSocleHom_comp u g).symm⟩

end

/-- When both ambient modules have essential simple socles and the target label
is weakly lower, a map nonzero on the source socle is invertible.
Only the source ambient module must be injective. -/
theorem isIso_of_costandardLift_comp_ne_zero [Preorder I] [Simple S] [Simple T]
    [Injective (E i)] (h : ∀ k, ¬k ≤ i → ∀ f : E i ⟶ E k, u ≫ f = 0)
    (ej : IsEssentialMono v) (f : costandard E i ⟶ costandard E j)
    (ei : IsEssentialMono u) (hji : j ≤ i)
    (hf : costandardLift E i u h ≫ f ≠ 0) : IsIso f := by
  have := (isEssentialMono_costandardLift i u h ei).mono_of_mono_comp f
    (mono_of_ne_zero_from_simple hf)
  have hn : f ≫ costandardι E j ≠ 0 := by
    intro hz
    exact hf (by rw [(Limits.comp_eq_zero_iff_of_mono _).mp hz, Limits.comp_zero])
  obtain ⟨p, hp, ep⟩ := ej.exists_comp_eq_of_mono (f ≫ costandardι E j) hn
  let g := Injective.factorThru (costandardι E i) (f ≫ costandardι E j)
  have hg : (f ≫ costandardι E j) ≫ g = costandardι E i := Injective.comp_factorThru _ _
  have : Mono g := ej.mono_of_mono_comp g (by
    rw [← hp, Category.assoc, hg]
    have := ep.mono
    infer_instance)
  let b := costandardLift E i (costandardι E j ≫ g) (fun _ hk ↦
    costandardι_comp_comp_eq_zero hji hk g)
  have hb : b ≫ costandardι E i = costandardι E j ≫ g := costandardLift_ι _ _ _ _
  refine ⟨b, (cancel_mono (costandardι E i)).mp ?_, (cancel_mono (costandardι E j ≫ g)).mp ?_⟩
  · rw [Category.assoc, hb, ← Category.assoc, hg, Category.id_comp]
  · rw [Category.assoc, ← Category.assoc f, hg, hb, Category.id_comp]

end TauCeti.StratifiedAlgebras
