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

An ambient map restricts along increasing labels. At equivalent labels a map
nonzero on the essential simple socle is invertible when both ambient modules
are injective. For an injective ambient module, endomorphisms of a costandard
act surjectively on its essential simple socle. This action is faithful exactly when
every nonzero endomorphism of the costandard is invertible.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] {L E : I → ModuleCat.{v} R}
  {ι : ∀ j, L j ⟶ E j} {i : I}
  (h : ∀ j, ¬j ≤ i → ∀ f : E i ⟶ E j, ι i ≫ f = 0)

/-- An ambient map carries the costandard into the costandard at a higher label. -/
theorem costandardι_comp_comp_eq_zero {j k : I} (hij : i ≤ j) (hk : ¬k ≤ j)
    (g : E i ⟶ E j) (f : E j ⟶ E k) : (costandardι E i ≫ g) ≫ f = 0 := by
  rw [Category.assoc]
  exact costandardι_comp_eq_zero E i (fun hki ↦ hk (hki.trans hij)) _

/-- Any endomorphism of the simple socle extends to the ordinary costandard. -/
theorem costandardLift_simpleSocleEndHom_surjective [Simple (L i)] [Injective (E i)]
    (hi : IsEssentialMono (ι i)) :
    Function.Surjective (isEssentialMono_costandardLift i (ι i) h hi).simpleSocleEndHom := by
  apply IsEssentialMono.simpleSocleEndHom_surjective_of_extension
  intro a
  have := hi.mono
  let g := Injective.factorThru (a.asHom ≫ ι i) (ι i)
  have hg : ι i ≫ g = a.asHom ≫ ι i := Injective.comp_factorThru _ _
  refine ⟨End.of (costandardLift E i (costandardι E i ≫ g)
    (fun _ hk ↦ costandardι_comp_comp_eq_zero le_rfl hk g)), ?_⟩
  exact (cancel_mono (costandardι E i)).mp (by simp [hg])

/-- For the diagonal test, detecting endomorphisms on the socle is equivalent
to the division condition on the endomorphism ring. -/
theorem forall_eq_zero_of_costandardLift_comp_eq_zero_iff_forall_isIso
    [Simple (L i)] [Injective (E i)]
    (hi : IsEssentialMono (ι i)) :
    (∀ f : costandard E i ⟶ costandard E i, costandardLift E i (ι i) h ≫ f = 0 → f = 0) ↔
      ∀ f : costandard E i ⟶ costandard E i, f ≠ 0 → IsIso f := by
  have hu := isEssentialMono_costandardLift i (ι i) h hi
  rw [← hu.simpleSocleEndHom_injective_iff (costandardLift_simpleSocleEndHom_surjective h hi),
    injective_iff_map_eq_zero]
  constructor
  · intro ht f hf
    exact End.ext (ht f.asHom ((hu.simpleSocleEndHom_eq_zero_iff_comp_eq_zero f).mp hf))
  · intro ht f hf
    exact End.ext_iff.mp (ht (End.of f) ((hu.simpleSocleEndHom_eq_zero_iff_comp_eq_zero _).mpr hf))

section Maps

variable {j : I} [Simple (L i)] (ej : IsEssentialMono (ι j))

include ej h in
/-- A map of costandards carries the distinguished simple into the essential target subobject. -/
theorem exists_costandard_socle_map (f : costandard E i ⟶ costandard E j) :
    ∃ a : L i ⟶ L j, costandardLift E i (ι i) h ≫ f ≫ costandardι E j = a ≫ ι j := by
  let g := f ≫ costandardι E j
  exact ⟨ej.simpleSocleHom (costandardLift E i (ι i) h) g, (ej.simpleSocleHom_comp _ g).symm⟩

variable [Injective (E j)] (f : costandard E i ⟶ costandard E j)

include h ej in
/-- A map of costandards extends to an ambient map carrying the marked simple
into the marked subobject of the target. -/
theorem exists_costandard_ambient_extension :
    ∃ (a : L i ⟶ L j) (g : E i ⟶ E j),
      costandardι E i ≫ g = f ≫ costandardι E j ∧ ι i ≫ g = a ≫ ι j := by
  obtain ⟨a, ha⟩ := exists_costandard_socle_map h ej f
  let g := Injective.factorThru (f ≫ costandardι E j) (costandardι E i)
  have hg : costandardι E i ≫ g = f ≫ costandardι E j := Injective.comp_factorThru _ _
  refine ⟨a, g, hg, ?_⟩
  rw [← costandardLift_ι E i (ι i) h, Category.assoc, hg, ha]

include h ej in
/-- For a weakly lower target, a map nonzero on the simple socle is invertible. -/
theorem isIso_of_costandardLift_comp_ne_zero [Simple (L j)] [Injective (E i)]
    (ei : IsEssentialMono (ι i)) (hji : j ≤ i)
    (hf : costandardLift E i (ι i) h ≫ f ≠ 0) : IsIso f := by
  obtain ⟨a, g, hg, he⟩ := exists_costandard_ambient_extension h ej f
  have hn : a ≠ 0 := by
    rintro rfl
    apply hf
    apply Limits.zero_of_comp_mono (costandardι E j)
    rw [Category.assoc, ← hg, ← Category.assoc, costandardLift_ι, he, Limits.zero_comp]
  have := isIso_of_hom_simple hn
  have := ei.isIso_of_comp_eq ((isEssentialMono_of_isIso a).comp ej) he
  let b := costandardLift E i (costandardι E j ≫ inv g) (fun _ hk ↦
    costandardι_comp_comp_eq_zero hji hk (inv g))
  have hb : b ≫ costandardι E i = costandardι E j ≫ inv g := costandardLift_ι _ _ _ _
  refine ⟨b, (cancel_mono (costandardι E i)).mp ?_, (cancel_mono (costandardι E j)).mp ?_⟩
  · simp [hb, ← reassoc_of% hg]
  · simp [← hg, reassoc_of% hb]

end Maps

end TauCeti.StratifiedAlgebras
