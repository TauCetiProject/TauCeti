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

An ambient map restricts along increasing labels. For a weakly lower target, a map
nonzero on the essential simple socle is invertible when the source ambient module
is injective. For an injective ambient module, endomorphisms of a costandard
act surjectively on its essential simple socle. This action is faithful exactly when
every nonzero endomorphism of the costandard is invertible.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {L E : I → ModuleCat.{v} R}
  {ι : ∀ j, L j ⟶ E j} {i j : I}

/-- An ambient map carries the costandard into the costandard at a higher label. -/
theorem costandardι_comp_comp_eq_zero [Preorder I] {k : I} (hij : i ≤ j) (hk : ¬k ≤ j)
    (g : E i ⟶ E j) (f : E j ⟶ E k) : (costandardι E i ≫ g) ≫ f = 0 := by
  rw [Category.assoc]
  exact costandardι_comp_eq_zero E i (fun hki ↦ hk (hki.trans hij)) _

section

variable [LE I] (h : ∀ j, ¬j ≤ i → ∀ f : E i ⟶ E j, ι i ≫ f = 0)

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
    (fun _ hk f ↦ by rw [Category.assoc]; exact costandardι_comp_eq_zero E i hk (g ≫ f))), ?_⟩
  exact (cancel_mono (costandardι E i)).mp (by simp [hg])

/-- For the diagonal test, detecting endomorphisms on the socle is equivalent
to the division condition on the endomorphism ring. -/
theorem forall_eq_zero_of_costandardLift_comp_eq_zero_iff_forall_isIso_of_ne_zero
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

variable [Simple (L i)] (ej : IsEssentialMono (ι j))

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

end

/-- For a weakly lower target, a map nonzero on the simple socle is invertible.
Only the source ambient module must be injective. -/
theorem isIso_of_costandardLift_comp_ne_zero [Preorder I] [Simple (L i)] [Simple (L j)]
    [Injective (E i)] (h : ∀ k, ¬k ≤ i → ∀ f : E i ⟶ E k, ι i ≫ f = 0)
    (ej : IsEssentialMono (ι j)) (f : costandard E i ⟶ costandard E j)
    (ei : IsEssentialMono (ι i)) (hji : j ≤ i)
    (hf : costandardLift E i (ι i) h ≫ f ≠ 0) : IsIso f := by
  have := (isEssentialMono_costandardLift i (ι i) h ei).mono_of_mono_comp f
    (mono_of_ne_zero_from_simple hf)
  obtain ⟨a, ha⟩ := exists_costandard_socle_map h ej f
  have hn : a ≠ 0 := by
    rintro rfl
    apply hf
    apply Limits.zero_of_comp_mono (costandardι E j)
    rw [Category.assoc, ha, Limits.zero_comp]
  have := isIso_of_hom_simple hn
  let g := Injective.factorThru (costandardι E i) (f ≫ costandardι E j)
  have hg : (f ≫ costandardι E j) ≫ g = costandardι E i := Injective.comp_factorThru _ _
  have : Mono g := ((isEssentialMono_of_isIso a).comp ej).mono_of_mono_comp g (by
    rw [← ha, Category.assoc, hg, costandardLift_ι]
    exact ei.mono)
  let b := costandardLift E i (costandardι E j ≫ g) (fun _ hk ↦
    costandardι_comp_comp_eq_zero hji hk g)
  have hb : b ≫ costandardι E i = costandardι E j ≫ g := costandardLift_ι _ _ _ _
  refine ⟨b, (cancel_mono (costandardι E i)).mp ?_, (cancel_mono (costandardι E j ≫ g)).mp ?_⟩
  · rw [Category.assoc, hb, ← Category.assoc, hg, Category.id_comp]
  · rw [Category.assoc, ← Category.assoc f, hg, hb, Category.id_comp]

end TauCeti.StratifiedAlgebras
