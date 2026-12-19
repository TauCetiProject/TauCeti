/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.CategoryTheory.Abelian.Injective.SimpleSocle
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Support

/-!
# Maps between proper costandards

Restriction to the socle is fully faithful from a lower label to a weakly higher one. To extend a
map on socles, first extend to the target envelope and then use strict support.
Only the target envelope needs to be injective.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] {L E : I → ModuleCat.{v} R}
  {ι : ∀ j, L j ⟶ E j} {i j : I}

/-- Maps into a proper costandard are detected on the source socle if the target
label is not strictly lower. -/
theorem properCostandardSocle_comp_eq_zero_iff [Injective (E j)] (hj : ¬j < i)
    (f : properCostandard ι i ⟶ properCostandard ι j) :
    properCostandardSocle ι i ≫ f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply Limits.zero_of_comp_mono (properCostandardι ι j)
    exact properCostandard_hom_eq_zero ι i hj _ (by rw [← Category.assoc, h, Limits.zero_comp])
  · rintro rfl
    exact Limits.comp_zero

/-- An endomorphism or, more generally, a map to a label above the source
extends any prescribed map between the distinguished submodules. -/
theorem exists_properCostandard_hom (hij : i ≤ j) [Mono (ι i)]
    [Injective (E j)] (a : L i ⟶ L j) :
    ∃ f : properCostandard ι i ⟶ properCostandard ι j,
      properCostandardSocle ι i ≫ f = a ≫ properCostandardSocle ι j := by
  let g := Injective.factorThru (a ≫ ι j) (ι i)
  have hg : ι i ≫ g = a ≫ ι j := Injective.comp_factorThru _ _
  have h (k : I) (hk : ¬k < j) (f : E j ⟶ E k) (hf : ι j ≫ f = 0) :
      (properCostandardι ι i ≫ g) ≫ f = 0 := by
    rw [Category.assoc]
    apply properCostandardι_comp_eq_zero ι i (fun h ↦ hk (lt_of_lt_of_le h hij))
    rw [← Category.assoc, hg, Category.assoc, hf, Limits.comp_zero]
  refine ⟨properCostandardLift ι j _ h, ?_⟩
  apply (cancel_mono (properCostandardι ι j)).mp
  simp only [Category.assoc, properCostandardLift_ι, properCostandardSocle_ι_assoc,
    properCostandardSocle_ι, hg]

/-- Restrict a morphism to the socles. This gives an additive equivalence
on Hom groups when the target label lies weakly above the source. -/
noncomputable def properCostandardHomEquiv [Simple (L i)] [Simple (L j)]
    [Mono (ι i)] (hj : IsInjectiveEnvelope (ι j).hom)
    (hij : i ≤ j) :
    (properCostandard ι i ⟶ properCostandard ι j) ≃+ (L i ⟶ L j) := by
  have := hj.injective_obj
  have hu := isEssentialMono_properCostandardSocle ι j hj.isEssentialMono
  have := hu.mono
  let r : (properCostandard ι i ⟶ properCostandard ι j) →+ (L i ⟶ L j) :=
    { toFun f := Abelian.monoLift _ _ (hu.comp_cokernel_π_eq_zero_of_simple
        (properCostandardSocle ι i ≫ f))
      map_zero' := (cancel_mono (properCostandardSocle ι j)).mp (by simp)
      map_add' f g := (cancel_mono (properCostandardSocle ι j)).mp
        (by simp [Preadditive.comp_add, Preadditive.add_comp]) }
  have hr (f) : r f ≫ properCostandardSocle ι j = properCostandardSocle ι i ≫ f :=
    Abelian.monoLift_comp _ _ _
  refine AddEquiv.ofBijective r ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro f hf
    apply (properCostandardSocle_comp_eq_zero_iff (not_lt_of_ge hij) f).mp
    rw [← hr, hf, Limits.zero_comp]
  · intro a
    obtain ⟨f, hf⟩ := exists_properCostandard_hom (ι := ι) hij a
    exact ⟨f, (cancel_mono (properCostandardSocle ι j)).mp ((hr f).trans hf)⟩

@[reassoc (attr := simp)]
theorem properCostandardHomEquiv_comp [Simple (L i)] [Simple (L j)]
    [Mono (ι i)] (hj : IsInjectiveEnvelope (ι j).hom)
    (hij : i ≤ j) (f : properCostandard ι i ⟶ properCostandard ι j) :
    properCostandardHomEquiv hj hij f ≫ properCostandardSocle ι j =
      properCostandardSocle ι i ≫ f := by
  have := (isEssentialMono_properCostandardSocle ι j hj.isEssentialMono).mono
  exact Abelian.monoLift_comp _ _ _

/-- Restriction to the socle identifies the two endomorphism rings. -/
noncomputable def properCostandardSocleEndEquiv [Simple (L i)]
    (hi : IsInjectiveEnvelope (ι i).hom) :
    End (properCostandard ι i) ≃+* End (L i) := by
  have := hi.injective_obj
  have hu := isEssentialMono_properCostandardSocle ι i hi.isEssentialMono
  refine RingEquiv.ofBijective hu.simpleSocleEndHom ⟨?_,
    hu.simpleSocleEndHom_surjective_of_extension fun a ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro f hf
    exact End.ext ((properCostandardSocle_comp_eq_zero_iff (lt_irrefl i) f.asHom).mp
      ((hu.simpleSocleEndHom_eq_zero_iff_comp_eq_zero f).mp hf))
  · have := hi.isEssentialMono.mono
    obtain ⟨f, hf⟩ := exists_properCostandard_hom (ι := ι) le_rfl a.asHom
    exact ⟨End.of f, hf⟩

@[reassoc (attr := simp)]
theorem properCostandardSocleEndEquiv_comp [Simple (L i)] (hi : IsInjectiveEnvelope (ι i).hom)
    (f : End (properCostandard ι i)) :
    (properCostandardSocleEndEquiv hi f).asHom ≫ properCostandardSocle ι i =
      properCostandardSocle ι i ≫ f.asHom :=
  (isEssentialMono_properCostandardSocle ι i hi.isEssentialMono).simpleSocleEndHom_comp f

end TauCeti.StratifiedAlgebras
