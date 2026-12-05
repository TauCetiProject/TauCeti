/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.Localization.Isomorphism
import Mathlib.Algebra.Category.Ring.EqualizerPushout
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Principal neighbourhoods for flat ring epimorphisms

`RingHom.exists_bijective_awayMap_of_flat_epi` shows that a finitely presented flat ring
epimorphism becomes an isomorphism on a principal neighbourhood of every prime in its image.
It uses faithfully flat descent over the local ring and the finite-presentation shrinking
lemma `RingHom.exists_bijective_localizationAway_of_finitePresentation`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace RingHom

/-- A finitely presented flat ring epimorphism is an isomorphism over a principal
neighbourhood of the contraction of any prime of its target. This is the affine algebra
behind the open immersion criterion of
[Stacks, Tag 025G](https://stacks.math.columbia.edu/tag/025G). -/
theorem exists_bijective_awayMap_of_flat_epi {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) [Epi (CommRingCat.ofHom f)] (hflat : f.Flat) (hfp : f.FinitePresentation)
    (q : Ideal S) [q.IsPrime] :
    ∃ r ∉ q.comap f, Function.Bijective (Localization.awayMap f r) := by
  let p := q.comap f
  let M := p.primeCompl
  let Rₚ := Localization.AtPrime p
  let Sₚ := Localization (M.map f)
  let g : Rₚ →+* Sₚ := IsLocalization.map Sₚ f M.le_comap_map
  have hg : g.Flat := Flat.isStableUnderBaseChange.isLocalization_map M f hflat
  let h : Rₚ →+* Localization.AtPrime q := Localization.localRingHom p q f rfl
  have hh : h.FaithfullyFlat := by
    algebraize [h]
    have : Module.Flat Rₚ (Localization.AtPrime q) := hflat.localRingHom q p rfl
    have : IsLocalHom (algebraMap Rₚ (Localization.AtPrime q)) :=
      Localization.isLocalHom_localRingHom p q f rfl
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom
  let k : Sₚ →+* Localization.AtPrime q :=
    IsLocalization.map _ (RingHom.id S) (M := M.map f) (T := q.primeCompl) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := hx
      simpa only [Submonoid.mem_comap, RingHom.id_apply, Ideal.mem_primeCompl_iff, Ideal.mem_comap]
        using (Ideal.mem_primeCompl_iff (P := q.comap f)).mp hy)
  have hk : k.comp g = h := by
    apply IsLocalization.ringHom_ext M
    ext x
    simp only [RingHom.comp_apply, g, k, IsLocalization.map_eq, RingHom.id_apply]
    exact (Localization.localRingHom_to_map p q f rfl x).symm
  have hff : g.FaithfullyFlat :=
    FaithfullyFlat.of_flat_of_comap_comp_surjective (g := k) hg
      (hk.symm ▸ (FaithfullyFlat.iff_flat_and_comap_surjective.mp hh).2)
  have H := CommRingCat.isPushout_of_isLocalization f g
    (IsLocalization.map_comp M.le_comap_map) M
  have : Epi (CommRingCat.ofHom g) := H.epi_inr_of_epi
  have : IsIso (CommRingCat.ofHom g) :=
    isIso_of_regularMono_of_epi _ (CommRingCat.regularMonoOfFaithfullyFlat _ hff)
  exact f.exists_bijective_localizationAway_of_finitePresentation hfp M
    ((ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom g)).mp inferInstance)

end RingHom
