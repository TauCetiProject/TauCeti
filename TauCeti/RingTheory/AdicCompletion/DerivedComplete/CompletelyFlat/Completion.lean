/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Completion
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.BaseChange
import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Tor
import TauCeti.RingTheory.AdicCompletion.Bijective
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.CompletelyFlat

/-!
# The adic completion of a completely flat module

Let `I` be a finitely generated projective ideal of a commutative ring `A` and `r ∈ A` such that
`A ⧸ I` has bounded `r`-power torsion. For an `(r, I)`-completely flat `A`-module `M`, for instance
a flat one, the derived `(r, I)`-completion of `M` is the classical completion
`AdicCompletion ((r) + I) M`, placed in degree zero. In particular this completion is again
`(r, I)`-completely flat, and `(r, I)`-completely faithfully flat if `M` is.

The derived completion `Λ M` is completely flat, hence a classically complete module `N` in degree
zero by `TauCeti.DerivedDeRham.IsCompletelyFlat.nonempty_iso_singleFunctor_homology`. Both
`M → N` and `M → AdicCompletion ((r) + I) M` are universal among maps from `M` to classically
complete modules, so `N` is the classical completion.

## Main results

* `TauCeti.DerivedDeRham.IsCompletelyFlatModule.nonempty_derivedCompletion_iso_adicCompletion`: the
  derived completion is the classical completion in degree zero.
* `TauCeti.DerivedDeRham.IsCompletelyFlatModule.adicCompletion`,
  `TauCeti.DerivedDeRham.IsCompletelyFaithfullyFlatModule.adicCompletion`: the classical completion
  is completely (faithfully) flat.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 3.7.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory

universe w u

namespace TauCeti.DerivedDeRham

variable {A : Type u} [CommRing A] {I : Ideal A} {r : A} {k : ℕ}
  [Module.Finite A I] [Module.Projective A I] {M : ModuleCat.{u} A}

/-- If the derived `K`-completion of a module `M` is a classically `K`-complete module `N` in degree
zero, then it is the classical completion of `M` in degree zero: `M → N` and
`M → AdicCompletion K M` are both universal among maps from `M` to classically complete modules. -/
private theorem nonempty_derivedCompletion_iso_adicCompletion_of_iso
    [HasDerivedCategory.{w} (ModuleCat.{u} A)] {K : Ideal A} (hK : K.FG) {N : ModuleCat.{u} A}
    [IsAdicComplete K N]
    (e : (derivedCompletion K hK).obj ((singleFunctor _ 0).obj M) ≅ (singleFunctor _ 0).obj N) :
    Nonempty ((derivedCompletion K hK).obj ((singleFunctor _ 0).obj M) ≅
      (singleFunctor _ 0).obj (.of A (AdicCompletion K M))) := by
  let F := singleFunctor (ModuleCat.{u} A) 0
  let u : M ⟶ N := F.preimage ((derivedCompletionUnit K hK).app (F.obj M) ≫ e.hom)
  have hu : F.map u = (derivedCompletionUnit K hK).app (F.obj M) ≫ e.hom := F.map_preimage _
  -- `u` is universal among maps from `M` to classically complete modules
  have huniv (X : ModuleCat.{u} A) [IsAdicComplete K X] :
      Function.Bijective fun g : N ⟶ X ↦ u ≫ g := by
    have hX := derivedComplete.bijective_derivedCompletionUnit_app_comp hK (F.obj M)
      (derivedComplete_singleFunctor_of_isAdicComplete (I := K) (N := X) (m := 0))
    refine ⟨fun g g' hg ↦ F.map_injective ((cancel_epi e.hom).1 (hX.1 ?_)), fun g ↦ ?_⟩
    · simpa only [← Category.assoc, ← hu, ← F.map_comp] using congrArg F.map hg
    · obtain ⟨f, hf⟩ := hX.2 (F.map g)
      refine ⟨F.preimage (e.inv ≫ f), F.map_injective ?_⟩
      simpa [hu] using hf
  -- and so is the canonical map to the classical completion
  let C : ModuleCat.{u} A := .of A (AdicCompletion K M)
  have : IsAdicComplete K C := AdicCompletion.isAdicComplete hK
  obtain ⟨v, hv⟩ := (AdicCompletion.bijective_comp_of_map_bijective (P := N)
    (AdicCompletion.bijective_map_of (M := M) hK)).2 u.hom
  obtain ⟨w, hw⟩ := (huniv C).2 (ModuleCat.ofHom (AdicCompletion.of K M))
  have hw' : w.hom ∘ₗ u.hom = AdicCompletion.of K M := congrArg ModuleCat.Hom.hom hw
  -- the two composites are identities by uniqueness; each `change` unfolds composition in
  -- `ModuleCat` to composition of linear maps
  have hvw : w ≫ ModuleCat.ofHom v = 𝟙 N := (huniv N).1 <| ModuleCat.hom_ext <| by
    change v ∘ₗ w.hom ∘ₗ u.hom = LinearMap.id ∘ₗ u.hom
    rw [hw']
    exact hv
  have hwv : ModuleCat.ofHom v ≫ w = 𝟙 C := ModuleCat.hom_ext <|
    (AdicCompletion.bijective_comp_of_map_bijective (P := C)
      (AdicCompletion.bijective_map_of (M := M) hK)).1 <| by
    change w.hom ∘ₗ v ∘ₗ AdicCompletion.of K M = LinearMap.id ∘ₗ AdicCompletion.of K M
    exact (congrArg (w.hom ∘ₗ ·) hv).trans hw'
  exact ⟨e ≪≫ F.mapIso ⟨w, ModuleCat.ofHom v, hvw, hwv⟩⟩

/-- **The derived completion of a completely flat module is its classical completion.** Here `I` is
a finitely generated projective ideal of `A`, `r ^ k` kills the `r`-power torsion of `A ⧸ I`, and
`M` is an `(r, I)`-completely flat module. -/
theorem IsCompletelyFlatModule.nonempty_derivedCompletion_iso_adicCompletion
    [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    (h : IsCompletelyFlatModule A (Ideal.span {r} ⊔ I) M)
    (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) (hK : (Ideal.span {r} ⊔ I).FG) :
    Nonempty ((derivedCompletion (Ideal.span {r} ⊔ I) hK).obj ((singleFunctor _ 0).obj M) ≅
      (singleFunctor _ 0).obj (.of A (AdicCompletion (Ideal.span {r} ⊔ I) M))) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} (A ⧸ (Ideal.span {r} ⊔ I)))
  set K := Ideal.span {r} ⊔ I
  let L := (derivedCompletion K hK).obj ((singleFunctor _ 0).obj M)
  have hL : IsCompletelyFlat K L :=
    (isCompletelyFlat_derivedCompletion_iff hK).2 ((ModuleCat.isCompletelyFlat_single_iff M).2 h)
  have hLc : derivedComplete K L := derivedComplete_derivedCompletion_obj K hK _
  let N : ModuleCat.{u} A := (homologyFunctor (ModuleCat.{u} A) 0).obj L
  have hN : IsAdicComplete K N := (hL.isCompletelyFlatModule_homology hLc hk).isAdicComplete
    (derivedComplete_iff_isDerivedComplete_homology.1 hLc 0) hk
  have ⟨e⟩ : Nonempty (L ≅ (singleFunctor _ 0).obj N) :=
    hL.nonempty_iso_singleFunctor_homology hLc hk
  exact nonempty_derivedCompletion_iso_adicCompletion_of_iso hK e

/-- The classical `(r, I)`-adic completion of an `(r, I)`-completely flat module is
`(r, I)`-completely flat. Here `I` is finitely generated projective and `r ^ k` kills the `r`-power
torsion of `A ⧸ I`. -/
theorem IsCompletelyFlatModule.adicCompletion (h : IsCompletelyFlatModule A (Ideal.span {r} ⊔ I) M)
    (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) :
    IsCompletelyFlatModule A (Ideal.span {r} ⊔ I)
      (.of A (AdicCompletion (Ideal.span {r} ⊔ I) M)) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  let := HasDerivedCategory.standard (ModuleCat.{u} (A ⧸ (Ideal.span {r} ⊔ I)))
  have hK : (Ideal.span {r} ⊔ I).FG :=
    (Submodule.fg_span_singleton r).sup (Module.Finite.iff_fg.1 inferInstance)
  obtain ⟨e⟩ := h.nonempty_derivedCompletion_iso_adicCompletion hk hK
  exact (ModuleCat.isCompletelyFlat_single_iff _).1 <| .of_iso
    ((isCompletelyFlat_derivedCompletion_iff hK).2
      ((ModuleCat.isCompletelyFlat_single_iff M).2 h)) e

/-- The classical `(r, I)`-adic completion of an `(r, I)`-completely faithfully flat module is
`(r, I)`-completely faithfully flat. Here `I` is finitely generated projective and `r ^ k` kills
the `r`-power torsion of `A ⧸ I`. -/
theorem IsCompletelyFaithfullyFlatModule.adicCompletion
    (h : IsCompletelyFaithfullyFlatModule A (Ideal.span {r} ⊔ I) M)
    (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) :
    IsCompletelyFaithfullyFlatModule A (Ideal.span {r} ⊔ I)
      (.of A (AdicCompletion (Ideal.span {r} ⊔ I) M)) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  let := HasDerivedCategory.standard (ModuleCat.{u} (A ⧸ (Ideal.span {r} ⊔ I)))
  have hK : (Ideal.span {r} ⊔ I).FG :=
    (Submodule.fg_span_singleton r).sup (Module.Finite.iff_fg.1 inferInstance)
  obtain ⟨e⟩ := h.isCompletelyFlatModule.nonempty_derivedCompletion_iso_adicCompletion hk hK
  exact (ModuleCat.isCompletelyFaithfullyFlat_single_iff _).1 <| .of_iso
    ((isCompletelyFaithfullyFlat_derivedCompletion_iff hK).2
      ((ModuleCat.isCompletelyFaithfullyFlat_single_iff M).2 h)) e

end TauCeti.DerivedDeRham
