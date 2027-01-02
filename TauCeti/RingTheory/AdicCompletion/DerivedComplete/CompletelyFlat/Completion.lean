/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Completion.Basic
import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.BaseChange
import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Tor
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.CompletelyFlat

/-!
# The adic completion of a completely flat module

Let `I` be a finitely generated projective ideal of a commutative ring `A` and `r ∈ A` such that
`A ⧸ I` has bounded `r`-power torsion. For an `(r, I)`-completely flat `A`-module `M`, for instance
a flat one, the derived `(r, I)`-completion of `M` is the classical completion
`AdicCompletion ((r) + I) M`, placed in degree zero. In particular this completion is again
`(r, I)`-completely flat, and `(r, I)`-completely faithfully flat if `M` is.

The derived completion `Λ M` is completely flat, hence a classically complete module `N` in degree
zero by `TauCeti.DerivedDeRham.IsCompletelyFlat.nonempty_iso_singleFunctor_homology`, and then `N`
is the classical completion by `TauCeti.exists_derivedCompletion_iso_adicCompletion_of_iso`.

## Main results

* `TauCeti.DerivedDeRham.IsCompletelyFlatModule.exists_derivedCompletion_iso_adicCompletion`: the
  derived completion is the classical completion in degree zero, compatibly with the canonical maps
  from the module.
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

/-- **The derived completion of a completely flat module is its classical completion.** Here `I` is
a finitely generated projective ideal of `A`, `r ^ k` kills the `r`-power torsion of `A ⧸ I`, and
`M` is an `(r, I)`-completely flat module. The isomorphism sends the unit of the derived completion
to the canonical map from `M` to its classical completion. -/
theorem IsCompletelyFlatModule.exists_derivedCompletion_iso_adicCompletion
    [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    (h : IsCompletelyFlatModule A (Ideal.span {r} ⊔ I) M)
    (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) (hK : (Ideal.span {r} ⊔ I).FG) :
    ∃ e : (derivedCompletion (Ideal.span {r} ⊔ I) hK).obj ((singleFunctor _ 0).obj M) ≅
        (singleFunctor _ 0).obj (.of A (AdicCompletion (Ideal.span {r} ⊔ I) M)),
      (derivedCompletionUnit (Ideal.span {r} ⊔ I) hK).app ((singleFunctor _ 0).obj M) ≫ e.hom =
        (singleFunctor _ 0).map
          (ModuleCat.ofHom (AdicCompletion.of (Ideal.span {r} ⊔ I) M)) := by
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
  exact exists_derivedCompletion_iso_adicCompletion_of_iso hK e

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
  obtain ⟨e, -⟩ := h.exists_derivedCompletion_iso_adicCompletion hk hK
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
  obtain ⟨e, -⟩ := h.isCompletelyFlatModule.exists_derivedCompletion_iso_adicCompletion hk hK
  exact (ModuleCat.isCompletelyFaithfullyFlat_single_iff _).1 <| .of_iso
    ((isCompletelyFaithfullyFlat_derivedCompletion_iff hK).2
      ((ModuleCat.isCompletelyFaithfullyFlat_single_iff M).2 h)) e

end TauCeti.DerivedDeRham
