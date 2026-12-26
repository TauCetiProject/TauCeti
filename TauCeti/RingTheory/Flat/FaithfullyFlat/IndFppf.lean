/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.FinitePresentation
public import TauCeti.RingTheory.Syntomic.IndSyntomic
import Mathlib.Algebra.MvPolynomial.Supported
import TauCeti.RingTheory.Flat.AlgHomFactorization
import TauCeti.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Ind-fppf algebras

An algebra `S` over a commutative ring `R` is *ind-fppf* if every `R`-algebra map from a finitely
presented `R`-algebra to `S` factors through a faithfully flat finitely presented `R`-algebra.
Such an `S` is faithfully flat over `R`, and by Stacks Lemma 10.127.4 the condition says that `S`
is a filtered colimit of faithfully flat finitely presented `R`-algebras. Česnavičius–Scholze
sharpen André's flatness lemma by producing ind-syntomic, rather than merely faithfully flat,
covers; a faithfully flat ind-syntomic algebra is ind-fppf.

The class is strictly larger than that of faithfully flat finitely presented algebras: the
polynomial algebra `R[Xᵢ : i ∈ σ]` is ind-fppf for every `σ`, while it is not finitely presented
for infinite `σ` and nonzero `R`. It is strictly smaller than that of faithfully flat algebras:
for a noetherian local `ℚ`-algebra with a nonreduced formal fibre, the completion map is faithfully
flat but not ind-fppf (an example recorded in Česnavičius–Scholze, footnote 12).

## Main definitions and results

* `TauCeti.Algebra.IsIndFppf R S`: `S` is an ind-fppf `R`-algebra.
* `TauCeti.Algebra.IsIndFppf.faithfullyFlat`: an ind-fppf algebra is faithfully flat.
* `TauCeti.Algebra.IsIndFppf.of_faithfullyFlat_of_finitePresentation`: a faithfully flat finitely
  presented algebra is ind-fppf.
* `TauCeti.Algebra.IsIndFppf.iff_faithfullyFlat_and_exists_flat_factorization`: `S` is ind-fppf
  if and only if it is faithfully flat and every map from a finitely presented algebra to `S`
  factors through a flat finitely presented algebra.
* `TauCeti.Algebra.IsIndFppf.of_isIndSyntomic`: a faithfully flat ind-syntomic algebra is ind-fppf.
* `TauCeti.Algebra.IsIndFppf.of_isColimit`: a small filtered colimit of ind-fppf algebras, in
  particular of faithfully flat finitely presented algebras, is ind-fppf.
* `TauCeti.Algebra.IsIndFppf.of_isColimit_of_faithfullyFlat`: a faithfully flat small filtered
  colimit of flat finitely presented algebras is ind-fppf.
* `TauCeti.Algebra.IsIndFppf.mvPolynomial`: polynomial algebras in any set of variables are
  ind-fppf.

## Implementation notes

The definition is the factorization form, which needs no colimit diagram; the base ring, the
algebra and the test algebras all live in one universe `u`, as for
`TauCeti.Algebra.IsIndSyntomic`. The factorization criterion is often stated together with
faithful flatness of `S`; that is a consequence of the factorizations
(`Module.FaithfullyFlat.of_forall_exists_algHom_factorization`), so it is not part of the
definition.

## References

* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, §2.3.3 and footnotes 12 and 13
* [Stacks Project, Lemma 10.127.4](https://stacks.math.columbia.edu/tag/07C3)
-/

public section

universe u

open CategoryTheory Limits

namespace TauCeti.Algebra

/-- An `R`-algebra `S` is *ind-fppf* if every `R`-algebra map from a finitely presented
`R`-algebra to `S` factors through a faithfully flat finitely presented `R`-algebra
(Česnavičius–Scholze §2.3.3; equivalently, by Stacks Lemma 10.127.4, `S` is a filtered colimit
of faithfully flat finitely presented `R`-algebras). Such an algebra is faithfully flat
(`TauCeti.Algebra.IsIndFppf.faithfullyFlat`). -/
class IsIndFppf (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] : Prop where
  /-- Every map from a finitely presented algebra factors through a faithfully flat finitely
  presented algebra. -/
  exists_factorization (B : Type u) [CommRing B] [Algebra R B]
    [_root_.Algebra.FinitePresentation R B] (f : B →ₐ[R] S) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T), Module.FaithfullyFlat R T ∧
      _root_.Algebra.FinitePresentation R T ∧ ∃ (g : B →ₐ[R] T) (h : T →ₐ[R] S), h.comp g = f

namespace IsIndFppf

variable {R S S' : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S']

/-- An ind-fppf algebra is faithfully flat. -/
instance faithfullyFlat [IsIndFppf R S] : Module.FaithfullyFlat R S :=
  .of_forall_exists_algHom_factorization fun B _ _ _ f ↦ by
    obtain ⟨T, _, _, _, -, hf⟩ := exists_factorization B f
    exact ⟨T, inferInstance, inferInstance, inferInstance, hf⟩

/-- A faithfully flat finitely presented algebra is ind-fppf. -/
instance of_faithfullyFlat_of_finitePresentation [Module.FaithfullyFlat R S]
    [_root_.Algebra.FinitePresentation R S] : IsIndFppf R S :=
  ⟨fun _ _ _ _ f ↦ ⟨S, inferInstance, inferInstance, ‹_›, ‹_›, f, AlgHom.id R S, rfl⟩⟩

/-- Being ind-fppf is invariant under isomorphism of algebras. -/
theorem of_algEquiv [IsIndFppf R S] (e : S ≃ₐ[R] S') : IsIndFppf R S' := by
  refine ⟨fun B _ _ _ f ↦ ?_⟩
  obtain ⟨T, _, _, hT, hTfp, g, h, hgh⟩ :=
    exists_factorization (S := S) B ((e.symm : S' →ₐ[R] S).comp f)
  refine ⟨T, inferInstance, inferInstance, hT, hTfp, g, (e : S →ₐ[R] S').comp h, ?_⟩
  rw [AlgHom.comp_assoc, hgh, ← AlgHom.comp_assoc]
  ext
  simp

/-- An `R`-algebra is ind-fppf if and only if it is faithfully flat and every `R`-algebra map to it
from a finitely presented `R`-algebra factors through a flat finitely presented `R`-algebra: the
flat algebra in such a factorization is faithfully flat, as it maps to a faithfully flat one. -/
theorem iff_faithfullyFlat_and_exists_flat_factorization :
    IsIndFppf R S ↔ Module.FaithfullyFlat R S ∧
      ∀ (B : Type u) [CommRing B] [Algebra R B] [_root_.Algebra.FinitePresentation R B]
        (f : B →ₐ[R] S), ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T), Module.Flat R T ∧
          _root_.Algebra.FinitePresentation R T ∧
            ∃ (g : B →ₐ[R] T) (h : T →ₐ[R] S), h.comp g = f := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun B _ _ _ f ↦ ?_⟩, fun ⟨_, H⟩ ↦ ⟨fun B _ _ _ f ↦ ?_⟩⟩
  · obtain ⟨T, _, _, _, hTfp, hf⟩ := exists_factorization B f
    exact ⟨T, inferInstance, inferInstance, inferInstance, hTfp, hf⟩
  · obtain ⟨T, _, _, _, hTfp, g, h, hgh⟩ := H B f
    exact ⟨T, inferInstance, inferInstance, .of_algHom h, hTfp, g, h, hgh⟩

/-- A faithfully flat ind-syntomic algebra is ind-fppf (Česnavičius–Scholze §2.3.3). -/
instance of_isIndSyntomic [IsIndSyntomic R S] [Module.FaithfullyFlat R S] : IsIndFppf R S := by
  refine iff_faithfullyFlat_and_exists_flat_factorization.mpr ⟨inferInstance, fun B _ _ _ f ↦ ?_⟩
  obtain ⟨T, _, _, _, hf⟩ := IsIndSyntomic.exists_factorization B f
  exact ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, hf⟩

section Colimit

variable {J : Type u} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommAlgCat.{u} R}
  {c : Cocone D}

/-- The colimit of a small filtered diagram of ind-fppf `R`-algebras is ind-fppf. In particular a
small filtered colimit of faithfully flat finitely presented `R`-algebras is ind-fppf. -/
theorem of_isColimit (hc : IsColimit c) [∀ j, IsIndFppf R (D.obj j)] : IsIndFppf R c.pt := by
  refine ⟨fun B _ _ _ f ↦ ?_⟩
  -- `f` factors through a stage, as `B` is a finitely presentable object of `CommAlgCat R`.
  obtain ⟨j, g, hg⟩ :=
    IsFinitelyPresentable.exists_hom_of_isColimit hc (X := CommAlgCat.of R B) (CommAlgCat.ofHom f)
  obtain ⟨T, _, _, hT, hTfp, g', h, hgh⟩ := exists_factorization B g.hom
  refine ⟨T, inferInstance, inferInstance, hT, hTfp, g', (c.ι.app j).hom.comp h, ?_⟩
  rw [AlgHom.comp_assoc, hgh]
  exact congrArg CommAlgCat.Hom.hom hg

/-- A faithfully flat `R`-algebra that is the colimit of a small filtered diagram of flat finitely
presented `R`-algebras is ind-fppf. -/
theorem of_isColimit_of_faithfullyFlat (hc : IsColimit c) [∀ j, Module.Flat R (D.obj j)]
    [∀ j, _root_.Algebra.FinitePresentation R (D.obj j)] [Module.FaithfullyFlat R c.pt] :
    IsIndFppf R c.pt := by
  refine iff_faithfullyFlat_and_exists_flat_factorization.mpr ⟨inferInstance, fun B _ _ _ f ↦ ?_⟩
  obtain ⟨j, g, hg⟩ :=
    IsFinitelyPresentable.exists_hom_of_isColimit hc (X := CommAlgCat.of R B) (CommAlgCat.ofHom f)
  exact ⟨D.obj j, inferInstance, inferInstance, inferInstance, inferInstance, g.hom, _,
    congrArg CommAlgCat.Hom.hom hg⟩

end Colimit

/-- The polynomial algebra over `R` in any set of variables is ind-fppf: a map from a finitely
presented algebra involves only finitely many variables, so it factors through the faithfully flat
finitely presented polynomial algebra in those. -/
instance mvPolynomial (σ : Type u) : IsIndFppf R (MvPolynomial σ R) := by
  classical
  refine ⟨fun B _ _ _ f ↦ ?_⟩
  -- The images of finitely many generators of `B` involve only the variables in `s`.
  obtain ⟨t, ht⟩ := (_root_.Algebra.FiniteType.out : (⊤ : Subalgebra R B).FG)
  let s : Set σ := ↑(t.biUnion fun b ↦ (f b).vars)
  have hf : ∀ b, f b ∈ MvPolynomial.supported R s := by
    have hrange : f.range ≤ MvPolynomial.supported R s := by
      rw [← Algebra.map_top, ← ht, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨b, hb, rfl⟩
      rw [SetLike.mem_coe, MvPolynomial.mem_supported]
      exact Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem (fun b ↦ (f b).vars) hb)
    exact fun b ↦ hrange (f.mem_range_self b)
  -- So `f` factors through the polynomial algebra in the variables `s`.
  let e := MvPolynomial.supportedEquivMvPolynomial (R := R) s
  have : Module.FaithfullyFlat R (MvPolynomial s R) := by
    cases subsingleton_or_nontrivial R
    · exact ⟨fun m hm ↦ (hm.ne_top (Subsingleton.elim _ _)).elim⟩
    · infer_instance
  refine ⟨MvPolynomial s R, inferInstance, inferInstance, inferInstance, inferInstance,
    (e : MvPolynomial.supported R s →ₐ[R] MvPolynomial s R).comp (f.codRestrict _ hf),
    (MvPolynomial.supported R s).val.comp (e.symm : MvPolynomial s R →ₐ[R] _), ?_⟩
  ext b
  simp

end IsIndFppf

end TauCeti.Algebra
