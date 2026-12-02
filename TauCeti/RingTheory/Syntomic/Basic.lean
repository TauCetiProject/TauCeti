/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RingHom.StandardSyntomic
import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Syntomic algebras

An algebra `S` over a commutative ring `R` is *syntomic* if `S` is covered by finitely many
principal open subsets `D(g)` of `Spec S` on each of which `S[1/g]` is a standard syntomic
`R`-algebra (`TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension`), of a relative dimension that
may depend on `g`. By Stacks Lemmas 10.136.4 and 10.136.15 this is the usual notion of a syntomic
ring map: flat, of finite presentation, with fibres that are local complete intersections.

Syntomic algebras are the stages of ind-syntomic algebras
(`TauCeti/RingTheory/Syntomic/IndSyntomic.lean`), the ring maps that Česnavičius–Scholze use to
refine André's flatness lemma. Unlike `TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension n`,
the relative dimension is not fixed and may vary from chart to chart.

## Main definitions and results

* `TauCeti.Algebra.IsSyntomic R S`: `S` is a syntomic `R`-algebra.
* `TauCeti.Algebra.isSyntomic_iff_locally`: for rings in one universe, `S` is syntomic over `R`
  iff the structure map is locally standard syntomic of some relative dimension, in the sense of
  Mathlib's `RingHom.Locally`.
* `TauCeti.Algebra.IsSyntomic.of_isStandardSyntomicOfRelativeDimension`: standard syntomic algebras
  are syntomic.
* `TauCeti.Algebra.IsSyntomic.of_locally`: an algebra that is locally standard syntomic of one
  relative dimension `n` is syntomic.
* `TauCeti.Algebra.IsSyntomic.flat`, `TauCeti.Algebra.IsSyntomic.finitePresentation`: syntomic
  algebras are flat and of finite presentation.
* `TauCeti.Algebra.IsSyntomic.of_algEquiv`: being syntomic is invariant under isomorphism.
* `TauCeti.Algebra.IsSyntomic.baseChange`: syntomic algebras are stable under base change.
* `TauCeti.Algebra.IsSyntomic.trans`: syntomic algebras are stable under composition
  (Stacks Lemma 10.136.17).

## Implementation notes

The cover in the definition is a `Finset`, as in Stacks Definition 10.136.1 read through
Lemma 10.136.15; arbitrary covers give the same notion (`RingHom.locally_iff_finite`).
The comparison with `RingHom.Locally` and the composition theorem are stated for rings in a single
universe, the setting of Mathlib's `RingHom.Locally`.

## References

* [Stacks Project, Section 10.136](https://stacks.math.columbia.edu/tag/00SL), Lemmas 10.136.4,
  10.136.15 and 10.136.17
* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, §2.3.3 and footnote 11
-/

public section

open scoped TensorProduct

universe u v w

namespace TauCeti.Algebra

/-- An `R`-algebra `S` is *syntomic* if finitely many `g ∈ S` generate the unit ideal and each
localization `S[1/g]` is a standard syntomic `R`-algebra of some relative dimension (Stacks,
Lemmas 10.136.4 and 10.136.15). -/
class IsSyntomic (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] : Prop where
  /-- A finite cover of `Spec S` by principal opens on which `S` is standard syntomic. -/
  exists_cover : ∃ s : Finset S, Ideal.span (s : Set S) = ⊤ ∧
    ∀ g ∈ s, ∃ n : ℕ, IsStandardSyntomicOfRelativeDimension n R (Localization.Away g)

/-- For rings in one universe, an `R`-algebra `S` is syntomic if and only if its structure map is
locally standard syntomic of some relative dimension, in the sense of `RingHom.Locally`. -/
theorem isSyntomic_iff_locally {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] :
    IsSyntomic R S ↔ RingHom.Locally
      (fun f ↦ ∃ n, TauCeti.IsStandardSyntomicOfRelativeDimension n f) (algebraMap R S) := by
  rw [RingHom.locally_iff_finite]
  simp_rw [← IsScalarTower.algebraMap_eq, isStandardSyntomicOfRelativeDimension_algebraMap]
  exact ⟨fun ⟨h⟩ ↦ by simpa using h, fun ⟨s, hs, h⟩ ↦ ⟨s, hs, h⟩⟩

namespace IsSyntomic

variable {R : Type u} {S : Type v} {S' : Type w} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing S'] [Algebra R S']

/-- A standard syntomic algebra is syntomic. -/
theorem of_isStandardSyntomicOfRelativeDimension (n : ℕ)
    [IsStandardSyntomicOfRelativeDimension n R S] : IsSyntomic R S :=
  ⟨⟨{1}, by simp, fun g _ ↦
    ⟨n, IsStandardSyntomicOfRelativeDimension.trans_localization_away (S := S) g⟩⟩⟩

/-- An algebra that is locally standard syntomic of one relative dimension `n` is syntomic. -/
theorem of_locally {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (h : RingHom.Locally (TauCeti.IsStandardSyntomicOfRelativeDimension n) (algebraMap R S)) :
    IsSyntomic R S :=
  isSyntomic_iff_locally.mpr <| RingHom.locally_of_locally (fun hf ↦ ⟨n, hf⟩) h

/-- A syntomic algebra is flat. -/
instance flat [h : IsSyntomic R S] : Module.Flat R S := by
  -- Flatness is checked on the cover of `Spec S`, where it holds for standard syntomic charts.
  obtain ⟨s, hs, hst⟩ := h.exists_cover
  refine Module.flat_of_isLocalized_span _ _ (s : Set S) hs _
    (fun g ↦ Algebra.linearMap S (Localization.Away g.val)) fun g ↦ ?_
  obtain ⟨n, _⟩ := hst g.val g.property
  exact IsStandardSyntomicOfRelativeDimension.flat (n := n)

/-- A syntomic algebra is of finite presentation. -/
instance finitePresentation [h : IsSyntomic R S] : _root_.Algebra.FinitePresentation R S := by
  -- Finite presentation is checked on the cover of `Spec S`.
  obtain ⟨s, hs, hst⟩ := h.exists_cover
  refine _root_.Algebra.FinitePresentation.of_span_eq_top_target (s : Set S) hs fun g hg ↦ ?_
  obtain ⟨n, _⟩ := hst g hg
  exact IsStandardSyntomicOfRelativeDimension.finitePresentation (n := n)

/-- Being syntomic is invariant under isomorphism of algebras. -/
theorem of_algEquiv [h : IsSyntomic R S] (e : S ≃ₐ[R] S') : IsSyntomic R S' := by
  classical
  obtain ⟨s, hs, hst⟩ := h.exists_cover
  refine ⟨⟨s.image e, ?_, ?_⟩⟩
  · rw [Finset.coe_image, ← Ideal.map_span, hs, Ideal.map_top]
  · simp only [Finset.mem_image]
    rintro - ⟨g, hg, rfl⟩
    obtain ⟨n, hn⟩ := hst g hg
    exact ⟨n, hn.of_algEquiv (IsLocalization.algEquivOfAlgEquiv (Localization.Away g)
      (Localization.Away (e g)) e (Submonoid.map_powers e g))⟩

/-- Syntomic algebras are stable under base change: if `S` is syntomic over `R`, then
`T ⊗[R] S` is syntomic over `T`. -/
instance baseChange [h : IsSyntomic R S] (T : Type w) [CommRing T] [Algebra R T] :
    IsSyntomic T (T ⊗[R] S) := by
  classical
  -- The charts are `T ⊗[R] S[1/g] ≅ (T ⊗[R] S)[1/(1 ⊗ g)]` for `g` in a cover of `Spec S`.
  obtain ⟨s, hs, hst⟩ := h.exists_cover
  refine ⟨⟨s.image (_root_.Algebra.TensorProduct.includeRight (R := R) (A := T)), ?_, ?_⟩⟩
  · rw [Finset.coe_image, ← Ideal.map_span, hs, Ideal.map_top]
  · simp only [Finset.mem_image]
    rintro - ⟨g, hg, rfl⟩
    obtain ⟨n, _⟩ := hst g hg
    exact ⟨n, IsStandardSyntomicOfRelativeDimension.of_algEquiv
      (IsLocalization.Away.tensorProductEquivTMulRight R T g (Localization.Away g))⟩

/-- Syntomic algebras are stable under composition (Stacks, Lemma 10.136.17): if `S` is syntomic
over `R` and `T` is syntomic over `S`, then `T` is syntomic over `R`. -/
theorem trans {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra S T] [Algebra R T] [IsScalarTower R S T] [hS : IsSyntomic R S] [hT : IsSyntomic S T] :
    IsSyntomic R T := by
  let P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop :=
    fun f ↦ ∃ n, TauCeti.IsStandardSyntomicOfRelativeDimension n f
  have hPi : RingHom.RespectsIso P := by
    constructor
    · intro _ _ _ _ _ _ f e ⟨n, hn⟩
      exact ⟨n, (isStandardSyntomicOfRelativeDimension_respectsIso n).left f e hn⟩
    · intro _ _ _ _ _ _ f e ⟨n, hn⟩
      exact ⟨n, (isStandardSyntomicOfRelativeDimension_respectsIso n).right f e hn⟩
  have hPl : RingHom.LocalizationPreserves P := by
    intro _ _ _ _ f M R' S' _ _ _ _ _ _ ⟨n, hn⟩
    exact ⟨n, (isStandardSyntomicOfRelativeDimension_isStableUnderBaseChange
      n).localizationPreserves f M R' S' hn⟩
  have hPc : RingHom.StableUnderComposition P := by
    intro _ _ _ _ _ _ f g ⟨n, hf⟩ ⟨m, hg⟩
    exact ⟨m + n, hg.comp hf⟩
  rw [isSyntomic_iff_locally, IsScalarTower.algebraMap_eq R S T]
  exact RingHom.locally_stableUnderComposition hPi hPl hPc _ _
    (isSyntomic_iff_locally.mp hS) (isSyntomic_iff_locally.mp hT)

end IsSyntomic

end TauCeti.Algebra
