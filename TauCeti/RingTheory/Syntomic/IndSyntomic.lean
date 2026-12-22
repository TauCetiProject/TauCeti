/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Syntomic.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Ind-syntomic algebras

An algebra `S` over a commutative ring `R` is *ind-syntomic* if every `R`-algebra map from a
finitely presented `R`-algebra to `S` factors through a syntomic `R`-algebra
(`TauCeti.Algebra.IsSyntomic`). By Stacks Lemma 10.127.4 this is equivalent to `S` being a filtered
colimit of syntomic `R`-algebras. Česnavičius–Scholze's version of André's flatness lemma produces
ind-syntomic, rather than merely faithfully flat, extensions of perfectoid rings in which monic
polynomials acquire roots; the root-adjoining algebras `R[T^{1/p^∞}]` are the basic examples.
Ind-syntomic does not include faithful flatness.

## Main definitions and results

* `TauCeti.Algebra.IsIndSyntomic R S`: `S` is an ind-syntomic `R`-algebra.
* `TauCeti.Algebra.IsIndSyntomic.of_isSyntomic`: syntomic algebras are ind-syntomic.
* `TauCeti.Algebra.IsIndSyntomic.of_algEquiv`: being ind-syntomic is invariant under isomorphism.
* `TauCeti.Algebra.IsIndSyntomic.flat`: ind-syntomic algebras are flat.

## Implementation notes

The definition is the factorization form, which needs no colimit diagram. The base ring, the
algebra and the test algebras all live in one universe `u`. Flatness follows from the equational
criterion: a relation `∑ fᵢ xᵢ = 0` in `S` is the image of the universal relation in the finitely
presented algebra `R[X₁, …, Xₗ] ⧸ (∑ fᵢ Xᵢ)`, which becomes trivial in a syntomic, hence flat,
algebra through which the map to `S` factors.

## References

* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, §2.3.3
* [Stacks Project, Lemma 10.127.4](https://stacks.math.columbia.edu/tag/07C3)
-/

public section

universe u

namespace TauCeti.Algebra

/-- An `R`-algebra `S` is *ind-syntomic* if every `R`-algebra map from a finitely presented
`R`-algebra to `S` factors through a syntomic `R`-algebra (Česnavičius–Scholze §2.3.3;
equivalently, by Stacks Lemma 10.127.4, `S` is a filtered colimit of syntomic `R`-algebras). -/
class IsIndSyntomic (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] : Prop where
  /-- Every map from a finitely presented algebra factors through a syntomic algebra. -/
  exists_factorization (B : Type u) [CommRing B] [Algebra R B]
    [_root_.Algebra.FinitePresentation R B] (f : B →ₐ[R] S) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T), IsSyntomic R T ∧
      ∃ (g : B →ₐ[R] T) (h : T →ₐ[R] S), h.comp g = f

namespace IsIndSyntomic

variable {R S S' : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S']

/-- A syntomic algebra is ind-syntomic. -/
instance of_isSyntomic [IsSyntomic R S] : IsIndSyntomic R S :=
  ⟨fun _ _ _ _ f ↦ ⟨S, inferInstance, inferInstance, ‹_›, f, AlgHom.id R S, rfl⟩⟩

/-- Being ind-syntomic is invariant under isomorphism of algebras. -/
theorem of_algEquiv [IsIndSyntomic R S] (e : S ≃ₐ[R] S') : IsIndSyntomic R S' := by
  refine ⟨fun B _ _ _ f ↦ ?_⟩
  obtain ⟨T, _, _, hT, g, h, hgh⟩ :=
    exists_factorization (S := S) B ((e.symm : S' →ₐ[R] S).comp f)
  refine ⟨T, inferInstance, inferInstance, hT, g, (e : S →ₐ[R] S').comp h, ?_⟩
  rw [AlgHom.comp_assoc, hgh, ← AlgHom.comp_assoc]
  ext
  simp

/-- An ind-syntomic algebra is flat. -/
instance flat [IsIndSyntomic R S] : Module.Flat R S := by
  -- By the equational criterion, every relation `∑ fᵢ xᵢ = 0` in `S` must be shown trivial.
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx ↦ ?_
  -- The universal relation `∑ fᵢ Xᵢ` and the finitely presented algebra it cuts out.
  let r : MvPolynomial (Fin l) R := ∑ i, f i • MvPolynomial.X i
  let π := Ideal.Quotient.mkₐ R (Ideal.span {r})
  have : _root_.Algebra.FinitePresentation R (MvPolynomial (Fin l) R ⧸ Ideal.span {r}) :=
    _root_.Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton r)
  have hr : MvPolynomial.aeval x r = 0 := by simpa [r] using hfx
  have hker : ∀ a ∈ Ideal.span {r}, MvPolynomial.aeval x a = 0 := fun a ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp [hr]
  let φ := Ideal.Quotient.liftₐ (Ideal.span {r}) (MvPolynomial.aeval x) hker
  obtain ⟨T, _, _, _, g, h, hgh⟩ := exists_factorization _ φ
  -- In the flat algebra `T` the image of the universal relation is trivial.
  let y : Fin l → T := fun i ↦ g (π (MvPolynomial.X i))
  have hy : ∑ i, f i • y i = 0 := by
    have : g (π r) = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton_self r), map_zero]
    simpa [y, r] using this
  obtain ⟨k, a, z, hyz, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hy
  -- Mapping a trivialization in `T` to `S` along `h` trivializes the relation in `S`.
  refine ⟨k, a, h ∘ z, fun i ↦ ?_, ha⟩
  have hx : x i = h (y i) := by
    have hXi := DFunLike.congr_fun hgh (π (MvPolynomial.X i))
    rw [AlgHom.comp_apply] at hXi
    simp only [y, hXi]
    -- The goal is `x i = φ (π (X i))`, and `φ (π (X i))` is `aeval x (X i)` by definition of
    -- the quotient lift (`Ideal.Quotient.lift_mk` holds by `rfl`).
    exact (MvPolynomial.aeval_X x i).symm
  simp [hx, hyz i]

end IsIndSyntomic

end TauCeti.Algebra
