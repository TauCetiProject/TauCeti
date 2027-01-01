/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ValuationRing
public import TauCeti.RingTheory.FittingIdeal.BaseChange
public import TauCeti.RingTheory.FittingIdeal.Extension
public import TauCeti.RingTheory.FittingIdeal.Matrix
public import TauCeti.RingTheory.PruferDomain.Basic

import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Basic
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.RingTheory.PruferDomain.Localization

/-!
# Fitting ideals over Prüfer domains

A Prüfer domain is a domain whose localizations at maximal ideals are valuation rings, that is
domains whose ideals are totally ordered. No noetherian, discreteness or completeness hypothesis
is made: Dedekind domains are examples, and so is the ring of integers `O_C` of a complete
algebraically closed nonarchimedean field. This file shows that the zeroth Fitting ideal behaves
over such rings like the determinant of a square matrix.

* Over a Bézout ring, such as a valuation ring, `Fitt₀(M)` is principal for a finitely presented
  module `M`, since it is finitely generated.
* `Fitt₀` is multiplicative on short exact sequences `0 → A → B → C → 0` of finitely generated
  modules over a Prüfer domain. Over a valuation ring, a finitely presented torsion `C` is
  quadratically presented (`TauCeti.IsQuadraticallyPresented.of_isTorsion`), and this is the
  Dasgupta–Kakde formula for quadratically presented quotients; if `C` is not torsion, neither
  is `B`, and both sides vanish. Localization passes to Prüfer domains. For a general `C`, each
  maximal minor of the relations of `B` involves finitely many relations, so it comes from a
  finitely presented extension.

These are the facts behind Fargues's degree of a finitely presented torsion module over a
rank-one valuation ring, the valuation of a generator of `Fitt₀(M)`, which is additive in exact
sequences although such modules have no finite composition series in general.

## Main results

* `TauCeti.isPrincipal_fittingIdeal`: over a Bézout ring, such as a valuation ring, the Fitting
  ideals of a finitely presented module are principal.
* `TauCeti.fittingIdeal_zero_eq_mul_of_exact_of_isPruferDomain`: over a Prüfer domain, such as a
  valuation ring, `Fitt₀(B) = Fitt₀(A) Fitt₀(C)` for a short exact sequence `0 → A → B → C → 0` of
  finite modules.

## References

* L. Fargues, *La filtration de Harder–Narasimhan en théorie de Dieudonné et applications*,
  J. reine angew. Math. 645 (2010), §2, after Définition 3.
* S. Dasgupta, M. Kakde, *On the Brumer–Stark conjecture*, Ann. of Math. (2) 197 (2023),
  Lemma 2.6.
-/

public section

open Module LinearMap

namespace TauCeti

section ValuationRing

variable {V M : Type*} [CommRing V] [AddCommGroup M] [Module V M]

/-- Over a Bézout ring, such as a valuation ring, the Fitting ideals of a finitely presented
module are principal. -/
theorem isPrincipal_fittingIdeal [IsBezout V] [Module.FinitePresentation V M] (k : ℕ) :
    (fittingIdeal V M k).IsPrincipal :=
  IsBezout.isPrincipal_of_FG _ (fittingIdeal_fg k)

variable [IsDomain V] [ValuationRing V]

variable {A B C : Type*} [AddCommGroup A] [Module V A] [AddCommGroup B] [Module V B]
  [AddCommGroup C] [Module V C] {i : A →ₗ[V] B} {q : B →ₗ[V] C}

private theorem fittingIdeal_zero_eq_mul_of_exact_local [Module.Finite V A] [Module.Finite V B]
    [Module.FinitePresentation V C] (hi : Function.Injective i) (hq : Function.Surjective q)
    (hiq : Function.Exact i q) :
    fittingIdeal V B 0 = fittingIdeal V A 0 * fittingIdeal V C 0 := by
  -- A torsion `C` is quadratically presented; otherwise both sides vanish.
  by_cases hC : Module.IsTorsion V C
  · exact fittingIdeal_eq_mul_of_exact hi hq hiq (.of_isTorsion hC)
  -- A torsion `B` would have the torsion quotient `C`.
  have hB : ¬ Module.IsTorsion V B := fun hB ↦ hC (hB.of_surjective hq)
  rw [← fittingIdeal_zero_ne_bot_iff_isTorsion, not_not] at hB hC
  rw [hB, hC, Ideal.mul_bot]

end ValuationRing

variable {R A B C : Type*} [CommRing R] [IsDomain R] [IsPruferDomain R]
  [AddCommGroup A] [Module R A] [Module.Finite R A] [AddCommGroup B] [Module R B]
  [Module.Finite R B] [AddCommGroup C] [Module R C] {i : A →ₗ[R] B} {q : B →ₗ[R] C}

private theorem fittingIdeal_zero_eq_mul_of_exact_of_finitePresentation
    [Module.FinitePresentation R C] (hi : Function.Injective i) (hq : Function.Surjective q)
    (hiq : Function.Exact i q) :
    fittingIdeal R B 0 = fittingIdeal R A 0 * fittingIdeal R C 0 := by
  refine Ideal.eq_of_localization_maximal fun m hm ↦ ?_
  let : m.IsMaximal := hm
  let S := Localization.AtPrime m
  have h := fittingIdeal_zero_eq_mul_of_exact_local
    (i := i.baseChange S) (q := q.baseChange S)
    (Module.Flat.lTensor_preserves_injective_linearMap i hi) (q.baseChange_surjective S hq)
    (Module.Flat.lTensor_exact S hiq)
  simpa only [fittingIdeal_baseChange, Ideal.map_mul] using h

/-- **The zeroth Fitting ideal is multiplicative over a Prüfer domain.** For a short exact
sequence `0 → A → B → C → 0` of finite modules over a Prüfer domain, such as a valuation ring,
`Fitt₀(B) = Fitt₀(A) Fitt₀(C)`. -/
theorem fittingIdeal_zero_eq_mul_of_exact_of_isPruferDomain [Module.Finite R C]
    (hi : Function.Injective i) (hq : Function.Surjective q) (hiq : Function.Exact i q) :
    fittingIdeal R B 0 = fittingIdeal R A 0 * fittingIdeal R C 0 := by
  refine le_antisymm ?_ (fittingIdeal_mul_le_of_exact hq hiq 0 0)
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R B
  obtain ⟨m, πA, hπA⟩ := Module.Finite.exists_fin' R A
  rw [fittingIdeal_eq_minorsIdeal_ker hp, Submodule.minorsIdeal_le_iff]
  intro φ v hv
  -- The relations `v` present a module `B'` over `B`, with an extension `A' → B' → C'` over the
  -- given one, where `A'` is generated by lifts of generators of `A`.
  let V := Submodule.span R (Set.range v)
  let p' := V.liftQ p (Submodule.span_le.2 (Set.range_subset_iff.2 hv))
  have hp' : Function.Surjective p' := .of_comp (g := V.mkQ) <| by rwa [← coe_comp, V.liftQ_mkQ]
  obtain ⟨l, hl⟩ := Module.projective_lifting_property p' (i ∘ₗ πA) hp'
  have : Module.FinitePresentation R ((Fin n → R) ⧸ V) :=
    .quotient (Submodule.fg_span (Set.finite_range v))
  have : Module.FinitePresentation R (((Fin n → R) ⧸ V) ⧸ range l) :=
    .quotient (Submodule.fg_range l)
  have hdet : (Matrix.of fun a b ↦ φ b (v a)).det ∈ fittingIdeal R ((Fin n → R) ⧸ V) 0 := by
    rw [fittingIdeal_eq_minorsIdeal_ker V.mkQ_surjective, Submodule.ker_mkQ]
    exact Submodule.det_mem_minorsIdeal φ fun a ↦ Submodule.subset_span ⟨a, rfl⟩
  rw [fittingIdeal_zero_eq_mul_of_exact_of_finitePresentation (range l).injective_subtype
    (range l).mkQ_surjective (exact_subtype_mkQ _)] at hdet
  refine Ideal.mul_mono ?_ ?_ hdet
  · -- `A'` maps onto the image of `A` in `B`.
    have hmap : (range l).map p' = range i := by
      rw [← range_comp, hl, range_comp_of_range_eq_top i (range_eq_top.2 hπA)]
    rw [fittingIdeal_congr ((LinearEquiv.ofInjective i hi).trans (.ofEq _ _ hmap.symm))]
    exact fittingIdeal_le_of_surjective (p'.submoduleMap_surjective (range l)) 0
  · have hle : range l ≤ ker (q ∘ₗ p') := by
      rw [range_le_ker_iff, comp_assoc, hl, ← comp_assoc, hiq.linearMap_comp_eq_zero, zero_comp]
    exact fittingIdeal_le_of_surjective (surjective_range_liftQ hle (hq.comp hp')) 0

end TauCeti
