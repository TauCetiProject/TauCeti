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
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.RingTheory.PruferDomain.Localization

/-!
# Fitting ideals over valuation rings and Prüfer domains

Let `V` be a valuation ring, that is a domain whose ideals are totally ordered, and `M` a finitely
presented `V`-module. No noetherian, discreteness or completeness hypothesis is made: the ring of
integers `O_C` of a complete algebraically closed nonarchimedean field is the motivating example.
This file shows that the zeroth Fitting ideal behaves on such modules like the determinant of a
square matrix.

* `Fitt₀(M)` is principal, since it is finitely generated and `V` is a Bézout ring. This part
  holds over every Bézout ring.
* `Fitt₀` is multiplicative on short exact sequences `0 → A → B → C → 0` of finitely generated
  modules over a Prüfer domain when `C` is finitely presented. Over a valuation ring, a torsion
  `C` is quadratically presented
  (`TauCeti.IsQuadraticallyPresented.of_isTorsion`), and this is the Dasgupta–Kakde formula for
  quadratically presented quotients; otherwise neither `B` nor `C` is torsion and both sides
  vanish.

These are the facts behind Fargues's degree of a finitely presented torsion module over a
rank-one valuation ring, the valuation of a generator of `Fitt₀(M)`, which is additive in exact
sequences although such modules have no finite composition series in general.

## Main results

* `TauCeti.isPrincipal_fittingIdeal`: over a Bézout ring, such as a valuation ring, the Fitting
  ideals of a finitely presented module are principal.
* `TauCeti.fittingIdeal_eq_mul_of_exact_of_finitePresentation`: over a valuation ring,
  `Fitt₀(B) = Fitt₀(A) Fitt₀(C)` for a short exact sequence `0 → A → B → C → 0` of finite modules
  with `C` finitely presented.
* `TauCeti.fittingIdeal_zero_eq_mul_of_exact_of_isPruferDomain`: the Prüfer-domain formula.

## References

* L. Fargues, *La filtration de Harder–Narasimhan en théorie de Dieudonné et applications*,
  J. reine angew. Math. 645 (2010), §2, after Définition 3.
* S. Dasgupta, M. Kakde, *On the Brumer–Stark conjecture*, Ann. of Math. (2) 197 (2023),
  Lemma 2.6.
-/

public section

open Module LinearMap

namespace TauCeti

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

/-- Over a Prüfer domain, the zeroth Fitting ideal is multiplicative in a short exact sequence
of finite modules with finitely presented quotient. -/
theorem fittingIdeal_zero_eq_mul_of_exact_of_isPruferDomain {R A B C : Type*}
    [CommRing R] [IsDomain R] [IsPruferDomain R]
    [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B]
    [AddCommGroup C] [Module R C] [Module.FinitePresentation R C]
    {i : A →ₗ[R] B} {q : B →ₗ[R] C} (hi : Function.Injective i) (hq : Function.Surjective q)
    (hiq : Function.Exact i q) :
    fittingIdeal R B 0 = fittingIdeal R A 0 * fittingIdeal R C 0 := by
  refine Ideal.eq_of_localization_maximal fun P hP ↦ ?_
  let : P.IsMaximal := hP
  let S := Localization.AtPrime P
  have h := fittingIdeal_zero_eq_mul_of_exact_local
    (i := i.baseChange S) (q := q.baseChange S)
    (Module.Flat.lTensor_preserves_injective_linearMap i hi) (q.baseChange_surjective S hq)
    (Module.Flat.lTensor_exact S hiq)
  simpa only [fittingIdeal_baseChange, Ideal.map_mul] using h

/-- **The zeroth Fitting ideal is multiplicative over a valuation ring.** For a short exact
sequence `0 → A → B → C → 0` of finite modules over a valuation ring with `C` finitely presented,
`Fitt₀(B) = Fitt₀(A) Fitt₀(C)`. -/
theorem fittingIdeal_eq_mul_of_exact_of_finitePresentation [Module.Finite V A] [Module.Finite V B]
    [Module.FinitePresentation V C] (hi : Function.Injective i) (hq : Function.Surjective q)
    (hiq : Function.Exact i q) :
    fittingIdeal V B 0 = fittingIdeal V A 0 * fittingIdeal V C 0 :=
  fittingIdeal_zero_eq_mul_of_exact_of_isPruferDomain hi hq hiq

end TauCeti
