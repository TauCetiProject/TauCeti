/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.LinearAlgebra.FreeModule.RelationSpecialization
public import TauCeti.RingTheory.HahnSeries.PowerSeries
public import TauCeti.RingTheory.PowerSeries.Derivative
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# A basis of the polynomial relations among power series

Let `f₁, …, fₙ` be formal power series over a field `K` whose span over the rational functions
`K(X)`, inside the Laurent series field `K⸨X⸩`, has dimension `m`. The polynomial relations
`c : ι → K[X]` with `∑ i, c i • f i = 0` form a free `K[X]`-module with a basis
`C₁, …, C_{n - m}` whose specializations `C₁(ξ), …, C_{n - m}(ξ)` at every point `ξ ∈ K` are
linearly independent over `K` (`TauCeti.exists_basis_ker_linearCombination_linearIndependent_eval`).

This is Beukers' Lemma 3.1, an input to his Theorem 3.2, which, applied to E-functions, turns a
linear relation among their values at an algebraic point into a polynomial relation among the
functions. The general form, for a linear map out of `ι → R` with projective range over any
commutative ring, and the rank formula over a fraction field, are in
`TauCeti.LinearAlgebra.FreeModule.RelationSpecialization`.

## References

* F. Beukers, *A refined version of the Siegel–Shidlovskii theorem*, Ann. of Math. (2) **163**
  (2006), 369–379, Lemma 3.1.
-/

public section

open Module Submodule
open scoped LaurentSeries RatFunc Polynomial

namespace TauCeti

open PowerSeries in
/-- **Beukers' Lemma 3.1.** Let `f : ι → K⟦X⟧` be power series whose span over `K(X)` in the
Laurent series field has dimension `m`. The module of polynomial relations among the `f i` has a
basis indexed by `Fin (card ι - m)` whose specializations at every `ξ : K` are linearly
independent over `K`. -/
theorem exists_basis_ker_linearCombination_linearIndependent_eval {K : Type*} [Field K] {ι : Type*}
    [Fintype ι] (f : ι → K⟦X⟧) :
    ∃ b : Basis (Fin (Fintype.card ι -
        finrank (RatFunc K) (span (RatFunc K) (Set.range fun i ↦ (f i : K⸨X⸩)))))
        K[X] (LinearMap.ker (Fintype.linearCombination K[X] f)),
      ∀ ξ : K, LinearIndependent K fun j i ↦ ((b j : ι → K[X]) i).eval ξ := by
  -- The relations among the `f i` are the relations among their images in `K⸨X⸩`.
  let e := (IsScalarTower.toAlgHom K[X] K⟦X⟧ K⸨X⸩).toLinearMap
  have he : LinearMap.ker e = ⊥ := LinearMap.ker_eq_bot.mpr (IsFractionRing.injective K⟦X⟧ K⸨X⸩)
  have hcomp : (Fintype.linearCombination K[X] fun i ↦ (f i : K⸨X⸩)) =
      e ∘ₗ Fintype.linearCombination K[X] f := by
    rw [e.comp_fintypeLinearCombination]
    simp only [e, Function.comp_def, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom',
      LaurentSeries.coe_algebraMap]
  have h := finrank_ker_linearCombination_add_finrank_span (R := K[X]) (F := RatFunc K)
    fun i ↦ (f i : K⸨X⸩)
  rw [hcomp, LinearMap.ker_comp_of_ker_eq_bot _ he] at h
  let b := Module.finBasisOfFinrankEq K[X] _ (Nat.eq_sub_of_add_eq h)
  exact ⟨b, fun ξ ↦ LinearMap.linearIndependent_ringHom_comp_basis_ker _ b
    (Polynomial.evalRingHom ξ)⟩

end TauCeti
