/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Completing a column-finite linear map from polynomial chains to power-series chains

Let `σ` be a set of generators and `g : σ → σ →₀ R[X]` a family of finitely supported chains,
so that `Finsupp.linearCombination R[X] g` is an `R[X]`-linear map on the finitely supported
chains `σ →₀ R[X]`, with matrix coefficients `g C D`. Suppose that every generator `D` occurs in
only finitely many of the chains `g C`: the matrix is *column finite*. Then the same matrix acts
on the **completed chains** `σ → R[[X]]`, the full direct product over the generators with no
condition on the support, by

`(c ↦ fun D ↦ ∑ᶠ C, g C D * c C)`

(`TauCeti.completedLinearCombination`), a finite sum in every component. This is how chain
complexes over `R[X]` with infinitely many generators, such as lattice complexes, are completed
over `R[[X]]`.

The completed map extends `Finsupp.linearCombination R[X] g` on polynomial chains
(`TauCeti.completedLinearCombination_coe`), squares to zero when the finite-support map does
(`TauCeti.completedLinearCombination_comp_self`), and is natural in the coefficient ring
(`TauCeti.completedLinearCombination_map`).

## Main definitions

* `TauCeti.completedLinearCombination`: the completion of a column-finite
  `Finsupp.linearCombination R[X] g` to the completed chains `σ → R[[X]]`.

## Main results

* `TauCeti.completedLinearCombination_apply`,
  `TauCeti.completedLinearCombination_apply_eq_sum`: the components of the completed map.
* `TauCeti.completedLinearCombination_single`: the completed map on a chain supported at one
  generator.
* `TauCeti.completedLinearCombination_coe`: the completed map extends the finite-support map.
* `TauCeti.completedLinearCombination_comp_self`: it squares to zero when the finite-support map
  does.
* `TauCeti.completedLinearCombination_map`: naturality in the coefficient ring.
-/

public section

open Polynomial

namespace TauCeti

variable {σ R : Type*} [CommRing R]

/-- The component at `D` of `Finsupp.linearCombination R[X] g x` is a sum over any finite set
containing the generators `C` whose chain `g C` involves `D`. -/
private theorem linearCombination_apply_eq_sum {g : σ → σ →₀ R[X]} (x : σ →₀ R[X]) (D : σ)
    {s : Finset σ} (hs : ∀ C, g C D ≠ 0 → C ∈ s) :
    Finsupp.linearCombination R[X] g x D = ∑ C ∈ s, x C * g C D := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, hx, hy, ← Finset.sum_add_distrib]
    simp only [Finsupp.add_apply, add_mul]
  | single C a =>
    rw [Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
    by_cases hC : C ∈ s
    · rw [Finset.sum_eq_single_of_mem C hC fun B _ hB => by simp [hB.symm]]
      simp
    · rw [not_ne_iff.1 (mt (hs C) hC), mul_zero]
      exact (Finset.sum_eq_zero fun B hB => by
        simp [(ne_of_mem_of_not_mem hB hC).symm]).symm

variable (g : σ → σ →₀ R[X]) (hg : ∀ D, {C | g C D ≠ 0}.Finite)

/-- The **completion of a column-finite `Finsupp.linearCombination R[X] g`** to the completed
chains `σ → R[[X]]`. Its component at `D` is the finite sum, over the generators `C` whose chain
`g C` involves `D`, of `g C D` times the component at `C` (`completedLinearCombination_apply`). -/
noncomputable def completedLinearCombination :
    (σ → PowerSeries R) →ₗ[PowerSeries R] σ → PowerSeries R where
  toFun c D := ∑ C ∈ (hg D).toFinset, (g C D : PowerSeries R) * c C
  map_add' c d := by
    funext D
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext D
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun C _ => mul_left_comm _ _ _

variable {g}

/-- The terms of the sum defining a component of the completed map vanish outside any set
containing the generators whose chain involves that component. -/
private theorem support_mul_subset (c : σ → PowerSeries R) (D : σ) {s : Set σ}
    (hs : ∀ C, g C D ≠ 0 → C ∈ s) :
    (Function.support fun C => (g C D : PowerSeries R) * c C) ⊆ s :=
  fun C hC => hs C fun h0 => hC (by simp only [h0, Polynomial.coe_zero, zero_mul])

/-- **The components of the completed map.** The component at `D` is the sum, over all
generators `C`, of `g C D` times the component at `C`; only finitely many terms are nonzero. -/
theorem completedLinearCombination_apply (c : σ → PowerSeries R) (D : σ) :
    completedLinearCombination g hg c D = ∑ᶠ C, (g C D : PowerSeries R) * c C :=
  (finsum_eq_sum_of_support_subset _
    (support_mul_subset c D fun _ hC => (hg D).mem_toFinset.mpr hC)).symm

/-- The component at `D` of the completed map is a sum over any finite set containing the
generators whose chain involves `D`. -/
theorem completedLinearCombination_apply_eq_sum (c : σ → PowerSeries R) (D : σ) {s : Finset σ}
    (hs : ∀ C, g C D ≠ 0 → C ∈ s) :
    completedLinearCombination g hg c D = ∑ C ∈ s, (g C D : PowerSeries R) * c C := by
  rw [completedLinearCombination_apply]
  exact finsum_eq_sum_of_support_subset _ (support_mul_subset c D hs)

/-- The completed map sends the completed chain supported at a single generator `C` with value
`φ` to `φ` times the chain `g C`, read as power series. -/
@[simp]
theorem completedLinearCombination_single [DecidableEq σ] (C : σ) (φ : PowerSeries R) :
    completedLinearCombination g hg (Pi.single C φ) = fun D => φ * (g C D : PowerSeries R) := by
  funext D
  rw [completedLinearCombination_apply_eq_sum hg _ D (s := {C} ∪ (hg D).toFinset)
    fun B hB => Finset.mem_union_right _ ((hg D).mem_toFinset.mpr hB),
    Finset.sum_eq_single_of_mem C (Finset.mem_union_left _ (Finset.mem_singleton_self C))
      fun B _ hB => by rw [Pi.single_eq_of_ne hB, mul_zero],
    Pi.single_eq_same, mul_comm]

/-- **The completed map extends the finite-support map**: reading the coefficients of a
polynomial chain as power series intertwines `Finsupp.linearCombination R[X] g` with its
completion. -/
theorem completedLinearCombination_coe (x : σ →₀ R[X]) :
    completedLinearCombination g hg (fun C => (x C : PowerSeries R)) =
      fun D => (Finsupp.linearCombination R[X] g x D : PowerSeries R) := by
  funext D
  have hs : ∀ C, g C D ≠ 0 → C ∈ (hg D).toFinset := fun _ hC => (hg D).mem_toFinset.mpr hC
  rw [completedLinearCombination_apply_eq_sum hg _ D hs, linearCombination_apply_eq_sum x D hs,
    Polynomial.coe_sum]
  exact Finset.sum_congr rfl fun C _ => by rw [Polynomial.coe_mul, mul_comm]

/-- **The completed map squares to zero when the finite-support map does.** The component at `D`
of the square is a finite sum of multiples of the coefficients of `D` in the squares of the
chains `g B`, which vanish. -/
theorem completedLinearCombination_comp_self
    (h : Finsupp.linearCombination R[X] g ∘ₗ Finsupp.linearCombination R[X] g = 0) :
    completedLinearCombination g hg ∘ₗ completedLinearCombination g hg = 0 := by
  classical
  refine LinearMap.ext fun c => funext fun D => ?_
  set s := (hg D).toFinset
  set T := s.biUnion fun C => (hg C).toFinset
  have hs : ∀ C, g C D ≠ 0 → C ∈ s := fun _ hC => (hg D).mem_toFinset.mpr hC
  have hinner : ∀ C ∈ s, completedLinearCombination g hg c C =
      ∑ B ∈ T, (g B C : PowerSeries R) * c B :=
    fun C hC => completedLinearCombination_apply_eq_sum hg c C fun B hB =>
      Finset.mem_biUnion.mpr ⟨C, hC, (hg C).mem_toFinset.mpr hB⟩
  -- The coefficient of `D` in the square of the chain `g B` vanishes, and is the inner sum below.
  have hcoeff : ∀ B, ∑ C ∈ s, g B C * g C D = 0 := by
    intro B
    have hB := congr_arg (fun x : σ →₀ R[X] => x D) (LinearMap.congr_fun h (Finsupp.single B 1))
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.zero_apply, Finsupp.zero_apply] at hB
    rwa [linearCombination_apply_eq_sum _ D hs] at hB
  rw [LinearMap.comp_apply, completedLinearCombination_apply_eq_sum hg _ D hs,
    Finset.sum_congr rfl fun C hC => by rw [hinner C hC], LinearMap.zero_apply, Pi.zero_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun B _ => ?_
  calc ∑ C ∈ s, (g C D : PowerSeries R) * ((g B C : PowerSeries R) * c B)
      = ((∑ C ∈ s, g B C * g C D : R[X]) : PowerSeries R) * c B := by
        rw [Polynomial.coe_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun C _ => by rw [Polynomial.coe_mul]; ring
    _ = 0 := by rw [hcoeff B, Polynomial.coe_zero, zero_mul]

/-- **Naturality of the completion in the coefficient ring.** If the chains `g' C` over `S[X]` are
obtained from the chains `g C` by applying a ring homomorphism `f : R →+* S` to every coefficient,
then applying `f` to every coefficient of a completed chain intertwines the two completed maps. -/
theorem completedLinearCombination_map {S : Type*} [CommRing S] (f : R →+* S)
    {g' : σ → σ →₀ S[X]} (hg' : ∀ D, {C | g' C D ≠ 0}.Finite)
    (hgg' : ∀ C, (g C).mapRange (Polynomial.map f) (Polynomial.map_zero f) = g' C)
    (c : σ → PowerSeries R) (D : σ) :
    completedLinearCombination g' hg' (fun C => PowerSeries.map f (c C)) D =
      PowerSeries.map f (completedLinearCombination g hg c D) := by
  have hs : ∀ C, g' C D ≠ 0 → C ∈ (hg D).toFinset := fun C hC =>
    (hg D).mem_toFinset.mpr fun h0 => hC (by rw [← hgg', Finsupp.mapRange_apply, h0,
      Polynomial.map_zero])
  rw [completedLinearCombination_apply_eq_sum hg' _ D hs,
    completedLinearCombination_apply_eq_sum hg _ D fun _ hC => (hg D).mem_toFinset.mpr hC,
    map_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [map_mul, ← Polynomial.polynomial_map_coe, ← hgg', Finsupp.mapRange_apply]

end TauCeti
