/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Maps

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Descent of unit ideals

This file contains two criteria for unit ideals.

The first one concerns a homomorphism into an arbitrary product of rings. A finitely generated ideal
extends to the unit ideal of the product if and only if it extends to the unit ideal of every
factor.

The second one concerns the equalizer `R` of two ring homomorphisms `d₀, d₁ : P → C`. If the
difference `d₀ - d₁` is surjective, then an ideal of `R` is the unit ideal if and only if its
extension to `P` is. For a cover of a space by two members, let `P` be the product of the rings of
functions on the two members and `C` the ring of functions on their intersection. Then the
surjectivity is the vanishing of the first Čech cohomology. For an inverse system of rings indexed
by the natural numbers, let `P = C` be the product of the rings, `d₀` the identity and `d₁` the
product of the transition maps. Then the surjectivity is the vanishing of the first derived limit.

## Main results

* `Ideal.map_pi_eq_top_iff`: the criterion for a homomorphism into a product.
* `Ideal.map_eq_top_iff_of_forall_exists_sub_eq`: the criterion for an equalizer.
-/

public section

namespace Ideal

/-- A finitely generated ideal extends to the unit ideal of an arbitrary product of rings if and
only if it extends to the unit ideal of every factor. -/
theorem map_pi_eq_top_iff {A ι : Type*} [Semiring A] {B : ι → Type*} [∀ i, Semiring (B i)]
    (g : ∀ i, A →+* B i) {I : Ideal A} (hI : I.FG) :
    I.map (RingHom.pi g) = ⊤ ↔ ∀ i, I.map (g i) = ⊤ := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hi : (Pi.evalRingHom B i).comp (RingHom.pi g) = g i := RingHom.ext fun _ ↦ rfl
    rw [← hi, ← map_map, h, map_top]
  · obtain ⟨n, x, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hI
    simp only [submodule_span_eq, map_span, ← Set.range_comp, eq_top_iff_one,
      mem_span_range_iff_exists_fun] at h ⊢
    choose a ha using h
    exact ⟨fun k i ↦ a i k, funext fun i ↦ by simpa using ha i⟩

/-- **Unit ideals descend along an equalizer without first cohomology.** Let `g : R → P` be the
equalizer of two ring homomorphisms `d₀, d₁ : P → C` whose difference is surjective. Then an ideal
of `R` is the unit ideal if and only if its extension to `P` is. -/
theorem map_eq_top_iff_of_forall_exists_sub_eq {R P C : Type*} [Semiring R] [CommRing P]
    [CommRing C] {g : R →+* P} (hg : Function.Injective g) {d₀ d₁ : P →+* C}
    (h : d₀.comp g = d₁.comp g) (hP : ∀ p, d₀ p = d₁ p → ∃ z, g z = p)
    (hC : ∀ w, ∃ p, d₀ p - d₁ p = w) {I : Ideal R} : I.map g = ⊤ ↔ I = ⊤ := by
  refine ⟨fun hI ↦ ?_, fun hI ↦ by rw [hI, map_top]⟩
  obtain ⟨n, c, x, hc⟩ := Submodule.mem_span_set'.1 ((eq_top_iff_one _).1 hI)
  choose y hy hyx using fun i ↦ (x i).property
  simp only [← hyx, smul_eq_mul] at hc
  have h₀ := congrArg d₀ hc
  have h₁ := congrArg d₁ hc
  have hz (i) : d₀ (g (y i)) = d₁ (g (y i)) := RingHom.congr_fun h (y i)
  simp only [map_sum, map_mul, map_one, hz] at h₀ h₁
  -- Modify the coefficients `c i` by an alternating combination of the `g (y j)`, which does not
  -- change the sum, so that their two images agree.
  choose u hu using fun i j ↦ hC (d₀ (c i) * d₁ (c j))
  have ha (i) : ∃ b, g b = c i - ∑ j, (u i j - u j i) * g (y j) := by
    refine hP _ (sub_eq_zero.1 ?_)
    have hj (j) : (d₀ (u i j) - d₀ (u j i)) * d₁ (g (y j)) - (d₁ (u i j) - d₁ (u j i)) *
        d₁ (g (y j)) = d₀ (c i) * (d₁ (c j) * d₁ (g (y j))) -
          d₁ (c i) * (d₀ (c j) * d₁ (g (y j))) := by
      linear_combination d₁ (g (y j)) * (hu i j - hu j i)
    have hs := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hj j
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, h₀, h₁, mul_one] at hs
    simp only [map_sub, map_sum, map_mul, hz]
    linear_combination -hs
  choose b hb using ha
  have halt : ∑ i, (∑ j, (u i j - u j i) * g (y j)) * g (y i) = 0 := by
    simp only [Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_right_comm _ _ _
  have hone : ∑ i, b i * y i = 1 := hg <| by
    simp only [map_sum, map_mul, hb, sub_mul (c _), Finset.sum_sub_distrib, hc, halt, sub_zero,
      map_one]
  exact (eq_top_iff_one _).2 (hone ▸ sum_mem fun i _ ↦ I.mul_mem_left _ (hy i))

end Ideal
