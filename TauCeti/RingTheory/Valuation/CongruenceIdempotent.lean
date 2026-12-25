/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Valuation.Integers
import Mathlib.Tactic.LinearCombination

/-!
# Congruence-class indicator idempotents in valuation-integer subalgebras

Let `v : Valuation K Γ₀` be a valuation on a field `K` with ring of integers `v.integer`, let `X`
be a finite type, and let `𝕋 : Subalgebra v.integer (X → K)` be a `v.integer`-subalgebra of
`K`-valued functions on `X`. A family of functions `f : ι → X → K` in `𝕋` and a target tuple
`c : ι → K` define the congruence class `{x | ∀ i, v (f i x - c i) < 1}`. The indicator function of
this class is an idempotent of `𝕋`.

If the points of `X` are systems of Hecke eigenvalues and `𝕋` is a Hecke algebra acting on them,
the class consists of the systems congruent to a given one, and the idempotent cuts out the factor
of `𝕋` supported on it. It is analogous to the idempotents that decompose a finite algebra over a
henselian local ring into local factors. Here `v.integer` need not be henselian and `𝕋` need not be
finite over it. Each point outside the class is separated from the class by an explicit element of
`𝕋`, and because `X` is finite, these elements can be multiplied to a single element of `𝕋` from
which the idempotent is formed.

## Main results

* `Valuation.exists_indicator_of_forall_mem_subalgebra`: existence of the congruence-class
  indicator idempotent in `𝕋`.

## Provenance

Adapted from `New.Patching.BaseLevel.exists_indicator_isCongruent` in
`grh/src/New/Congruences/FirstOrder/TiedTraces.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `PadicAlgCl ℓ` and characteristic
polynomial coefficients of Galois representations to an arbitrary field valuation `v : Valuation K
Γ₀` and an arbitrary family of functions in a `v.integer`-subalgebra of `X → K`.
-/

public section

namespace Valuation

variable {K Γ₀ X : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
  (𝕋 : Subalgebra v.integer (X → K))

/-- **Separating a point from a congruence class.** If `f ∈ 𝕋` and `f x'` is not congruent to `c`,
some element of `𝕋` vanishes at `x'` and has valuation at least `1` wherever `f` is congruent to
`c`. -/
private theorem exists_mem_eq_zero_and_one_le {f : X → K} (hf : f ∈ 𝕋) {c : K} {x' : X}
    (hx' : 1 ≤ v (f x' - c)) :
    ∃ u ∈ 𝕋, u x' = 0 ∧ ∀ x, v (f x - c) < 1 → 1 ≤ v (u x) := by
  have hfar (x : X) (hx : v (f x - c) < 1) : 1 ≤ v (f x' - f x) := by
    by_contra! hlt
    exact hx'.not_gt (by simpa using v.map_add_lt hlt hx)
  rcases le_or_gt (v (f x')) 1 with ha | ha
  · -- If `f x'` is integral, take `f x' - f`.
    refine ⟨(⟨f x', ha⟩ : v.integer) • 1 - f, sub_mem (𝕋.smul_mem 𝕋.one_mem _) hf, ?_, ?_⟩
    · simp [Subring.smul_def]
    · simpa [Subring.smul_def] using hfar
  -- Otherwise `(f x')⁻¹` is integral, and `(f x')⁻¹ • f` lies in `𝕋`.
  have ha0 : f x' ≠ 0 := fun h ↦ by simp [h] at ha
  let b : v.integer := ⟨(f x')⁻¹, (v.mem_integer_iff _).2 (by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ ha.le)⟩
  have hb : b • f ∈ 𝕋 := 𝕋.smul_mem hf b
  have hbf (x : X) : (b • f) x = (f x')⁻¹ * f x := by
    rw [Pi.smul_apply, Subring.smul_def, smul_eq_mul]
  by_cases hc : v c < 1
  · -- If `v c < 1`, then `f` has valuation `< 1` on the class. Take `1 - (f x')⁻¹ • f`.
    refine ⟨1 - b • f, sub_mem 𝕋.one_mem hb, ?_, fun x hx ↦ ?_⟩
    · rw [Pi.sub_apply, hbf, inv_mul_cancel₀ ha0, Pi.one_apply, sub_self]
    · have hfx : v (f x) < 1 := by simpa using v.map_add_lt hx hc
      rw [Pi.sub_apply, hbf, Pi.one_apply, v.map_one_sub_of_lt]
      rw [map_mul, map_inv₀]
      exact (mul_le_of_le_one_left' (inv_le_one_of_one_le₀ ha.le)).trans_lt hfx
  · -- Otherwise `f` has valuation `≥ 1` on the class. Take `f * (1 - (f x')⁻¹ • f)`.
    refine ⟨f * (1 - b • f), mul_mem hf (sub_mem 𝕋.one_mem hb), ?_, fun x hx ↦ ?_⟩
    · rw [Pi.mul_apply, Pi.sub_apply, hbf, inv_mul_cancel₀ ha0, Pi.one_apply, sub_self, mul_zero]
    · have hfx : 1 ≤ v (f x) := by
        by_contra! hlt
        exact hc (by simpa using v.map_sub_lt hlt hx)
      have hu : (f * (1 - b • f)) x = (f x')⁻¹ * f x * (f x' - f x) := by
        rw [Pi.mul_apply, Pi.sub_apply, hbf, Pi.one_apply]
        linear_combination (-f x) * inv_mul_cancel₀ ha0
      rw [hu, map_mul, map_mul, map_inv₀]
      have hva : v (f x') ≠ 0 := v.ne_zero_iff.2 ha0
      rcases lt_or_ge (v (f x)) (v (f x')) with hlt | hle
      · rwa [v.map_sub_eq_of_lt_left hlt, mul_right_comm, inv_mul_cancel₀ hva, one_mul]
      · refine one_le_mul ?_ (hfar x hx)
        rw [← inv_mul_cancel₀ hva]
        gcongr

/-- **An indicator idempotent from a separating element.** If `s ∈ 𝕋` vanishes outside `C` and has
valuation at least `1` on `C`, the indicator function of `C` lies in `𝕋`. -/
private theorem exists_isIdempotentElem_of_one_le [Finite X] {s : X → K} (hs : s ∈ 𝕋) {C : Set X}
    (hzero : ∀ x ∉ C, s x = 0) (hone : ∀ x ∈ C, 1 ≤ v (s x)) :
    ∃ A : 𝕋, IsIdempotentElem A ∧ (∀ x ∈ C, A.val x = 1) ∧ ∀ x ∉ C, A.val x = 0 := by
  classical
  have := Fintype.ofFinite X
  -- For `y ∈ C` the inverse of `s y` is integral, so `1 - (s y)⁻¹ • s` lies in `𝕋`. It vanishes at
  -- `y` and is `1` outside `C`. The product over `y ∈ C` is the indicator of the complement.
  let b (y : C) : v.integer := ⟨(s y)⁻¹, (v.mem_integer_iff _).2 (by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (hone y y.property))⟩
  let A : X → K := 1 - ∏ y : C, (1 - b y • s)
  have hA (x : X) : A x = 1 - ∏ y : C, (1 - (s y)⁻¹ * s x) := by
    simp [A, b, Finset.prod_apply, Subring.smul_def]
  have hA_one (x : X) (hx : x ∈ C) : A x = 1 := by
    have hsx : s x ≠ 0 := fun h ↦ by simpa [h] using hone x hx
    rw [hA, Finset.prod_eq_zero (Finset.mem_univ ⟨x, hx⟩) (by simp [hsx]), sub_zero]
  have hA_zero (x : X) (hx : x ∉ C) : A x = 0 := by
    simp [hA, hzero x hx]
  have hA_idem : A * A = A := by
    funext x
    rw [Pi.mul_apply]
    by_cases hx : x ∈ C
    · rw [hA_one x hx, one_mul]
    · rw [hA_zero x hx, zero_mul]
  exact ⟨⟨A, sub_mem 𝕋.one_mem (prod_mem fun y _ ↦
    sub_mem 𝕋.one_mem (𝕋.smul_mem hs (b y)))⟩, Subtype.ext hA_idem, hA_one, hA_zero⟩

/-- **Congruence-class indicator idempotent.** Let `v : Valuation K Γ₀` be a valuation on a field
`K`, let `X` be a finite type, and let `𝕋 : Subalgebra v.integer (X → K)`. Given a family
`f : ι → X → K` in `𝕋` and a target `c : ι → K`, there exists an idempotent `A : 𝕋` that evaluates
to `1` on every `x : X` satisfying `∀ i, v (f i x - c i) < 1` and to `0` on all other `x : X`.
The values of `f` need not be integral. -/
theorem exists_indicator_of_forall_mem_subalgebra {ι : Type*} [Finite X] {f : ι → X → K}
    (hf : ∀ i, f i ∈ 𝕋) (c : ι → K) :
    ∃ A : 𝕋, IsIdempotentElem A ∧
      (∀ x : X, (∀ i, v (f i x - c i) < 1) → A.val x = 1) ∧
      (∀ x : X, ¬(∀ i, v (f i x - c i) < 1) → A.val x = 0) := by
  classical
  have := Fintype.ofFinite X
  let C : Set X := {x | ∀ i, v (f i x - c i) < 1}
  -- Every point outside the class is separated from it by an element of `𝕋`.
  have hsep (x' : (Cᶜ : Set X)) : ∃ u ∈ 𝕋, u x' = 0 ∧ ∀ x ∈ C, 1 ≤ v (u x) := by
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ v (f i x' - c i) := by
      simpa only [C, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] using x'.property
    obtain ⟨u, hu, hu0, hu1⟩ := v.exists_mem_eq_zero_and_one_le 𝕋 (hf i) hi
    exact ⟨u, hu, hu0, fun x hx ↦ hu1 x (hx i)⟩
  choose u hu hu_zero hu_one using hsep
  -- The product of these elements vanishes outside the class and has valuation `≥ 1` on it.
  refine v.exists_isIdempotentElem_of_one_le 𝕋 (s := ∏ x', u x') (prod_mem fun x' _ ↦ hu x')
    (C := C) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨x, hx⟩) (hu_zero ⟨x, hx⟩)
  · rw [Finset.prod_apply, map_prod]
    exact Finset.one_le_prod fun x' _ ↦ hu_one x' x hx

end Valuation
