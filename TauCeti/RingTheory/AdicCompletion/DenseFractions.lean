/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic

import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.AdicCompletion.Bijective
import TauCeti.RingTheory.Ideal.Operations

/-!
# Algebra maps along dense fractions

Algebra maps into a complete algebra extend along dense fractions. Let `V` be a domain over `R` and
let `ϖ ∈ R` be nonzero in `V`. Suppose that every element of `V` is congruent modulo `ϖ` to a
fraction `a / b` with `a, b ∈ R`, as in the completion of a valuation ring of the fraction field of
a quotient of `R`. An `R`-algebra map from `V` to a `ϖ`-adically complete `R`-algebra `T` exists if
the divisibility relations `b ∣ a` with `b ≠ 0` that hold in `V` hold in `T`, and the elements of
`R` not vanishing in `V` are nonzerodivisors in `T`.

The pairs `(a / b, a / b)` in `V × T` form a subalgebra, the saturation of the image of `R`. Its
projection to `V` is bijective on `ϖ`-adic completions. So the projection to `T` extends to `V`.

## Main results

* `IsAdicComplete.nonempty_algHom_of_dense_fractions`: existence of algebra maps out of a domain in
  which fractions are dense.
-/

public section

open Ideal
open scoped nonZeroDivisors

variable {R V T : Type*} [CommRing R] [CommRing V] [IsDomain V] [Algebra R V] [CommRing T]
  [Algebra R T]

variable (R V T) in
/-- The fractions `(a / b, a / b)` in `V × T` of elements `a, b ∈ R` with `b ≠ 0` in `V`. -/
private def commonFractions : Subalgebra R (V × T) :=
  (⊥ : Subalgebra R (V × T)).saturation
    ((V⁰.comap (algebraMap R V)).map (algebraMap R (V × T))) <| by
      rintro _ ⟨b, -, rfl⟩
      exact (⊥ : Subalgebra R (V × T)).algebraMap_mem b

private theorem mem_commonFractions_iff {x : V × T} : x ∈ commonFractions R V T ↔
    ∃ a b : R, algebraMap R V b ≠ 0 ∧ algebraMap R V b * x.1 = algebraMap R V a ∧
      algebraMap R T b * x.2 = algebraMap R T a := by
  simp only [commonFractions, Subalgebra.mem_saturation_iff, Submonoid.mem_map,
    Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, Algebra.mem_bot, Set.mem_range,
    smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, a, h⟩
    exact ⟨a, b, hb, congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩
  · rintro ⟨a, b, hb, h₁, h₂⟩
    exact ⟨_, ⟨b, hb, rfl⟩, a, Prod.ext h₁.symm h₂.symm⟩

/-- The projection of `commonFractions` to `V` is bijective on `ϖ`-adic completions if fractions are
dense in `V`. -/
private theorem map_fst_commonFractions_bijective {ϖ : R} (hϖ : algebraMap R V ϖ ≠ 0)
    (hreg : ∀ b : R, algebraMap R V b ≠ 0 → algebraMap R T b ∈ T⁰)
    (hdvd : ∀ a b : R, algebraMap R V b ≠ 0 → algebraMap R V b ∣ algebraMap R V a →
      algebraMap R T b ∣ algebraMap R T a)
    (hdense : ∀ z : V, ∃ a b : R, algebraMap R V b ≠ 0 ∧
      algebraMap R V (ϖ * b) ∣ z * algebraMap R V b - algebraMap R V a) :
    Function.Bijective (AdicCompletion.map (span {ϖ})
      ((AlgHom.fst R V T).comp (commonFractions R V T).val).toLinearMap) := by
  refine AdicCompletion.map_bijective_iff.2 ⟨fun y ↦ ?_, fun n x hx ↦ ?_⟩
  · -- `z` is congruent modulo `ϖ` to the fraction `z - ϖ c = a / b`
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨a, b, hb, c, hc⟩ := hdense z
    have hz : algebraMap R V b * (z - algebraMap R V ϖ * c) = algebraMap R V a := by
      rw [map_mul] at hc
      linear_combination hc
    obtain ⟨t, ht⟩ := hdvd a b hb ⟨_, hz.symm⟩
    refine ⟨⟨(_, t), mem_commonFractions_iff.2 ⟨a, b, hb, hz, ht.symm⟩⟩, ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      ← pow_one (span {ϖ}), mem_span_singleton_pow_smul_top_iff_algebraMap_pow_dvd]
    simp
  · -- if `ϖ ^ n` divides `a / b` in `V`, then `a / (ϖ ^ n b)` is a fraction
    obtain ⟨⟨z, t⟩, hzt⟩ := x
    obtain ⟨a, b, hb, hz, ht⟩ := mem_commonFractions_iff.1 hzt
    obtain ⟨w, rfl⟩ : algebraMap R V ϖ ^ n ∣ z :=
      (mem_span_singleton_pow_smul_top_iff_algebraMap_pow_dvd _ _ _).1 hx
    have hb' : algebraMap R V (b * ϖ ^ n) ≠ 0 := by
      simpa only [map_mul, map_pow] using mul_ne_zero hb (pow_ne_zero n hϖ)
    have hw : algebraMap R V (b * ϖ ^ n) * w = algebraMap R V a := by
      rw [map_mul, map_pow, mul_assoc, hz]
    obtain ⟨s, hs⟩ := hdvd a _ hb' ⟨w, hw.symm⟩
    have hts : t = algebraMap R T ϖ ^ n * s :=
      (mul_cancel_left_mem_nonZeroDivisors (hreg b hb)).1 <| by
        rw [ht, hs, map_mul, map_pow, mul_assoc]
    refine (mem_span_singleton_pow_smul_top_iff_algebraMap_pow_dvd _ _ _).2
      ⟨⟨(w, s), mem_commonFractions_iff.2 ⟨a, _, hb', hw, hs.symm⟩⟩, Subtype.ext ?_⟩
    ext <;> simp [hts]

/-- **Algebra maps into a complete algebra extend along dense fractions.** Let `V` be a domain over
`R` and `ϖ ∈ R` nonzero in `V`, such that every `z ∈ V` is congruent modulo `ϖ` to a fraction
`a / b`, in the sense that `ϖ b ∣ z b - a` for suitable `a, b ∈ R` with `b ≠ 0` in `V`. Let `T` be a
`ϖ`-adically complete `R`-algebra in which the elements of `R` not vanishing in `V` are
nonzerodivisors, and in which `b ∣ a` whenever `b ∣ a` holds in `V` with `b ≠ 0`. Then there is an
`R`-algebra map `V → T`. -/
theorem IsAdicComplete.nonempty_algHom_of_dense_fractions {ϖ : R} [IsAdicComplete (span {ϖ}) T]
    (hϖ : algebraMap R V ϖ ≠ 0)
    (hreg : ∀ b : R, algebraMap R V b ≠ 0 → algebraMap R T b ∈ T⁰)
    (hdvd : ∀ a b : R, algebraMap R V b ≠ 0 → algebraMap R V b ∣ algebraMap R V a →
      algebraMap R T b ∣ algebraMap R T a)
    (hdense : ∀ z : V, ∃ a b : R, algebraMap R V b ≠ 0 ∧
      algebraMap R V (ϖ * b) ∣ z * algebraMap R V b - algebraMap R V a) :
    Nonempty (V →ₐ[R] T) := by
  have h := AdicCompletion.bijective_algHom_comp_of_map_bijective (C := T)
    (κ := (AlgHom.fst R V T).comp (commonFractions R V T).val)
    (map_fst_commonFractions_bijective hϖ hreg hdvd hdense)
  have : Nonempty (commonFractions R V T →ₐ[R] T) :=
    ⟨(AlgHom.snd R V T).comp (commonFractions R V T).val⟩
  exact h.surjective.nonempty
