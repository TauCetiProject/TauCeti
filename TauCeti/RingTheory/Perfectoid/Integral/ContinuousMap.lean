/-
Copyright (c) 2026 The Tau Ceti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Tilt
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.ContinuousMap

/-!
# Continuous functions with values in an integral perfectoid ring

Let `R` be an integral perfectoid ring with the `π`-adic topology, where `π` is a nonzerodivisor
with `π ^ p ∣ p`. For every topological space `X`, the ring `C(X, R)` is integral perfectoid.

This gives integral perfectoid rings of functions on an arbitrary space, such as the rings of
continuous functions on powers of a Galois group. Rings with `π`-torsion are not covered.

## Main results

* `TauCeti.Perfectoid.isIntegralPerfectoid_continuousMap`: `C(X, R)` is integral perfectoid.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Lemma 3.10.
-/

public section

open Ideal
open scoped nonZeroDivisors

namespace TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {X R : Type*} [TopologicalSpace X] [CommRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [IsIntegralPerfectoid p R] {π : R}

/-- **Continuous functions with integral perfectoid values.** If the integral perfectoid ring `R`
has the `π`-adic topology and is `π`-adically complete, where `π` is a nonzerodivisor with
`π ^ p ∣ p`, then `C(X, R)` is integral perfectoid. -/
theorem isIntegralPerfectoid_continuousMap [IsAdicComplete (span {π}) R]
    (hR : IsAdic (span {π})) (h : π ^ p ∣ (p : R)) (hπ : π ∈ R⁰) :
    IsIntegralPerfectoid p C(X, R) := by
  have hC : ContinuousMap.C π ^ p ∣ (p : C(X, R)) := by
    simpa only [map_pow, map_natCast] using
      map_dvd (ContinuousMap.C : R →+* C(X, R)) h
  have := ContinuousMap.isAdicComplete_span_C_of_isAdic (X := X) hR hπ
  have hreg : (ContinuousMap.C π : C(X, R)) ∈ C(X, R)⁰ :=
    mem_nonZeroDivisors_iff_right.2 fun f hf ↦ by
      ext x
      exact mem_nonZeroDivisors_iff_right.1 hπ _ (by simpa using DFunLike.congr_fun hf x)
  refine .of_bijective_frobeniusModPow (hdvd := hC) hreg
    ⟨(frobeniusModPow_injective_iff hC).2 fun f hf ↦ ?_,
      (frobeniusModPow_surjective_iff hC).2 fun f ↦ ?_⟩
  · rw [← pow_one (ContinuousMap.C π : C(X, R)),
      ContinuousMap.C_pow_dvd_iff_of_isAdic hR hπ]
    intro x
    rw [ContinuousMap.C_pow_dvd_iff_of_isAdic hR hπ] at hf
    rw [pow_one]
    exact (frobeniusModPow_injective_iff h).1
      (IsIntegralPerfectoid.frobeniusModPow_injective h) (f x) (by simpa using hf x)
  · -- Choose a root which only depends on the class modulo the open ideal `(π ^ p)`.
    choose root hroot using (frobeniusModPow_surjective_iff h).1
      (IsIntegralPerfectoid.frobeniusModPow_surjective h)
    let g : R → R := fun r ↦ root (Ideal.Quotient.mk (span {π ^ p}) r).out
    have hopen : IsOpen (span {π ^ p} : Set R) := by
      simpa only [span_singleton_pow] using (isAdic_iff.1 hR).1 p
    have hg : IsLocallyConstant g := (Ideal.isLocallyConstant_quotientMk_out hopen).comp root
    refine ⟨(⟨g, hg.continuous⟩ : C(R, R)).comp f,
      (ContinuousMap.C_pow_dvd_iff_of_isAdic hR hπ).2 fun x ↦ ?_⟩
    have hout : π ^ p ∣ f x - (Ideal.Quotient.mk (span {π ^ p}) (f x)).out :=
      mem_span_singleton.1 <| Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out _).symm
    simpa [g] using dvd_add hout (hroot (Ideal.Quotient.mk (span {π ^ p}) (f x)).out)

end TauCeti.Perfectoid
