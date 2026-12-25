/-
Copyright (c) 2026 The Tau Ceti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Tilt
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.ContinuousMap

/-!
# Continuous functions with values in an integral perfectoid ring

Let `R` be an integral perfectoid ring which is `π`-adically complete and carries the `π`-adic
topology, where `π` is a nonzerodivisor with `π ^ p ∣ p`. For every topological space `X`, the ring
`C(X, R)` is integral perfectoid.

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
  have := ContinuousMap.isAdicComplete_span_C_of_isAdic (X := X) hR
  have hreg : (ContinuousMap.C π : C(X, R)) ∈ C(X, R)⁰ :=
    mem_nonZeroDivisors_iff_right.2 fun f hf ↦ by
      ext x
      exact mem_nonZeroDivisors_iff_right.1 hπ _ (by simpa using DFunLike.congr_fun hf x)
  refine .of_bijective_frobeniusModPow (hdvd := hC) hreg
    ⟨(frobeniusModPow_injective_iff hC).2 fun f hf ↦ ?_,
      (frobeniusModPow_surjective_iff hC).2 fun f ↦ ?_⟩
  · rw [ContinuousMap.C_dvd_iff_of_isAdicComplete hR]
    intro x
    rw [ContinuousMap.C_pow_dvd_iff_of_isAdicComplete hR] at hf
    exact (frobeniusModPow_injective_iff h).1
      (IsIntegralPerfectoid.frobeniusModPow_injective h) (f x) (by simpa using hf x)
  · -- Take roots of a locally constant approximation of `f` modulo `π ^ p`.
    choose root hroot using (frobeniusModPow_surjective_iff h).1
      (IsIntegralPerfectoid.frobeniusModPow_surjective h)
    obtain ⟨l, hl⟩ := ContinuousMap.exists_locallyConstant_C_pow_dvd_sub hR p f
    refine ⟨(l.map root).toContinuousMap,
      (ContinuousMap.C_pow_dvd_iff_of_isAdicComplete hR).2 fun x ↦ ?_⟩
    have hx : π ^ p ∣ f x - l x := by
      simpa using (ContinuousMap.C_pow_dvd_iff_of_isAdicComplete hR).1 hl x
    simpa using dvd_add hx (hroot (l x))

end TauCeti.Perfectoid
