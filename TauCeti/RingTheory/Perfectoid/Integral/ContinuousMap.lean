/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Tilt
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.ContinuousMap
import Mathlib.Topology.ContinuousMap.LocallyConstant
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.LocallyConstant
import TauCeti.Topology.ContinuousMap.Algebra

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
  have hreg : (ContinuousMap.C π : C(X, R)) ∈ C(X, R)⁰ := by
    have hconst : (ContinuousMap.C π : C(X, R)) = .const X π := by ext; simp
    rw [hconst]
    exact ContinuousMap.mem_nonZeroDivisors_of_forall fun _ ↦ hπ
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
    obtain ⟨l, hl⟩ := hR.exists_locallyConstant_forall_sub_mem p f
    refine ⟨(l.map root).toContinuousMap,
      (ContinuousMap.C_pow_dvd_iff_of_isAdicComplete hR).2 fun x ↦ ?_⟩
    have hx : π ^ p ∣ f x - l x := by
      simpa only [span_singleton_pow, mem_span_singleton] using hl x
    simpa using dvd_add hx (hroot (l x))

end TauCeti.Perfectoid
