/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.RingTheory.Perfectoid.Away
public import TauCeti.RingTheory.Perfectoid.Plus
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RingTheory.AdicCompletion.Frobenius
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Ideal.Quotient.MonoidAlgebra

/-!
# Perfected Tate algebras are perfectoid

Let `R` be a perfectoid Tate ring, `R⁺` a ring of integral elements of `R`, and `ϖ ∈ R⁺` a
pseudouniformiser of `R` with `ϖ ^ p ∣ p` in `R⁺`. Let `M` be an additive commutative monoid on
which multiplication by `p` is bijective, and let `A₀` be the `ϖ`-adic completion of the monoid
algebra `R⁺[M]`. Then `A₀[1/ϖ]`, with the topology whose neighbourhoods of zero have basis
`ϖⁿ A₀`, is a perfectoid Tate ring.

For `R⁺ = R°` and `M` the finitely supported functions from a set `Σ` to `ℤ[1/p]_{≥0}`, the ring
`A₀[1/ϖ]` is the perfected Tate algebra `R⟨T_s^{1/p^∞} : s ∈ Σ⟩`. For functions with values in
`ℤ[1/p]` it is the Laurent variant `R⟨T_s^{±1/p^∞} : s ∈ Σ⟩`. The set `Σ` can be infinite.

## Main results

* `TauCeti.Huber.IsRingOfIntegralElements.isPerfectoidTateRing_addMonoidAlgebra`: under the
  hypotheses above, `A₀[1/ϖ]` is a perfectoid Tate ring.
* `TauCeti.Huber.IsRingOfIntegralElements.isPerfectoidTateRing_addMonoidAlgebra_finsupp`: the case
  `M = Σ →₀ N`, for an additive commutative monoid `N` on which multiplication by `p` is bijective.

## References

* P. Scholze, *Perfectoid spaces*, Proposition 5.20.
* P. Scholze, *Étale cohomology of diamonds*, Example 3.4.
-/

public section

open Filter Ideal Topology TauCeti.Perfectoid
open scoped nonZeroDivisors

namespace TauCeti.Huber.IsRingOfIntegralElements

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [UniformSpace R]
  [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
  [IsPerfectoidTateRing p R] {Rplus : Subring R} {ϖ : Rplus}

/-- **Perfected monoid algebras over a perfectoid Tate ring.** Let `R⁺` be a ring of integral
elements of a perfectoid Tate ring `R`, let `ϖ ∈ R⁺` be a pseudouniformiser of `R` with
`ϖ ^ p ∣ p` in `R⁺`, and let `M` be an additive commutative monoid on which multiplication by `p`
is bijective. Let `A₀` be the `ϖ`-adic completion of `R⁺[M]`. Then `A = A₀[1/ϖ]`, with the
topology whose neighbourhoods of zero have basis `ϖⁿ A₀`, is a perfectoid Tate ring. -/
theorem isPerfectoidTateRing_addMonoidAlgebra (hplus : IsRingOfIntegralElements Rplus)
    (hϖ : IsPseudoUniformizer (ϖ : R)) (hdvd : ϖ ^ p ∣ (p : Rplus))
    {M : Type*} [AddCommMonoid M] (hM : Function.Bijective fun m : M ↦ p • m)
    {π : AddMonoidAlgebra Rplus M} (hπ : algebraMap Rplus (AddMonoidAlgebra Rplus M) ϖ = π)
    {A : Type*} [CommRing A] [Algebra (AdicCompletion (span {π}) (AddMonoidAlgebra Rplus M)) A]
    [IsLocalization.Away
      (algebraMap _ (AdicCompletion (span {π}) (AddMonoidAlgebra Rplus M)) π) A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    (h : (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦
      (awayNhd (algebraMap _ (AdicCompletion (span {π}) (AddMonoidAlgebra Rplus M)) π) A n :
        Set A)) :
    ∃ (_ : IsTateRing A) (_ : CompleteSpace A) (_ : T2Space A), IsPerfectoidTateRing p A := by
  have hreg : π ∈ (AddMonoidAlgebra Rplus M)⁰ := by
    have hϖ' : ϖ ∈ Rplus⁰ := mem_nonZeroDivisors_of_injective (f := Rplus.subtype)
      Rplus.subtype_injective hϖ.isUnit.mem_nonZeroDivisors
    rw [← isRegular_iff_mem_nonZeroDivisors] at hϖ' ⊢
    simpa [← hπ] using hϖ'
  have hdvd₁ : π ^ p ∣ (p : AddMonoidAlgebra Rplus M) := by
    simpa [← hπ] using map_dvd (algebraMap Rplus (AddMonoidAlgebra Rplus M)) hdvd
  have hbij₁ : Function.Bijective (frobeniusModPow p hdvd₁) := by
    subst hπ
    have hbij := hplus.bijective_frobeniusModPow hϖ hdvd
    exact ⟨AddMonoidAlgebra.frobeniusModPow_injective hbij.1 hM.1 hdvd₁,
      AddMonoidAlgebra.frobeniusModPow_surjective hbij.2 hM.2 hdvd₁⟩
  let f := algebraMap (AddMonoidAlgebra Rplus M)
    (AdicCompletion (span {π}) (AddMonoidAlgebra Rplus M))
  have hdvd₂ : f π ^ p ∣ (p : AdicCompletion (span {π}) (AddMonoidAlgebra Rplus M)) := by
    simpa using map_dvd f hdvd₁
  have : IsAdicComplete (span {f π}) (AdicCompletion (span {π}) (AddMonoidAlgebra Rplus M)) := by
    simpa [map_span] using
      AdicCompletion.isAdicComplete_self (span {π}) (Submodule.fg_span_singleton π)
  have hreg₂ : f π ∈ (AdicCompletion (span {π}) (AddMonoidAlgebra Rplus M))⁰ :=
    isRegular_iff_mem_nonZeroDivisors.mp (isRegular_iff_mem_nonZeroDivisors.mpr hreg).adicCompletion
  exact ⟨isTateRing_of_hasBasis h, completeSpace_of_hasBasis h hreg₂, t2Space_of_hasBasis h hreg₂,
    isPerfectoidTateRing_of_bijective_frobeniusModPow h hreg₂
      ((frobeniusModPow_adicCompletion_bijective_iff hdvd₁ hdvd₂).mpr hbij₁)⟩

/-- **Perfected Tate algebras are perfectoid.** Let `R⁺` be a ring of integral elements of a
perfectoid Tate ring `R`, let `ϖ ∈ R⁺` be a pseudouniformiser of `R` with `ϖ ^ p ∣ p` in `R⁺`, and
let `N` be an additive commutative monoid on which multiplication by `p` is bijective. Let `A₀` be
the `ϖ`-adic completion of the monoid algebra over `R⁺` of the finitely supported functions
`Σ → N`, for a set `Σ` which can be infinite. Then `A = A₀[1/ϖ]`, with the topology whose
neighbourhoods of zero have basis `ϖⁿ A₀`, is a perfectoid Tate ring. -/
theorem isPerfectoidTateRing_addMonoidAlgebra_finsupp (hplus : IsRingOfIntegralElements Rplus)
    (hϖ : IsPseudoUniformizer (ϖ : R)) (hdvd : ϖ ^ p ∣ (p : Rplus))
    {S N : Type*} [AddCommMonoid N] (hN : Function.Bijective fun a : N ↦ p • a)
    {π : AddMonoidAlgebra Rplus (S →₀ N)}
    (hπ : algebraMap Rplus (AddMonoidAlgebra Rplus (S →₀ N)) ϖ = π)
    {A : Type*} [CommRing A]
    [Algebra (AdicCompletion (span {π}) (AddMonoidAlgebra Rplus (S →₀ N))) A]
    [IsLocalization.Away
      (algebraMap _ (AdicCompletion (span {π}) (AddMonoidAlgebra Rplus (S →₀ N))) π) A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    (h : (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦
      (awayNhd (algebraMap _ (AdicCompletion (span {π}) (AddMonoidAlgebra Rplus (S →₀ N))) π) A n :
        Set A)) :
    ∃ (_ : IsTateRing A) (_ : CompleteSpace A) (_ : T2Space A), IsPerfectoidTateRing p A := by
  refine hplus.isPerfectoidTateRing_addMonoidAlgebra hϖ hdvd ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩ hπ h
  · exact Finsupp.ext fun s ↦ hN.1 (by simpa using DFunLike.congr_fun hxy s)
  · obtain ⟨g, hg⟩ := hN.2.hasRightInverse
    have hg0 : g 0 = 0 := hN.1 (by simpa using hg 0)
    exact ⟨x.mapRange g hg0, Finsupp.ext fun s ↦ by simpa using hg (x s)⟩

end TauCeti.Huber.IsRingOfIntegralElements
