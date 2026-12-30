/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Coprimality is checked at the nonzero primes

Two elements `a`, `b` of a commutative ring `R`, with `b ≠ 0`, are coprime exactly when no nonzero
prime ideal, that is no element of `IsDedekindDomain.HeightOneSpectrum R`, contains both of them
(`IsDedekindDomain.HeightOneSpectrum.isCoprime_iff_forall_notMem_or_notMem`). For a Dedekind domain
`R` these primes are the closed points of `Spec R`, and the statement says that two functions on
`Spec R` generate the unit ideal exactly when they have no common zero at a closed point. Only the
maximal ideals containing `b` are needed, and these are nonzero, so no Dedekind hypothesis is
used. This is how a global condition on a pair of polynomials, such as the
coprimality of the invariants `c₄` and `Δ` of a Weierstrass equation over `k[t]`, is read as a
condition on the reduction at every closed point.

The hypothesis `b ≠ 0` cannot be dropped: in a field there are no height-one primes, but `0` and
`0` are not coprime.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R]

/-- **Coprimality at the nonzero primes.** In a commutative ring, an element `a` and a nonzero
element `b` are coprime exactly when no nonzero prime ideal contains both of them. For a Dedekind
domain these are the height-one primes. -/
theorem isCoprime_iff_forall_notMem_or_notMem {a b : R} (hb : b ≠ 0) :
    IsCoprime a b ↔ ∀ v : HeightOneSpectrum R, a ∉ v.asIdeal ∨ b ∉ v.asIdeal := by
  refine ⟨fun h v ↦ (em (a ∈ v.asIdeal)).symm.imp id
    fun ha ↦ Ideal.IsPrime.notMem_of_isCoprime_of_mem h ha, fun h ↦ ?_⟩
  by_contra hab
  -- the proper ideal `(a, b)` lies in a maximal ideal, which is nonzero as it contains `b`
  have hne : Ideal.span {a, b} ≠ ⊤ := fun htop ↦ hab <| by
    rw [IsCoprime, ← Ideal.mem_span_pair, htop]
    exact Submodule.mem_top
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hbM : b ∈ M := hle (Ideal.subset_span (by simp))
  have hM0 : M ≠ ⊥ := fun h0 ↦ hb (by simpa [h0] using hbM)
  rcases h ⟨M, hM.isPrime, hM0⟩ with ha | hb'
  · exact ha (hle (Ideal.subset_span (by simp)))
  · exact hb' hbM

end IsDedekindDomain.HeightOneSpectrum
