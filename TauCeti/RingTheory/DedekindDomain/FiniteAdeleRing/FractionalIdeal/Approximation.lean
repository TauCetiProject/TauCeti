/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal

/-!
# Approximation modulo the adelic extension of a fractional ideal

Let `R` be a Dedekind domain with fraction field `K`. For an invertible fractional ideal `I`, the
module `I Ô` is open in the finite adele ring `𝔸_f`, and `K` is dense in `𝔸_f`. So every finite
adele `a` differs from some `x ∈ K` by an element of `I Ô`: in other words `K + I Ô = 𝔸_f`. For
`I = R` this is `IsDedekindDomain.FiniteAdeleRing.exists_sub_algebraMap_mem_integralAdeles`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.exists_sub_algebraMap_mem_finiteAdelicIdeal`: `K + I Ô = 𝔸_f`.

## References

* This file is based on https://github.com/TauCetiProject/TauCeti/pull/47174 by Dharmavati213.
-/

public section

open IsDedekindDomain
open scoped nonZeroDivisors

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Approximation modulo an adelic ideal**: `K + I Ô` is the whole finite adele ring, that is,
every finite adele differs from the diagonal image of some `x ∈ K` by an element of `I Ô`. -/
theorem exists_sub_algebraMap_mem_finiteAdelicIdeal (I : (FractionalIdeal R⁰ K)ˣ)
    (a : 𝔸ᶠ[R, K]) : ∃ x : K, a - algebraMap K 𝔸ᶠ[R, K] x ∈ finiteAdelicIdeal I := by
  have hopen : IsOpen ((fun y : 𝔸ᶠ[R, K] ↦ a - y) ⁻¹' (finiteAdelicIdeal I : Set 𝔸ᶠ[R, K])) :=
    (isOpen_finiteAdelicIdeal I).preimage (continuous_const.sub continuous_id)
  have ha : a ∈ (fun y : 𝔸ᶠ[R, K] ↦ a - y) ⁻¹' (finiteAdelicIdeal I : Set 𝔸ᶠ[R, K]) := by
    rw [Set.mem_preimage, sub_self, SetLike.mem_coe]
    exact zero_mem _
  exact (denseRange_algebraMap R K).exists_mem_open hopen ⟨a, ha⟩

end IsDedekindDomain.FiniteAdeleRing
