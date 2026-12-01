/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.RingTheory.Support.Submodule

/-!
# The primes at which two lattices differ

For finitely generated submodules `P` and `Q` over a Dedekind domain, the primes at which their
completed lattices differ are exactly the prime divisors of `(Q : P) ∩ (P : Q)`. When the two
submodules have the same generic span, clearing denominators makes this a nonzero ideal. In
particular, local indices of a pair of full lattices can have nonzero contributions only at
this finite set, although a signed index may vanish even where the lattices differ.
-/

public section

open IsDedekindDomain

namespace Submodule

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {M : Type*} [AddCommGroup M] [Module R M]
  {P Q : Submodule R M}

/-- The completion of a finitely generated submodule `P` at `v` lies in the completion of `Q`
exactly when the colon ideal `Q : P` contains an element outside `v`. -/
theorem baseChange_adicCompletionIntegers_le_iff_colon (hP : P.FG) (v : HeightOneSpectrum R) :
    P.baseChange (v.adicCompletionIntegers K) ≤ Q.baseChange (v.adicCompletionIntegers K) ↔
      ¬ Q.colon (P : Set M) ≤ v.asIdeal := by
  let A := v.adicCompletionIntegers K
  rw [baseChange_le_iff_map_colon_eq_top hP]
  constructor
  · intro h hle
    have hmap : (Q.colon (P : Set M)).map (algebraMap R A) ≤ IsLocalRing.maximalIdeal A :=
      Ideal.map_le_iff_le_comap.mpr (hle.trans_eq v.under_maximalIdeal_adicCompletionIntegers.symm)
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_le_iff.mp (h ▸ hmap))
  · intro h
    by_contra hproper
    have hle := IsLocalRing.le_maximalIdeal hproper
    apply h
    rw [← v.under_maximalIdeal_adicCompletionIntegers (K := K)]
    exact Ideal.map_le_iff_le_comap.mp hle

/-- Two finitely generated submodules agree at `v` exactly when `v` does not contain the
intersection of their two colon ideals. Equivalently, one scalar outside `v` carries each
submodule into the other. -/
theorem baseChange_adicCompletionIntegers_eq_iff_colon (hP : P.FG) (hQ : Q.FG)
    (v : HeightOneSpectrum R) :
    P.baseChange (v.adicCompletionIntegers K) = Q.baseChange (v.adicCompletionIntegers K) ↔
      ¬ Q.colon (P : Set M) ⊓ P.colon (Q : Set M) ≤ v.asIdeal := by
  rw [le_antisymm_iff, baseChange_adicCompletionIntegers_le_iff_colon hP,
    baseChange_adicCompletionIntegers_le_iff_colon hQ, v.isPrime.inf_le, not_or]

variable [Module K M] [IsScalarTower R K M]

/-- For two lattices with the same generic span, the disagreement set of their completions is
finite. Fullness in the ambient module is not needed. -/
theorem finite_setOf_baseChange_adicCompletionIntegers_ne (hP : P.FG) (hQ : Q.FG)
    (hspan : span K (P : Set M) = span K (Q : Set M)) :
    {v : HeightOneSpectrum R |
      P.baseChange (v.adicCompletionIntegers K) ≠
        Q.baseChange (v.adicCompletionIntegers K)}.Finite := by
  obtain ⟨r, hr, hrP⟩ := hP.exists_smul_mem_of_le_span (F := K) (nonZeroDivisors R)
    (M := Q) (hspan ▸ subset_span)
  obtain ⟨s, hs, hsQ⟩ := hQ.exists_smul_mem_of_le_span (F := K) (nonZeroDivisors R)
    (M := P) (hspan.symm ▸ subset_span)
  have hr₀ := mem_nonZeroDivisors_iff_ne_zero.mp hr
  have hs₀ := mem_nonZeroDivisors_iff_ne_zero.mp hs
  have hrmem : r ∈ Q.colon (P : Set M) := mem_colon.mpr hrP
  have hsmem : s ∈ P.colon (Q : Set M) := mem_colon.mpr hsQ
  have hrs : r * s ∈ Q.colon (P : Set M) ⊓ P.colon (Q : Set M) :=
    ⟨Ideal.mul_mem_right _ _ hrmem, Ideal.mul_mem_left _ _ hsmem⟩
  have hn : Q.colon (P : Set M) ⊓ P.colon (Q : Set M) ≠ ⊥ :=
    fun h ↦ (mul_ne_zero hr₀ hs₀) (by simpa only [h, Ideal.mem_bot] using hrs)
  refine (Ideal.finite_factors hn).subset fun v hv ↦ Ideal.dvd_iff_le.mpr ?_
  exact not_not.mp (mt (baseChange_adicCompletionIntegers_eq_iff_colon hP hQ v).mpr hv)

end Submodule
