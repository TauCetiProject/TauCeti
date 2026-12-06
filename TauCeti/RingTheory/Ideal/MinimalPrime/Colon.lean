/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon

/-!
# Minimal primes as annihilator ideals in reduced Noetherian rings

* `Ideal.exists_minimalPrime_residueField_colon`: below any prime ideal `P` of a reduced Noetherian
  ring `A` lies a minimal prime `q = (0 : γ)` whose residue map `A →+* q.ResidueField` kills
  `{x | x * γ = 0}` and does not vanish at `γ`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026
  Anthropic, PBC), file `src/Lib/Cohomology/PointClass/LinearIndependence.lean`
  (`exists_residueField_algHom_ker_le`).
-/

public section

namespace Ideal

/-- Below any prime ideal `P` of a reduced Noetherian ring `A` lies a minimal prime `q` equal to
the annihilator `(⊥ : Ideal A).colon {γ}` of some `γ : A`, whose residue map
`algebraMap A q.ResidueField` kills `{x | x * γ = 0}` and does not vanish at `γ`. -/
theorem exists_minimalPrime_residueField_colon {A : Type*} [CommRing A] [IsNoetherianRing A]
    [IsReduced A] (P : Ideal A) [P.IsPrime] :
    ∃ (q : Ideal A) (hq : q ∈ minimalPrimes A) (γ : A),
      have : q.IsPrime := hq.isPrime
      q ≤ P ∧ q = (⊥ : Ideal A).colon {γ} ∧
      (∀ x : A, algebraMap A q.ResidueField x = 0 ↔ x * γ = 0) ∧
      algebraMap A q.ResidueField γ ≠ 0 := by
  have hbot : (⊥ : Ideal A).colon {1} = ⊥ := by
    ext x; simp [Submodule.mem_colon_singleton]
  obtain ⟨q, hq, hqP⟩ : ∃ q ∈ ((⊥ : Ideal A).colon {1}).minimalPrimes, q ≤ P :=
    Ideal.exists_minimalPrimes_le (by rw [hbot]; exact bot_le)
  have hq_min : q ∈ minimalPrimes A := by rwa [hbot] at hq
  have : q.IsPrime := hq_min.isPrime
  obtain ⟨γ, hγ⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes hq
  have hiff (x : A) : algebraMap A q.ResidueField x = 0 ↔ x * γ = 0 := by
    have hq_ker : algebraMap A q.ResidueField x = 0 ↔ x ∈ q := by
      rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
    exact hq_ker.trans (by
      simpa [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_bot] using Ideal.ext_iff.mp hγ x)
  refine ⟨q, hq_min, γ, hqP, hγ, hiff, fun hγ0 ↦ ?_⟩
  have hsq : γ ^ 2 = 0 := by simpa [sq] using (hiff γ).mp hγ0
  exact one_ne_zero (α := q.ResidueField)
    (by simpa [map_one] using (hiff 1).mpr (by simpa [one_mul] using IsReduced.eq_zero γ ⟨2, hsq⟩))

end Ideal
