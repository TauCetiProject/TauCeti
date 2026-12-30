/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Invariant.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Invariant.Basic

/-!
# Traces and inertia groups

Let a finite group `G` act on a commutative ring `B`. The trace of `b : B` is `∑ g, g • b`. By the
independence of characters, a prime ideal of `B` with trivial inertia group does not contain all
traces. If `R` is the ring of invariants of `B`, then the traces form an ideal of `R`. So if the
inertia groups of all primes of `B` not containing `r : R` are trivial, then some power of `r` is a
trace.

## Main results

* `Ideal.exists_sum_smul_notMem_of_inertia_eq_bot`: a prime ideal with trivial inertia group does
  not contain all traces.
* `TauCeti.Algebra.IsInvariant.exists_sum_smul_eq_algebraMap_pow`: some power of `r` is a trace, if
  the primes not containing `r` have trivial inertia groups.
-/

public section

variable {G R B : Type*} [Group G] [CommRing R] [CommRing B] [Algebra R B] [MulSemiringAction G B]

/-- If a prime ideal has trivial inertia group in a finite group `G`, then it does not contain all
traces `∑ g, g • b`: modulo the ideal, the elements of `G` induce distinct homomorphisms, and these
are linearly independent. -/
theorem Ideal.exists_sum_smul_notMem_of_inertia_eq_bot [Fintype G] (Q : Ideal B) [Q.IsPrime]
    (hQ : Q.inertia G = ⊥) : ∃ b : B, ∑ g : G, g • b ∉ Q := by
  by_contra! h
  let φ (g : G) : B →* B ⧸ Q := (Ideal.Quotient.mk Q).comp (MulSemiringAction.toRingHom G B g)
  have hφ : Function.Injective φ := fun g h hgh ↦ by
    rw [← mul_inv_eq_one, ← Subgroup.mem_bot, ← hQ, Ideal.mem_inertia]
    intro b
    simpa [φ, Ideal.Quotient.eq, mul_smul] using DFunLike.congr_fun hgh (h⁻¹ • b)
  have hli := (linearIndependent_monoidHom B (B ⧸ Q)).comp φ hφ
  exact one_ne_zero <| Fintype.linearIndependent_iff.mp hli 1 (funext fun b ↦ by
    simpa [φ, ← map_sum] using Ideal.Quotient.eq_zero_iff_mem.mpr (h b)) 1

variable [SMulCommClass G R B] [Algebra.IsInvariant R B G]

/-- Let a finite group `G` act on `B` with ring of invariants `R ⊆ B`. If every prime ideal of `B`
not containing `r : R` has trivial inertia group, then some power of `r` is a trace. -/
theorem TauCeti.Algebra.IsInvariant.exists_sum_smul_eq_algebraMap_pow [Fintype G]
    [FaithfulSMul R B] {r : R}
    (h : ∀ (Q : Ideal B) [Q.IsPrime], algebraMap R B r ∉ Q → Q.inertia G = ⊥) :
    ∃ (n : ℕ) (b : B), ∑ g : G, g • b = algebraMap R B (r ^ n) := by
  let t := TauCeti.MulSemiringAction.traceCoord (R := R) G (1 : B)
  have ht (b : B) : algebraMap R B (t b) = ∑ g : G, g • b := by
    simp [t, TauCeti.MulSemiringAction.algebraMap_traceCoord]
  -- the traces form an ideal of `R`, so it suffices that every prime containing them contains `r`
  suffices r ∈ Ideal.radical (LinearMap.range t) by
    obtain ⟨n, b, hb⟩ := this
    exact ⟨n, b, by rw [← ht, hb]⟩
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro p ⟨hp, _⟩
  have := Algebra.IsInvariant.isIntegral R B G
  obtain ⟨⟨Q, _, _⟩⟩ := p.nonempty_primesOver (S := B)
  by_contra hr
  obtain ⟨b, hb⟩ := Q.exists_sum_smul_notMem_of_inertia_eq_bot (G := G)
    (h Q (by rwa [← Ideal.mem_of_liesOver Q p r]))
  rw [← ht, ← Ideal.mem_of_liesOver Q p] at hb
  exact hb (hp ⟨b, rfl⟩)
