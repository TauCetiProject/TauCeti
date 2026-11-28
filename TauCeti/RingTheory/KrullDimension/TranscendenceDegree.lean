/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.KrullDimension.FiniteType
public import Mathlib.SetTheory.Cardinal.ENat

/-!
# An upper bound for Krull dimension by transcendence degree

For an arbitrary commutative algebra over a field, a finite chain of prime ideals retains
its length upon contraction to some finitely generated subalgebra. The dimension estimate
for finitely generated algebras then bounds the original chain length by transcendence degree.
-/

public section

open Algebra Cardinal Order

namespace TauCeti

/-- Contract a finite chain of primes to a finitely generated subalgebra without losing length,
by adjoining one element distinguishing each pair of successive primes. -/
private theorem exists_finiteType_subalgebra_chain (k : Type*) [CommSemiring k]
    {A : Type*} [CommSemiring A] [Algebra k A] (p : LTSeries (PrimeSpectrum A)) :
    ∃ B : Subalgebra k A, Algebra.FiniteType k B ∧
      ∃ q : LTSeries (PrimeSpectrum B), q.length = p.length := by
  choose x hmem hnot using fun i : Fin p.length ↦ IsConcreteLE.exists_of_lt
    ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr (p.step i))
  let B := Algebra.adjoin k (Set.range x)
  have hB (i : Fin p.length) : x i ∈ B := Algebra.subset_adjoin (Set.mem_range_self i)
  let q : LTSeries (PrimeSpectrum B) :=
    { length := p.length
      toFun i := PrimeSpectrum.comap B.val.toRingHom (p i)
      step i := by
        apply (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp
        refine lt_iff_le_not_ge.mpr ⟨Ideal.comap_mono (p.step i).le, ?_⟩
        intro h
        exact hnot i (h (show (⟨x i, hB i⟩ : B) ∈
          Ideal.comap B.val.toRingHom (p i.succ).asIdeal from hmem i)) }
  exact ⟨B, Algebra.FiniteType.adjoin_of_finite (Set.finite_range x), q, rfl⟩

/-- The Krull dimension of every commutative algebra over a field is at most its transcendence
degree. Infinite transcendence degree is represented by infinity in the extended naturals. -/
theorem ringKrullDim_le_toENat_trdeg (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    ringKrullDim A ≤ ((Algebra.trdeg k A).toENat : WithBot ℕ∞) := by
  change (⨆ p : LTSeries (PrimeSpectrum A), (p.length : WithBot ℕ∞)) ≤ _
  refine iSup_le fun p ↦ ?_
  obtain ⟨B, hB, q, hq⟩ := exists_finiteType_subalgebra_chain k p
  have hdim : (p.length : WithBot ℕ∞) ≤ ringKrullDim B := hq ▸ q.length_le_krullDim
  obtain ⟨y, -, hy⟩ := TauCeti.exists_algebraicIndependent_of_le_ringKrullDim k
    (Algebra.adjoin_univ k B) hdim
  have hi := (hy.map' (f := B.val) Subtype.val_injective).lift_cardinalMk_le_trdeg
  apply WithBot.coe_le_coe.mpr
  apply Cardinal.natCast_le_toENat.mpr
  simpa using hi

end TauCeti
