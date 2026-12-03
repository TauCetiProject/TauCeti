/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Contraction of finite chains of prime ideals

A finite strictly increasing chain of prime ideals remains strictly increasing after contraction
to a suitable finitely generated subalgebra. Adjoin one element distinguishing each adjacent pair.
-/

public section

namespace PrimeSpectrum

/-- A finite prime chain contracts, term by term, to a strictly increasing chain in a finitely
generated subalgebra. Its terms are contractions along the same subalgebra inclusion. -/
theorem exists_finiteType_subalgebra_strictMono_comap (k : Type*) [CommSemiring k]
    {A : Type*} [CommSemiring A] [Algebra k A] (p : LTSeries (PrimeSpectrum A)) :
    ∃ B : Subalgebra k A, Algebra.FiniteType k B ∧
      StrictMono (fun i ↦ PrimeSpectrum.comap B.val.toRingHom (p i)) := by
  choose x hmem hnot using fun i : Fin p.length ↦ IsConcreteLE.exists_of_lt
    ((asIdeal_lt_asIdeal _ _).mpr (p.step i))
  let B := Algebra.adjoin k (Set.range x)
  have hB (i : Fin p.length) : x i ∈ B := Algebra.subset_adjoin (Set.mem_range_self i)
  refine ⟨B, Algebra.FiniteType.adjoin_of_finite (Set.finite_range x),
    Fin.strictMono_iff_lt_succ.mpr ?_⟩
  intro i
  apply (asIdeal_lt_asIdeal _ _).mp
  refine lt_iff_le_not_ge.mpr ⟨Ideal.comap_mono (p.step i).le, ?_⟩
  intro h
  have hx : (⟨x i, hB i⟩ : B) ∈ Ideal.comap B.val.toRingHom (p i.succ).asIdeal :=
    Ideal.mem_comap.mpr (hmem i)
  exact hnot i (h hx)

end PrimeSpectrum
