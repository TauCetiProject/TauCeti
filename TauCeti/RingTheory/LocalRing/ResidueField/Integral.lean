/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite

/-!
# Detecting a local integral algebra on the reduced closed fibre

Let `B` be integral over a local ring `R` with maximal ideal `m`. Every maximal ideal of `B`
contains `mB`, so `B` is local exactly when the radical of `mB` is maximal. In that case the
reduced closed fibre is the residue field of `B`.

For nonzero `B`, locality and triviality of the residue extension can thus be tested on any
set of algebra generators. Each generator must differ from a scalar by an element nilpotent
modulo `mB`. In particular this applies when adjoining a submodule `N` with `N * N ≤ m • N`,
as each element of `N` then has square zero on the closed fibre.

The generator criterion generalizes the local algebra step of the tame symbol construction
in the GromovWitten contributors' `GromovWitten/Algebra/TameGluing.lean`,
`exists_glued_subalgebra_core`, lines 490–576 at revision
`f27f369076556f42df6f09bb02cdd802fc0bfa2f` (Apache 2.0).
-/

public section

open IsLocalRing

namespace TauCeti

variable {R B : Type*} [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B]
  [Algebra.IsIntegral R B]

/-- An integral algebra over a local ring is local exactly when the radical of the
extended maximal ideal is maximal. -/
theorem isLocalRing_iff_isMaximal_radical_map_maximalIdeal :
    IsLocalRing B ↔ ((maximalIdeal R).map (algebraMap R B)).radical.IsMaximal := by
  constructor
  · intro h
    rw [radical_map_maximalIdeal_of_isIntegral]
    exact maximalIdeal.isMaximal B
  · intro h
    refine .of_unique_max_ideal ⟨_, h, fun P hP ↦ (h.eq_of_le hP.ne_top ?_).symm⟩
    exact hP.isPrime.radical_le_iff.mpr (IsLocalRing.map_maximalIdeal_le_of_isMaximal hP)

/-- A nonzero integral algebra over a local ring is local with trivial residue extension
if and only if every algebra generator comes from the base on the reduced closed fibre. -/
theorem exists_isLocalRing_surjective_residueField_iff_of_adjoin_eq_top [Nontrivial B]
    {s : Set B} (hs : Algebra.adjoin R s = ⊤) :
    (∃ _ : IsLocalRing B, Function.Surjective (algebraMap R (ResidueField B))) ↔
      ∀ b ∈ s, ∃ a : R, b - algebraMap R B a ∈
        ((maximalIdeal R).map (algebraMap R B)).radical := by
  constructor
  · rintro ⟨h, hsurj⟩ b -
    rw [radical_map_maximalIdeal_of_isIntegral]
    change Function.Surjective (algebraMap R (B ⧸ maximalIdeal B)) at hsurj
    rw [← Ideal.Quotient.mk_comp_algebraMap, RingHom.coe_comp] at hsurj
    exact Ideal.exists_sub_mem_of_surjective_quotient_mk_comp hsurj b
  · intro h
    let J := ((maximalIdeal R).map (algebraMap R B)).radical
    have hsurj : Function.Surjective (algebraMap R (B ⧸ J)) := by
      refine J.surjective_algebraMap_quotient_of_adjoin_eq_top hs fun b hb ↦ ?_
      obtain ⟨a, ha⟩ := h b hb
      refine ⟨a, ?_⟩
      rw [← Ideal.Quotient.mk_algebraMap]
      exact (Ideal.Quotient.eq.mpr ha).symm
    obtain ⟨P, hP⟩ := Ideal.exists_maximal B
    have hle : J ≤ P :=
      hP.isPrime.radical_le_iff.mpr (IsLocalRing.map_maximalIdeal_le_of_isMaximal hP)
    have hmax := (Ideal.isMaximal_or_eq_top_of_surjective_algebraMap_quotient
      Ideal.le_radical hsurj).resolve_right (ne_top_of_le_ne_top hP.ne_top hle)
    have hloc := (isLocalRing_iff_isMaximal_radical_map_maximalIdeal (R := R)).mpr hmax
    refine ⟨hloc, ?_⟩
    change Function.Surjective (algebraMap R (B ⧸ maximalIdeal B))
    rwa [← eq_maximalIdeal hmax]

end TauCeti
