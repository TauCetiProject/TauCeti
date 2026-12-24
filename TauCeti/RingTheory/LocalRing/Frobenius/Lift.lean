/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.RingTheory.AdicCompletion.SemilinearFixedPoints
import TauCeti.RingTheory.LocalRing.ResidueField.Map
import TauCeti.RingTheory.RootsOfUnity.MinimalPeriod
import TauCeti.RingTheory.Teichmuller

/-!
# Lifts of Frobenius on complete local rings

Let `O` be a complete local ring with algebraically closed residue field of characteristic `p`, and
let `φ` be an endomorphism of `O` which lifts the `p ^ f`-power Frobenius of the residue field, with
`f ≠ 0`. This file finds elements of `O` on which `φ` acts in a prescribed way.

The Teichmüller lift of an element of the residue field whose period under `x ↦ x ^ (p ^ f)` is `n`
has period `n` under `φ`. The equation `φ x = u x`, for a unit `u`, says that `x` is fixed by the
semilinear map `u⁻¹ φ` of the module `O`. If the maximal ideal of `O` is finitely generated, it
has a unit solution by Lang's lemma and successive approximation.

## Main results

* `TauCeti.IsLocalRing.exists_minimalPeriod_eq`: `φ` has elements of every minimal period `n ≥ 1`.
* `TauCeti.IsLocalRing.exists_minimalPeriod_eq_of_algebraMap`: so has every extension of `φ` to a
  ring containing `O`.
* `TauCeti.IsLocalRing.exists_units_map_eq_mul`: if the maximal ideal is finitely generated, every
  unit is of the form `φ x / x` for a unit `x`.
-/

public section

open Function IsLocalRing

namespace TauCeti.IsLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O] {p f : ℕ} [Fact p.Prime]
  [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {φ : O →+* O}

/-- **Elements of every period.** Let `O` be a complete local ring with algebraically closed residue
field of characteristic `p`, and let `φ` be an endomorphism of `O` which lifts the `p ^ f`-power
Frobenius, with `f ≠ 0`. Then `φ` has an element of minimal period `n` for every `n ≠ 0`. -/
theorem exists_minimalPeriod_eq (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) {n : ℕ} (hn : n ≠ 0) :
    ∃ x, minimalPeriod φ x = n := by
  obtain ⟨ξ, hξ⟩ := IsSepClosed.exists_minimalPeriod_pow_eq (ResidueField O)
    (Nat.one_lt_pow hf (Fact.out : p.Prime).one_lt) (by simp [hf]) hn
  have hφn (x : O) : residue O ((φ ^ n) x) = residue O x ^ p ^ (f * n) := by
    rw [(residue O).map_pow_endomorphism_apply hφ, ← pow_mul]
  have h𝔪 : maximalIdeal O ≤ (maximalIdeal O).comap (φ ^ n) :=
    Ideal.map_le_iff_le_comap.1 <| map_maximalIdeal_le_of_residue_eq
      (τ := iterateFrobenius (ResidueField O) p (f * n)) fun x ↦ by rw [hφn, iterateFrobenius_def]
  -- the sequence `x` of the `p ^ m`-th roots of `ξ`, whose Teichmüller lift has period `n`.
  -- `Perfection.teichmuller₀` is stated for quotients by ideals, so here `ξ`, and
  -- below `hφn w` and `hξ'`, are read in `O ⧸ maximalIdeal O`, which is `ResidueField O` by
  -- definition
  have : CharP (O ⧸ maximalIdeal O) p := inferInstanceAs (CharP (ResidueField O) p)
  have : PerfectRing (O ⧸ maximalIdeal O) p := inferInstanceAs (PerfectRing (ResidueField O) p)
  obtain ⟨x, hx⟩ := Perfection.coeff_surjective (surjective_frobenius (O ⧸ maximalIdeal O) p) 0 ξ
  have hT : residue O (Perfection.teichmuller₀ p (maximalIdeal O) x) = ξ := by
    rw [residue_def, Perfection.mk_teichmuller₀, hx]
  have hξ' : ξ ^ p ^ (f * n) = ξ := by
    simpa [hξ, IsPeriodicPt, IsFixedPt, pow_iterate, ← pow_mul] using
      isPeriodicPt_minimalPeriod (· ^ p ^ f) ξ
  have hmap : Perfection.map p (Ideal.quotientMap (maximalIdeal O) (φ ^ n) h𝔪) x = x := by
    -- an element of the perfection of a perfect ring is determined by its coefficient of index `0`
    have hid := PerfectionMap.id p (O ⧸ maximalIdeal O)
    have hcoeff (z) : hid.equiv.symm z = Perfection.coeff _ p 0 z := hid.comp_symm_equiv z
    refine hid.equiv.symm.injective ?_
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective ξ
    rw [hcoeff, hcoeff, Perfection.coeff_map, hx, Ideal.quotientMap_mk]
    exact (hφn w).trans hξ'
  have hper := Perfection.teichmuller₀_map (φ ^ n) h𝔪 x
  rw [hmap, RingHom.coe_pow] at hper
  refine ⟨_, Nat.dvd_antisymm (IsPeriodicPt.minimalPeriod_dvd hper.symm) ?_⟩
  have hsemi : Semiconj (residue O) φ (· ^ p ^ f) := hφ
  rw [← hξ, ← hT]
  exact hsemi.minimalPeriod_dvd _

/-- **Elements of every period in an extension.** Let `φ` be as in
`TauCeti.IsLocalRing.exists_minimalPeriod_eq`, and let `σ` be an endomorphism of a ring `L`
containing `O`, for instance of its fraction field, which extends `φ`. Then `σ` has an element of
minimal period `n` for every `n ≠ 0`. -/
theorem exists_minimalPeriod_eq_of_algebraMap {L : Type*} [Semiring L] [Algebra O L]
    [FaithfulSMul O L] {σ : L →+* L} (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x))
    (hf : f ≠ 0) (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) {n : ℕ} (hn : n ≠ 0) :
    ∃ x, minimalPeriod σ x = n := by
  obtain ⟨x, hx⟩ := exists_minimalPeriod_eq hf hφ hn
  have hsemi : Semiconj (algebraMap O L) φ σ := fun x ↦ (hσ x).symm
  exact ⟨_, (hsemi.minimalPeriod_eq_of_injective (FaithfulSMul.algebraMap_injective O L) x).trans
    hx⟩

/-- **Lang's theorem for units.** Let `O` be a complete local ring with finitely generated maximal
ideal and algebraically closed residue field of characteristic `p`, and let `φ` be an endomorphism
of `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. For every unit `u` there is a unit `x`
with `φ x = u x`. -/
theorem exists_units_map_eq_mul (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (u : Oˣ) : ∃ x : Oˣ, φ x = u * x := by
  let Ψ : O →ₛₗ[φ] O := (↑u⁻¹ : O) • φ.toSemilinearMap
  have hΨ (x : O) : Ψ x = ↑u⁻¹ * φ x := by simp [Ψ]
  have hunit (n : ℕ) : IsUnit (Ψ^[n] 1) := by
    induction n with
    | zero => exact isUnit_one
    | succ n ih =>
      rw [iterate_succ_apply', hΨ]
      exact u⁻¹.isUnit.mul (ih.map φ)
  obtain ⟨x, hx, hxΨ⟩ := Ψ.exists_isFixedPt_notMem_of_iterate_notMem h𝔪 hf hφ (v := 1) fun n ↦ by
    simpa using hunit n
  obtain ⟨x, rfl⟩ : IsUnit x := by simpa using hx
  exact ⟨x, (u.inv_mul_eq_iff_eq_mul).1 ((hΨ x).symm.trans hxΨ)⟩

end TauCeti.IsLocalRing
