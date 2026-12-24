/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.WittVector.Basic

import TauCeti.RingTheory.DiscreteValuationRing.TotallyRamified
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.FiniteField
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.Units

/-!
# Discrete valuation rings of mixed characteristic over the Witt vectors

Let `κ` be a field of characteristic `p`, and let `O` be a discrete valuation ring with `p ≠ 0` and
an algebra structure over the Witt vectors `W(κ)`, such that `W(κ)` surjects onto the residue field
of `O`. Then `κ` is perfect, which holds for any integrally closed local domain `O`, and `O` is a
finite free module over `W(κ)`, of rank the ramification index. For the ring of integers `𝒪_E` of a
finite extension `E` of `ℚ_p` with residue field `𝔽_q`, this applies to the map `W(𝔽_q) → 𝒪_E` over
`𝔽_q` (`TauCeti.WittVector.ofResidueField`), whose image is the ring of integers of the maximal
unramified subextension. Completeness of `O` is not needed.

## Main results

* `TauCeti.WittVector.perfectRing_of_surjective_algebraMap_residueField`: the field `κ` is perfect.
* `TauCeti.WittVector.moduleFinite_of_surjective_algebraMap_residueField`,
  `TauCeti.WittVector.moduleFree_of_surjective_algebraMap_residueField`,
  `TauCeti.WittVector.finrank_eq_ramificationIdx_of_surjective_algebraMap_residueField`: `O` is
  finite free over `W(κ)`, of rank the ramification index.
* `TauCeti.WittVector.moduleFinite_of_residue_algebraMap`,
  `TauCeti.WittVector.moduleFree_of_residue_algebraMap`: a discrete valuation ring of characteristic
  zero with finite residue field `𝔽_q` is finite free over `W(𝔽_q)`.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter II, §5,
  Theorem 4.
-/

public section

open IsLocalRing

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {κ : Type*} [Field κ] [CharP κ p]

section Perfect

variable {O : Type*} [CommRing O] [Algebra (WittVector p κ) O] [IsDomain O] [IsLocalRing O]
  (hp : (p : O) ≠ 0)
  (hres : Function.Surjective (algebraMap (WittVector p κ) (ResidueField O)))
include hp hres

/-- If `W(κ)` surjects onto the residue field of an integrally closed local domain with `p ≠ 0`, for
instance a valuation ring, then the field `κ` is perfect. -/
theorem perfectRing_of_surjective_algebraMap_residueField [IsIntegrallyClosed O] :
    PerfectRing κ p := by
  refine PerfectRing.ofSurjective κ p fun a ↦ ?_
  -- In `W(κ)` one has `V[a] ^ p = p ^ p * [a]`, so the image of `[a]` in `O` is a `p`-th power.
  have hV : WittVector.verschiebung (WittVector.teichmuller p a) ^ p =
      (p : WittVector p κ) ^ p * WittVector.teichmuller p a := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (Fact.out : p.Prime).ne_zero
    have := WittVector.verschiebung_pow_succ (WittVector.teichmuller p a) n
    rw [← hn, ← WittVector.frobenius_teichmuller, WittVector.verschiebung_frobenius] at this
    rw [this, mul_comm _ (p : WittVector p κ), ← mul_assoc, ← pow_succ, ← hn]
  have h := congrArg (algebraMap (WittVector p κ) O) hV
  simp only [map_pow, map_mul, map_natCast] at h
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (Fact.out : p.Prime).ne_zero).1 ⟨_, h⟩
  rw [hz, mul_pow] at h
  obtain ⟨w, hw⟩ := hres (residue O z)
  -- `w ^ p` and `[a]` have the same image in the residue field, so `w ^ p - [a]` is not a unit.
  have hnu : ¬IsUnit (w ^ p - WittVector.teichmuller p a) := fun hu ↦ by
    have := hu.map (algebraMap (WittVector p κ) (ResidueField O))
    rw [map_sub, map_pow, hw, ← map_pow, mul_left_cancel₀ (pow_ne_zero _ hp) h,
      IsScalarTower.algebraMap_apply (WittVector p κ) O (ResidueField O),
      ResidueField.algebraMap_eq, sub_self] at this
    exact not_isUnit_zero this
  rw [WittVector.isUnit_iff_isUnit_coeff_zero, isUnit_iff_ne_zero, not_not,
    ← WittVector.constantCoeff_apply, map_sub, map_pow, sub_eq_zero] at hnu
  exact ⟨w.coeff 0, by simpa [frobenius_def] using hnu⟩

end Perfect

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [Algebra (WittVector p κ) O] [IsDomain O]
  [IsDiscreteValuationRing O]

section Surjective

variable (hp : (p : O) ≠ 0)
  (hres : Function.Surjective (algebraMap (WittVector p κ) (ResidueField O)))
include hp hres

private theorem exists_powerBasis :
    ∃ b : PowerBasis (WittVector p κ) O,
      b.dim = (maximalIdeal O).ramificationIdx (WittVector p κ) := by
  have := perfectRing_of_surjective_algebraMap_residueField hp hres
  have : IsLocalHom (algebraMap (WittVector p κ) O) := by
    have : IsLocalHom ((residue O).comp (algebraMap (WittVector p κ) O)) := .of_surjective _ hres
    exact isLocalHom_of_comp _ (residue O)
  have : FaithfulSMul (WittVector p κ) O := (faithfulSMul_iff_algebraMap_injective _ _).2 <|
    RingHom.injective_of_not_isNilpotent_natCast _ fun h ↦ hp h.eq_zero
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  exact ⟨IsDiscreteValuationRing.powerBasisOfIrreducible
    (surjective_algebraMap_residueField_iff.2 hres) hπ, by simp⟩

/-- A discrete valuation ring `O` with `p ≠ 0`, onto whose residue field `W(κ)` surjects, is a
finite `W(κ)`-module. -/
theorem moduleFinite_of_surjective_algebraMap_residueField : Module.Finite (WittVector p κ) O :=
  (exists_powerBasis hp hres).choose.finite

/-- A discrete valuation ring `O` with `p ≠ 0`, onto whose residue field `W(κ)` surjects, is a free
`W(κ)`-module. -/
theorem moduleFree_of_surjective_algebraMap_residueField : Module.Free (WittVector p κ) O :=
  .of_basis (exists_powerBasis hp hres).choose.basis

/-- The rank over `W(κ)` of a discrete valuation ring `O` with `p ≠ 0`, onto whose residue field
`W(κ)` surjects, is its ramification index. -/
theorem finrank_eq_ramificationIdx_of_surjective_algebraMap_residueField :
    Module.finrank (WittVector p κ) O = (maximalIdeal O).ramificationIdx (WittVector p κ) := by
  obtain ⟨b, hb⟩ := exists_powerBasis hp hres
  rw [b.finrank, hb]

end Surjective

end DiscreteValuationRing

section ResidueField

/-- If a map `W(κ) → O` lifts the identity of the residue field `κ` of a local ring `O`, then `W(κ)`
surjects onto the residue field of `O`. -/
theorem surjective_algebraMap_residueField {O : Type*} [CommRing O] [IsLocalRing O]
    [Algebra (WittVector p (ResidueField O)) O]
    (hO : ∀ x : WittVector p (ResidueField O), residue O (algebraMap _ O x) = x.coeff 0) :
    Function.Surjective (algebraMap (WittVector p (ResidueField O)) (ResidueField O)) := fun a ↦
  ⟨WittVector.teichmuller p a, by
    rw [IsScalarTower.algebraMap_apply _ O (ResidueField O), ResidueField.algebraMap_eq, hO,
      WittVector.teichmuller_coeff_zero]⟩

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [Finite (ResidueField O)] [Algebra (WittVector p (ResidueField O)) O]
  (hO : ∀ x : WittVector p (ResidueField O), residue O (algebraMap _ O x) = x.coeff 0)
include hO

/-- A discrete valuation ring `O` of characteristic zero with finite residue field `𝔽_q` is a finite
module over `W(𝔽_q)`, for the algebra structure lifting the identity of `𝔽_q`. -/
theorem moduleFinite_of_residue_algebraMap : Module.Finite (WittVector p (ResidueField O)) O :=
  have := (algebraMap (WittVector p (ResidueField O)) O).charP_of_wittVector
  moduleFinite_of_surjective_algebraMap_residueField
    (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    (surjective_algebraMap_residueField hO)

/-- A discrete valuation ring `O` of characteristic zero with finite residue field `𝔽_q` is a free
module over `W(𝔽_q)`, for the algebra structure lifting the identity of `𝔽_q`. -/
theorem moduleFree_of_residue_algebraMap : Module.Free (WittVector p (ResidueField O)) O :=
  have := (algebraMap (WittVector p (ResidueField O)) O).charP_of_wittVector
  moduleFree_of_surjective_algebraMap_residueField
    (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    (surjective_algebraMap_residueField hO)

end ResidueField

end TauCeti.WittVector
