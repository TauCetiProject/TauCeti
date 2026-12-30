/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `IsLocalRing.ResidueField` occurs in the statements below.
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
-- Non-public: `TauCeti.quotientEquivResidueField` identifies `R ⧸ 𝔪` with the residue field.
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
-- `Module.IsUnimodular` occurs in the statements below; the coordinate criterion
-- `TauCeti.Module.isUnimodular_iff_exists_isUnit` is what the count runs on.
public import TauCeti.LinearAlgebra.Unimodular
-- `Nat.card` occurs in the statements below.
public import Mathlib.SetTheory.Cardinal.Finite
-- Non-public: the count `#R = #(R ⧸ 𝔪) · #𝔪` is used only inside the proofs.
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.Data.Set.Card
-- Non-public: a field is finite if its group of units is.
import TauCeti.Algebra.GroupWithZero.Units.Basic
-- Non-public: a finite domain is a field.
import Mathlib.RingTheory.LittleWedderburn

/-!
# Counting units and unimodular vectors over a finite local ring

Let `R` be a finite commutative local ring with maximal ideal `𝔪` and residue field of size `q`.
The maximal ideal is the set of nonunits, and it has index `q` in `R`, so `#R = q · #𝔪`. Two counts
follow by taking complements:

* the units are the complement of `𝔪`, so `q · #Rˣ = #R · (q - 1)`;
* a vector `v : ι → R` with finitely many coordinates is unimodular exactly when one of its
  coordinates is a unit (`TauCeti.Module.isUnimodular_iff_exists_isUnit`), so the non-unimodular
  vectors are those of `𝔪^ι`, and with `n = #ι`, `qⁿ · #{unimodular v} = #Rⁿ · (qⁿ - 1)`.

Both are stated multiplied out, so that they hold in `ℕ` without division. For `R = ℤ/4` and
`n = 2` the second gives `4 · 12 = 16 · 3`: there are twelve unimodular rows in `(ℤ/4)²`, the
pairs not both even. These are the counts behind the indices of the congruence levels `K₀(I)` and
`K₁(I)` of `GL₂` over a local ring, whose right cosets are parametrized by unimodular rows.

For an infinite residue field there is nothing to count, but a weaker statement holds for every
local ring: if the residue field has more than `#bad + 1` elements for a finite set `bad` of
residues (counted in `ℕ∞`, so that this holds for every infinite residue field), some unit has its
residue outside `bad`.

The units of a local ring `R`, finite or not, act on every `R`-module `M`. If `M` is nonzero, two
units with different residues act differently, so a module with finitely many automorphisms can be
nonzero only if the residue field is finite.

A local domain that is not a field, such as a discrete valuation ring, has infinitely many units,
whatever its residue field is.

## Main results

* `TauCeti.IsLocalRing.card_eq_card_maximalIdeal_mul_card_residueField`: `#R = #𝔪 · q`, for any
  local ring.
* `TauCeti.IsLocalRing.one_lt_card_residueField`: the residue field of a finite local ring has at
  least two elements.
* `TauCeti.IsLocalRing.card_residueField_mul_card_units`: `q · #Rˣ = #R · (q - 1)`.
* `TauCeti.IsLocalRing.card_not_isUnimodular` and `TauCeti.IsLocalRing.card_isUnimodular`: there
  are `#𝔪ⁿ` non-unimodular and `#Rⁿ - #𝔪ⁿ` unimodular vectors `v : ι → R`, for `n = #ι`.
* `TauCeti.IsLocalRing.card_residueField_pow_mul_card_isUnimodular`:
  `qⁿ · #{v : ι → R | v unimodular} = #Rⁿ · (qⁿ - 1)` for `n = #ι`.
* `TauCeti.IsLocalRing.exists_unit_residue_notMem`: a unit avoids a set of `b` residues when the
  residue field has more than `b + 1` elements, finitely or infinitely many.
* `TauCeti.IsLocalRing.finite_residueField_of_finite_linearEquiv`: a local ring with a nonzero
  module having finitely many automorphisms has finite residue field.
* `TauCeti.IsLocalRing.infinite_units`: a local domain that is not a field has infinitely many
  units.

## Provenance

`TauCeti.IsLocalRing.exists_unit_residue_notMem` is adapted from
`New.Selmer.exists_unit_residue_notMem` in `src/New/Congruences/Selmer/Descent.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC).

## References

* J. Voight, *Quaternion Algebras*, GTM 288, 26.4.3, for the count of the projective line over
  `O_v ⧸ 𝔭_v^e` that these counts recover.
-/

public section

namespace TauCeti.IsLocalRing

open _root_.IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- The arithmetic shared by the two counts: if a finite set of size `r = q · m` splits into a
part of size `u` and a part of size `m`, then `q · u = r · (q - 1)`. -/
private theorem mul_eq_of_add_eq {q u m r : ℕ} (hr : r = m * q) (h : u + m = r) :
    q * u = r * (q - 1) := by
  have h' : q * u + r = q * r := by rw [hr, mul_comm m q, ← mul_add, h, hr, mul_comm m q]
  rw [Nat.mul_sub_one, mul_comm r q]
  omega

/-- If a nonzero module over a local ring `R` has finitely many automorphisms, then the residue
field of `R` is finite: units with different residues act differently on it. -/
theorem finite_residueField_of_finite_linearEquiv (M : Type*) [AddCommGroup M] [Module R M]
    [Nontrivial M] [Finite (M ≃ₗ[R] M)] : Finite (ResidueField R) := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hsurj := surjective_units_map_of_local_ringHom (residue R) residue_surjective inferInstance
  let f : Rˣ →* (M ≃ₗ[R] M) := DistribMulAction.toModuleAut R M
  have hf (u v : Rˣ) (h : f u = f v) : residue R u = residue R v := by
    have h' : ((u : R) - v) • m = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact DFunLike.congr_fun h m
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact fun hu ↦ hm (hu.smul_eq_zero.mp h')
  have : Finite (ResidueField R)ˣ :=
    .of_injective (fun a ↦ f (Function.surjInv hsurj a)) fun a b h ↦ by
      rw [← Function.surjInv_eq hsurj a, ← Function.surjInv_eq hsurj b]
      exact Units.ext (hf _ _ h)
  exact not_infinite_iff_finite.mp fun _ ↦ not_finite (ResidueField R)ˣ

variable (R) in
/-- The maximal ideal has index `q` in `R`: `#R = #𝔪 · q`, as `R ⧸ 𝔪` is the residue field
(`TauCeti.quotientEquivResidueField`). -/
theorem card_eq_card_maximalIdeal_mul_card_residueField :
    Nat.card R = Nat.card (maximalIdeal R) * Nat.card (ResidueField R) := by
  rw [Submodule.card_eq_card_quotient_mul_card (maximalIdeal R),
    Nat.card_congr (quotientEquivResidueField (maximalIdeal.isMaximal R)).toEquiv]

variable (R) in
/-- **The non-unimodular vectors over a local ring**: a vector with finitely many coordinates fails
to be unimodular exactly when all of its coordinates lie in `𝔪`, so with `n = #ι` there are
`#𝔪ⁿ` of them. -/
theorem card_not_isUnimodular (ι : Type*) [Fintype ι] :
    Nat.card {v : ι → R // ¬Module.IsUnimodular R v} =
      Nat.card (maximalIdeal R) ^ Fintype.card ι := by
  have hcompl (v : ι → R) : ¬Module.IsUnimodular R v ↔ ∀ i, v i ∈ maximalIdeal R := by
    simp [TauCeti.Module.isUnimodular_iff_exists_isUnit, mem_maximalIdeal, mem_nonunits_iff]
  rw [Nat.card_congr ((Equiv.subtypeEquivRight hcompl).trans Equiv.subtypePiEquivPi),
    Nat.card_fun, Nat.card_eq_fintype_card (α := ι)]

variable (R) [Finite R]

/-- The residue field of a finite local ring has at least two elements. -/
theorem one_lt_card_residueField : 1 < Nat.card (ResidueField R) :=
  have : Finite (ResidueField R) := .of_surjective _ residue_surjective
  Finite.one_lt_card

/-- **The units of a finite local ring**: `q · #Rˣ = #R · (q - 1)`, where `q` is the size of the
residue field. The units are the complement of the maximal ideal, which has index `q`. -/
theorem card_residueField_mul_card_units :
    Nat.card (ResidueField R) * Nat.card Rˣ =
      Nat.card R * (Nat.card (ResidueField R) - 1) := by
  refine mul_eq_of_add_eq (m := Nat.card (maximalIdeal R))
    (card_eq_card_maximalIdeal_mul_card_residueField R) ?_
  classical
  rw [Nat.card_congr (Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ notMem_maximalIdeal.symm)), add_comm, ← Nat.card_sum,
    Nat.card_congr (Equiv.sumCompl fun x : R ↦ x ∈ maximalIdeal R)]

variable (ι : Type*) [Fintype ι]

/-- The unimodular vectors and the vectors of `𝔪^ι` split `R^ι`. -/
private theorem card_isUnimodular_add :
    Nat.card {v : ι → R // Module.IsUnimodular R v} +
        Nat.card (maximalIdeal R) ^ Fintype.card ι = Nat.card R ^ Fintype.card ι := by
  classical
  rw [← card_not_isUnimodular, ← Nat.card_sum,
    Nat.card_congr (Equiv.sumCompl fun v : ι → R ↦ Module.IsUnimodular R v), Nat.card_fun,
    Nat.card_eq_fintype_card (α := ι)]

/-- Over a finite local ring, the unimodular vectors are the complement of `𝔪^ι`: with `n = #ι`
there are `#Rⁿ - #𝔪ⁿ` of them. -/
theorem card_isUnimodular :
    Nat.card {v : ι → R // Module.IsUnimodular R v} =
      Nat.card R ^ Fintype.card ι - Nat.card (maximalIdeal R) ^ Fintype.card ι :=
  Nat.eq_sub_of_add_eq (card_isUnimodular_add R ι)

/-- **The unimodular vectors over a finite local ring**: for a finite index type `ι` with `n`
elements, `qⁿ · #{v : ι → R | v unimodular} = #Rⁿ · (qⁿ - 1)`, where `q` is the size of the
residue field. A vector is unimodular exactly when it does not lie in `𝔪^ι`, and `#R = q · #𝔪`. -/
theorem card_residueField_pow_mul_card_isUnimodular :
    Nat.card (ResidueField R) ^ Fintype.card ι * Nat.card {v : ι → R // Module.IsUnimodular R v} =
      Nat.card R ^ Fintype.card ι * (Nat.card (ResidueField R) ^ Fintype.card ι - 1) :=
  mul_eq_of_add_eq (by rw [card_eq_card_maximalIdeal_mul_card_residueField R, mul_pow])
    (card_isUnimodular_add R ι)

/-- In a local ring whose residue field has more than `#bad + 1` elements (counted in `ℕ∞`, so
that every infinite residue field qualifies), some unit has its residue outside `bad`. -/
theorem exists_unit_residue_notMem {O : Type*} [CommRing O] [IsLocalRing O]
    {bad : Finset (ResidueField O)} (h : (bad.card + 1 : ℕ∞) < ENat.card (ResidueField O)) :
    ∃ u : Oˣ, residue O u ∉ bad := by
  classical
  -- some residue lies outside `insert 0 bad`, a set of at most `#bad + 1` elements
  obtain ⟨r, hr⟩ := Finset.exists_notMem_of_card_lt_enatCard (s := insert 0 bad)
    (lt_of_le_of_lt (by exact_mod_cast Finset.card_insert_le 0 bad) h)
  obtain ⟨s, rfl⟩ := residue_surjective r
  rw [Finset.mem_insert, not_or, residue_eq_zero_iff, notMem_maximalIdeal] at hr
  exact ⟨hr.1.unit, hr.2⟩

/-- A local domain that is not a field, such as a discrete valuation ring, has infinitely many
units. The ring need not be commutative. -/
theorem infinite_units {R : Type*} [Ring R] [IsDomain R] [IsLocalRing R] (hR : ¬ IsField R) :
    Infinite Rˣ := by
  have : Infinite R := not_finite_iff_infinite.mp fun _ ↦ hR (Finite.isDomain_to_isField R)
  by_cases h : ∀ x : R, IsUnit x ∨ x = 0
  · let _ : DivisionRing R := .ofIsUnitOrEqZero h
    exact TauCeti.instInfiniteUnitsOfInfiniteGroupWithZero
  · -- if `x` is a nonzero nonunit, then the elements `1 - r * x` are units
    push Not at h
    obtain ⟨x, hx, hx0⟩ := h
    have hu (r : R) : IsUnit (1 - r * x) :=
      (IsLocalRing.isUnit_or_isUnit_one_sub_self (r * x)).resolve_left fun hrx ↦
        hx (isUnit_of_mul_isUnit_right hrx)
    refine Infinite.of_injective (fun r ↦ (hu r).unit) fun r s hrs ↦ mul_right_cancel₀ hx0 ?_
    simpa using congrArg Units.val hrs

end TauCeti.IsLocalRing
