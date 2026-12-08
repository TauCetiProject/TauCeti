/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusChar
public import TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

/-!
# Tame ramification of pro-`p` Iwahori `U`-eigencharacters

Let `K` be a valued field with valuation subring `A`, and let `ρ` be a smooth `R`-linear
representation of `GL_m(K)` on an `R`-module `V`. If `v ≠ 0` is a pro-`p` Iwahori invariant
eigenvector for the dominant diagonal `U`-operators with eigencharacter
`TauCeti.shiftedTorusChar ν ξ` (where `ν : Kˣ →* Rˣ` is trivial on units `Valued.v y = 1`),
then every coordinate character `ξ i` vanishes on principal units `Valued.v (y - 1) < 1`. When
the residue field of `A` is finite of cardinality `q`, every `ξ i` kills `(q - 1)`-th powers
of units.

## Main results

* `Representation.apply_eq_one_of_valuation_sub_lt_one`: coordinate characters of a pro-`p`
  Iwahori `U`-eigencharacter are trivial on principal units.
* `Representation.apply_pow_card_sub_one_eq_one`: when the residue field is finite of order `q`,
  coordinate characters kill `(q - 1)`-th powers of units.

## Provenance

Adapted and generalized from `IsIwahoriEigen.apply_eq_one_of_principal_unit` and
`IsIwahoriEigen.char_pow_q_sub_one_eq_one` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix Finset

namespace Representation

variable {R K Γ₀ V : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] [NoZeroSMulDivisors R V]
  {m : Type*} [Fintype m] [LinearOrder m]

/-- If `v ≠ 0` is a pro-`p` Iwahori invariant eigenvector for the dominant diagonal `U`-operators
with eigencharacter `TauCeti.shiftedTorusChar ν ξ`, where `ν` is trivial on units, then each
coordinate character `ξ i` is trivial on every principal unit `y` (`Valued.v (y - 1) < 1`). -/
theorem apply_eq_one_of_valuation_sub_lt_one (ρ : Representation R (GL m K) V)
    [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ν : Kˣ →* Rˣ} {ξ : m → Kˣ →* Rˣ}
    (hν : ∀ y : Kˣ, Valued.v (y : K) = 1 → ν y = 1)
    {v : V} (hv_ne : v ≠ 0)
    (hv_inv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (hU : ∀ t : m → Kˣ, Monotone (fun i ↦ Valued.v (t i : K)) →
      ρ.uOperator _ hI (TauCeti.diagGL t) v = (TauCeti.shiftedTorusChar ν ξ t : R) • v)
    {y : Kˣ} (hy : Valued.v ((y : K) - 1) < 1) (i : m) :
    ξ i y = 1 := by
  let A := (Valued.v (R := K)).valuationSubring
  have hy_val : Valued.v (y : K) = 1 := by
    simpa [add_sub_cancel] using Valued.v.map_one_add_of_lt hy
  have hyA : A.valuation ((y : K) - 1) < 1 :=
    (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).lt_one_iff_lt_one.mp hy
  let t : m → Kˣ := Pi.mulSingle i y
  have hmem : TauCeti.diagGL t ∈
      (TauCeti.iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) :=
    (TauCeti.diagGL_mem_map_iwahoriOne_iff A).mpr fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simpa [t] using hyA
      · simp [t, Pi.mulSingle_eq_of_ne hj]
  have hmono : Monotone fun j : m ↦ Valued.v (t j : K) := by
    have hval (j : m) : Valued.v (t j : K) = 1 := by
      rcases eq_or_ne j i with rfl | hj
      · simpa [t] using hy_val
      · simp [t, Pi.mulSingle_eq_of_ne hj]
    intro a b _
    simp [hval]
  have hsmul : (TauCeti.shiftedTorusChar ν ξ t : R) • v = v := by
    rw [← hU t hmono, ρ.uOperator_apply_of_mem _ hI hmem hv_inv]
  have hchar : (TauCeti.shiftedTorusChar ν ξ t : R) = 1 :=
    sub_eq_zero.mp ((eq_zero_or_eq_zero_of_smul_eq_zero
      (by rw [sub_smul, one_smul, hsmul, sub_self])).resolve_right hv_ne)
  have hunit : TauCeti.shiftedTorusChar ν ξ t = 1 := Units.ext hchar
  simpa [t, TauCeti.shiftedTorusChar_mulSingle, hν y hy_val] using hunit

/-- When the residue field of `A` is finite of cardinality `q`, every coordinate character `ξ i`
of a pro-`p` Iwahori `U`-eigencharacter kills `(q - 1)`-th powers of units (`Valued.v y = 1`). -/
theorem apply_pow_card_sub_one_eq_one (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    [Finite (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ν : Kˣ →* Rˣ} {ξ : m → Kˣ →* Rˣ}
    (hν : ∀ y : Kˣ, Valued.v (y : K) = 1 → ν y = 1)
    {v : V} (hv_ne : v ≠ 0)
    (hv_inv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (hU : ∀ t : m → Kˣ, Monotone (fun i ↦ Valued.v (t i : K)) →
      ρ.uOperator _ hI (TauCeti.diagGL t) v = (TauCeti.shiftedTorusChar ν ξ t : R) • v)
    {y : Kˣ} (hy : Valued.v (y : K) = 1) (i : m) :
    ξ i (y ^ (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) - 1)) =
      1 := by
  let A := (Valued.v (R := K)).valuationSubring
  let : Fintype (IsLocalRing.ResidueField A) := Fintype.ofFinite _
  let yA : A := ⟨y, hy.le⟩
  have hy_res : IsLocalRing.residue A yA ≠ 0 := by
    intro h0
    have hlt : Valued.v (y : K) < 1 :=
      (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).lt_one_iff_lt_one.mpr
        ((A.valuation_lt_one_iff yA).mp ((IsLocalRing.residue_eq_zero_iff yA).mp h0))
    exact lt_irrefl _ (hy ▸ hlt)
  have hpow_res : IsLocalRing.residue A (yA ^ (Nat.card (IsLocalRing.ResidueField A) - 1) - 1) =
      0 := by
    rw [map_sub, map_pow, map_one, Nat.card_eq_fintype_card,
      FiniteField.pow_card_sub_one_eq_one _ hy_res, sub_self]
  have hlt : Valued.v
      (((y ^ (Nat.card (IsLocalRing.ResidueField A) - 1) : Kˣ) : K) - 1) < 1 :=
    (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).lt_one_iff_lt_one.mpr
      ((A.valuation_lt_one_iff (yA ^ (Nat.card (IsLocalRing.ResidueField A) - 1) - 1)).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp hpow_res))
  exact ρ.apply_eq_one_of_valuation_sub_lt_one hI hν hv_ne hv_inv hU hlt i

end Representation
