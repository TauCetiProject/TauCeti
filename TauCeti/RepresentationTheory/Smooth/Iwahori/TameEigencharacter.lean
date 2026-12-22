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
then every coordinate character `ξ i` is trivial (equal to `1`) on principal units
`Valued.v (y - 1) < 1`. When the residue field of `A` is finite of cardinality `q`, every `ξ i`
kills `(q - 1)`-th powers of units (and when the residue field is infinite, `Nat.card = 0` so the
same identity holds trivially).

## Main results

* `Representation.eigencharacter_apply_eq_one_of_valuation_sub_lt_one`: coordinate characters of a
  pro-`p` Iwahori `U`-eigencharacter are trivial on principal units.
* `Representation.eigencharacter_apply_pow_card_sub_one_eq_one`: coordinate characters kill
  `(q - 1)`-th powers of units, where `q` is the cardinality of the residue field.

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

variable {R K Γ₀ V : Type*} [CommRing R] [IsCancelMulZero R] [Field K]
  [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀] [AddCommGroup V] [Module R V]
  [Module.IsTorsionFree R V] {m : Type*} [Fintype m] [LinearOrder m]

/-- If `v ≠ 0` is a pro-`p` Iwahori invariant eigenvector for the dominant diagonal `U`-operators
with eigencharacter `TauCeti.shiftedTorusChar ν ξ`, where `ν` is trivial on units, then each
coordinate character `ξ i` is trivial on every principal unit `y` (`Valued.v (y - 1) < 1`). -/
theorem eigencharacter_apply_eq_one_of_valuation_sub_lt_one (ρ : Representation R (GL m K) V)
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
      ρ.uOperator _ hI (GeneralLinearGroup.diagonal t) v = (TauCeti.shiftedTorusChar ν ξ t : R) • v)
    {y : Kˣ} (hy : Valued.v ((y : K) - 1) < 1) (i : m) :
    ξ i y = 1 := by
  let A := (Valued.v (R := K)).valuationSubring
  have hy_val : Valued.v (y : K) = 1 := by
    simpa [add_sub_cancel] using Valued.v.map_one_add_of_lt hy
  have hyA : A.valuation ((y : K) - 1) < 1 :=
    (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).lt_one_iff_lt_one.mp hy
  let t : m → Kˣ := Pi.mulSingle i y
  have hmem : GeneralLinearGroup.diagonal t ∈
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
    smul_left_injective R hv_ne (by simpa using hsmul)
  have hunit : TauCeti.shiftedTorusChar ν ξ t = 1 := Units.ext hchar
  simpa [t, TauCeti.shiftedTorusChar_mulSingle, hν y hy_val] using hunit

/-- Under the hypotheses of `Representation.eigencharacter_apply_eq_one_of_valuation_sub_lt_one`
(`v ≠ 0` is a pro-`p` Iwahori invariant `U`-eigenvector and `ν` is trivial on units), every
coordinate character `ξ i` kills `(q - 1)`-th powers of units (`Valued.v (y : K) = 1`), where `q`
is the cardinality of the residue field of the valuation subring of `Valued.v`. (When the residue
field is infinite, `q = 0` in `ℕ` and the statement holds trivially.) -/
theorem eigencharacter_apply_pow_card_sub_one_eq_one (ρ : Representation R (GL m K) V) [IsSmooth ρ]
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
      ρ.uOperator _ hI (GeneralLinearGroup.diagonal t) v = (TauCeti.shiftedTorusChar ν ξ t : R) • v)
    {y : Kˣ} (hy : Valued.v (y : K) = 1) (i : m) :
    ξ i (y ^ (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) - 1)) =
      1 := by
  set A := (Valued.v (R := K)).valuationSubring
  by_cases hfin : Finite (IsLocalRing.ResidueField A)
  · let : Fintype (IsLocalRing.ResidueField A) := Fintype.ofFinite _
    let yA : A := ⟨y, hy.le⟩
    have hres (a : A) : Valued.v (a : K) < 1 ↔ IsLocalRing.residue A a = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, A.valuation_lt_one_iff,
        (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).lt_one_iff_lt_one]
    have hy_res : IsLocalRing.residue A yA ≠ 0 :=
      fun h0 ↦ lt_irrefl 1 (hy ▸ (hres yA).mpr h0)
    have hpow_res : IsLocalRing.residue A (yA ^ (Nat.card (IsLocalRing.ResidueField A) - 1) - 1) =
        0 := by
      rw [map_sub, map_pow, map_one, Nat.card_eq_fintype_card,
        FiniteField.pow_card_sub_one_eq_one _ hy_res, sub_self]
    have hlt : Valued.v
        (((y ^ (Nat.card (IsLocalRing.ResidueField A) - 1) : Kˣ) : K) - 1) < 1 :=
      (hres (yA ^ (Nat.card (IsLocalRing.ResidueField A) - 1) - 1)).mpr hpow_res
    exact ρ.eigencharacter_apply_eq_one_of_valuation_sub_lt_one hI hν hv_ne hv_inv hU hlt i
  · simp [@Nat.card_eq_zero_of_infinite _ (not_finite_iff_infinite.mp hfin)]

end Representation
