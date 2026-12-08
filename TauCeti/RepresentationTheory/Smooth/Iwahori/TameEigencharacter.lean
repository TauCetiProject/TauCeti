/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Int.WithZero
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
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
`TauCeti.shiftedTorusChar ν ξ` (where `ν : Kˣ →* Rˣ` is trivial on `A`-units), then every
coordinate character `ξ i` vanishes on principal units `A.valuation (y - 1) < 1`. When the
residue field of `A` is finite of cardinality `q`, every `ξ i` kills `(q - 1)`-th powers of units.

For any discrete valuation `v : Valuation K ℤₘ₀` and family of tamely ramified characters
`ξ : ι → Kˣ →* H` killing `d`-th powers of units, we record three structural consequences used in
base-change induction for local-global compatibility:
* the norms `‖ξ i x‖` at an element `x` of valuation `exp (-k)` equal `‖ξ i ϖ‖ ^ k`, preserving
  antitonicity;
* the `(k * d)`-th powers of `Kˣ` lie in the preimage of `zpowers (log (v x), ξ x)`;
* if `(log (v ·), ξ ·)` lands entirely in `zpowers (log (v x), ξ x)`, then `x` is a uniformizer
  (`k = 1`) and every `ξ i` is unramified.

## Main results

* `Representation.shiftedTorusChar_eq_one_of_valuation_sub_lt_one`: coordinate characters of a
  pro-`p` Iwahori `U`-eigencharacter are trivial on principal units.
* `Representation.shiftedTorusChar_pow_card_sub_one_eq_one`: when the residue field is finite of
  order `q`, coordinate characters kill `(q - 1)`-th powers of units.
* `Valuation.norm_apply_eq_pow_of_unit_pow_eq_one`, `Valuation.antitone_norm_of_unit_pow_eq_one`:
  norm scaling and preservation of antitonicity at elements of order `k`.
* `Valuation.powMonoidHom_range_le_comap_zpowers`: containment of `(k * d)`-th powers in the
  preimage of `zpowers (log (v x), ξ x)`.
* `Valuation.order_eq_one_and_unramified_of_forall_mem_zpowers`: index-one characterization forcing
  `k = 1` and unramifiedness of every `ξ i`.

## Provenance

Adapted and generalized from `IsIwahoriEigen.apply_eq_one_of_principal_unit`,
`IsIwahoriEigen.char_pow_q_sub_one_eq_one`, `IsIwahoriEigen.antitone_norm`,
`IsIwahoriEigen.finiteIndex_comap_zpowers`, and `IsIwahoriEigen.order_eq_one_and_unramified` in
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
coordinate character `ξ i` is trivial on every principal unit `y` (`A.valuation (y - 1) < 1`). -/
theorem shiftedTorusChar_eq_one_of_valuation_sub_lt_one (ρ : Representation R (GL m K) V)
    [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ν : Kˣ →* Rˣ} {ξ : m → Kˣ →* Rˣ}
    (hν : ∀ y : Kˣ, (Valued.v (R := K)).valuationSubring.valuation (y : K) = 1 → ν y = 1)
    {v : V} (hv_ne : v ≠ 0)
    (hv_inv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (hU : ∀ t : m → Kˣ, Monotone (fun i ↦ Valued.v (t i : K)) →
      ρ.uOperator _ hI (TauCeti.diagGL t) v = (TauCeti.shiftedTorusChar ν ξ t : R) • v)
    {y : Kˣ} (hy : (Valued.v (R := K)).valuationSubring.valuation ((y : K) - 1) < 1) (i : m) :
    ξ i y = 1 := by
  let A := (Valued.v (R := K)).valuationSubring
  have hy_val : A.valuation (y : K) = 1 := by
    simpa [add_sub_cancel] using A.valuation.map_one_add_of_lt hy
  let t : m → Kˣ := Pi.mulSingle i y
  have hmem : TauCeti.diagGL t ∈
      (TauCeti.iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) :=
    (TauCeti.diagGL_mem_map_iwahoriOne_iff A).mpr fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simpa [t] using hy
      · simp [t, Pi.mulSingle_eq_of_ne hj]
  have hmono : Monotone fun j : m ↦ Valued.v (t j : K) := by
    have hval (j : m) : Valued.v (t j : K) = 1 := by
      have hj : A.valuation (t j : K) = 1 := by
        rcases eq_or_ne j i with rfl | hj
        · simpa [t] using hy_val
        · simp [t, Pi.mulSingle_eq_of_ne hj]
      have hle : Valued.v (t j : K) ≤ 1 := (A.valuation_le_one_iff _).mp hj.le
      have hinv : Valued.v ((t j : K)⁻¹) ≤ 1 :=
        (A.valuation_le_one_iff _).mp (by simp [hj])
      have hge : 1 ≤ Valued.v (t j : K) := by
        have hmul : (1 : Γ₀) ≤ Valued.v (t j : K) * Valued.v ((t j : K)⁻¹) := by
          rw [← map_mul, mul_inv_cancel₀ (t j).ne_zero, map_one]
        exact hmul.trans (mul_le_of_le_one_right' hinv)
      exact le_antisymm hle hge
    intro a b _
    dsimp only
    rw [hval a, hval b]
  have hsmul : (TauCeti.shiftedTorusChar ν ξ t : R) • v = v := by
    rw [← hU t hmono, ρ.uOperator_apply_of_mem _ hI hmem hv_inv]
  have hchar : (TauCeti.shiftedTorusChar ν ξ t : R) = 1 :=
    sub_eq_zero.mp ((eq_zero_or_eq_zero_of_smul_eq_zero
      (by rw [sub_smul, one_smul, hsmul, sub_self])).resolve_right hv_ne)
  have hunit : TauCeti.shiftedTorusChar ν ξ t = 1 := Units.ext hchar
  simpa [t, TauCeti.shiftedTorusChar_mulSingle, hν y hy_val] using hunit

/-- When the residue field of `A` is finite of cardinality `q`, every coordinate character `ξ i`
of a pro-`p` Iwahori `U`-eigencharacter kills `(q - 1)`-th powers of `A`-units. -/
theorem shiftedTorusChar_pow_card_sub_one_eq_one (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    [Finite (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ν : Kˣ →* Rˣ} {ξ : m → Kˣ →* Rˣ}
    (hν : ∀ y : Kˣ, (Valued.v (R := K)).valuationSubring.valuation (y : K) = 1 → ν y = 1)
    {v : V} (hv_ne : v ≠ 0)
    (hv_inv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (hU : ∀ t : m → Kˣ, Monotone (fun i ↦ Valued.v (t i : K)) →
      ρ.uOperator _ hI (TauCeti.diagGL t) v = (TauCeti.shiftedTorusChar ν ξ t : R) • v)
    {y : Kˣ} (hy : (Valued.v (R := K)).valuationSubring.valuation (y : K) = 1) (i : m) :
    ξ i (y ^ (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) - 1)) =
      1 := by
  let A := (Valued.v (R := K)).valuationSubring
  let : Fintype (IsLocalRing.ResidueField A) := Fintype.ofFinite _
  let yA : A := ⟨y, (A.valuation_le_one_iff _).mp hy.le⟩
  have hy_res : IsLocalRing.residue A yA ≠ 0 := by
    intro h0
    have hlt : A.valuation (y : K) < 1 :=
      (A.valuation_lt_one_iff yA).mp ((IsLocalRing.residue_eq_zero_iff yA).mp h0)
    exact lt_irrefl _ (hy ▸ hlt)
  have hpow_res : IsLocalRing.residue A (yA ^ (Nat.card (IsLocalRing.ResidueField A) - 1) - 1) =
      0 := by
    rw [map_sub, map_pow, map_one, Nat.card_eq_fintype_card,
      FiniteField.pow_card_sub_one_eq_one _ hy_res, sub_self]
  have hlt : A.valuation
      (((y ^ (Nat.card (IsLocalRing.ResidueField A) - 1) : Kˣ) : K) - 1) < 1 :=
    (A.valuation_lt_one_iff (yA ^ (Nat.card (IsLocalRing.ResidueField A) - 1) - 1)).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp hpow_res)
  exact ρ.shiftedTorusChar_eq_one_of_valuation_sub_lt_one hI hν hv_ne hv_inv hU hlt i

end Representation

namespace Valuation

variable {K : Type*} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))

/-- The valuation-exponent homomorphism `Kˣ →* Multiplicative ℤ` sending `y` to `log (v y)`. -/
@[expose] def logUnitsHom : Kˣ →* Multiplicative ℤ where
  toFun y := Multiplicative.ofAdd (WithZero.log (v (y : K)))
  map_one' := by simp
  map_mul' x y := by
    have hx : v (x : K) ≠ 0 := (v.ne_zero_iff).mpr x.ne_zero
    have hy : v (y : K) ≠ 0 := (v.ne_zero_iff).mpr y.ne_zero
    simp [WithZero.log_mul hx hy, ofAdd_add]

@[simp]
theorem logUnitsHom_apply (y : Kˣ) :
    v.logUnitsHom y = Multiplicative.ofAdd (WithZero.log (v (y : K))) := rfl

/-- If a character `ξ : Kˣ →* Eˣ` into a normed division ring kills `d`-th powers of units
(`d > 0`), then for any uniformizer `ϖ` (`v ϖ = exp (-1)`) and any `x` of valuation `exp (-k)`,
`‖(ξ x : E)‖ = ‖(ξ ϖ : E)‖ ^ k`. -/
theorem norm_apply_eq_pow_of_unit_pow_eq_one {E : Type*} [NormedDivisionRing E]
    {ξ : Kˣ →* Eˣ} {d : ℕ} (hd : 0 < d)
    (htame : ∀ y : Kˣ, v (y : K) = 1 → ξ (y ^ d) = 1)
    {ϖ x : Kˣ} {k : ℕ} (hϖ : v (ϖ : K) = WithZero.exp (-1 : ℤ))
    (hx : v (x : K) = WithZero.exp (-k : ℤ)) :
    ‖(ξ x : E)‖ = ‖(ξ ϖ : E)‖ ^ k := by
  have hunit : v ((x / ϖ ^ k : Kˣ) : K) = 1 := by
    simp [Units.val_div_eq_div_val, hx, hϖ, ← WithZero.exp_nsmul]
  have hkilled : ξ ((x / ϖ ^ k) ^ d) = 1 := htame _ hunit
  have hpow : (ξ x : E) ^ d = ((ξ ϖ : E) ^ k) ^ d := by
    have h1 : ξ x ^ d / (ξ ϖ ^ k) ^ d = 1 := by
      simpa [div_pow, map_pow, map_div] using hkilled
    exact congrArg Units.val (div_eq_one.mp h1)
  have hnorm : ‖(ξ x : E)‖ ^ d = (‖(ξ ϖ : E)‖ ^ k) ^ d := by
    rw [← norm_pow, hpow, norm_pow, norm_pow]
  exact (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) hd.ne').mp hnorm

/-- Antitonicity of `i ↦ ‖(ξ i ϖ : E)‖` passes to `i ↦ ‖(ξ i x : E)‖` for every `x` of valuation
`exp (-k)` when each `ξ i` kills `d`-th powers of units (`d > 0`). -/
theorem antitone_norm_of_unit_pow_eq_one {ι E : Type*} [Preorder ι] [NormedDivisionRing E]
    {ξ : ι → Kˣ →* Eˣ} {d : ℕ} (hd : 0 < d)
    (htame : ∀ y : Kˣ, v (y : K) = 1 → ∀ i : ι, ξ i (y ^ d) = 1)
    {ϖ x : Kˣ} {k : ℕ} (hϖ : v (ϖ : K) = WithZero.exp (-1 : ℤ))
    (hx : v (x : K) = WithZero.exp (-k : ℤ))
    (hanti : Antitone fun i : ι ↦ ‖(ξ i ϖ : E)‖) :
    Antitone fun i : ι ↦ ‖(ξ i x : E)‖ := by
  intro i j hij
  dsimp only
  rw [v.norm_apply_eq_pow_of_unit_pow_eq_one hd (fun y hy ↦ htame y hy i) hϖ hx,
    v.norm_apply_eq_pow_of_unit_pow_eq_one hd (fun y hy ↦ htame y hy j) hϖ hx]
  exact pow_le_pow_left₀ (norm_nonneg _) (hanti hij) k

/-- If every `ξ i` kills `d`-th powers of units and `v x = exp (-k)`, then the `(k * d)`-th power
subgroup of `Kˣ` is contained in the preimage of `zpowers (log (v x), ξ x)` under
`v.logUnitsHom.prod (MonoidHom.pi ξ)`. -/
theorem powMonoidHom_range_le_comap_zpowers {ι H : Type*} [Group H]
    {ξ : ι → Kˣ →* H} {d k : ℕ}
    (htame : ∀ y : Kˣ, v (y : K) = 1 → ∀ i : ι, ξ i (y ^ d) = 1)
    {x : Kˣ} (hx : v (x : K) = WithZero.exp (-k : ℤ)) :
    (powMonoidHom (α := Kˣ) (k * d)).range ≤
      (Subgroup.zpowers ((v.logUnitsHom.prod (MonoidHom.pi ξ)) x)).comap
        (v.logUnitsHom.prod (MonoidHom.pi ξ)) := by
  rintro _ ⟨y, rfl⟩
  refine ⟨-(WithZero.log (v (y : K))) * d, ?_⟩
  have hunit : v ((x ^ WithZero.log (v (y : K)) * y ^ k : Kˣ) : K) = 1 := by
    have hy0 : v (y : K) ≠ 0 := (v.ne_zero_iff).mpr y.ne_zero
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      map_zpow₀, map_pow, hx, ← WithZero.exp_log hy0, ← WithZero.exp_zsmul, ← WithZero.exp_nsmul,
      ← WithZero.exp_add]
    simp [mul_comm]
  apply Prod.ext
  · have hy0 : v (y : K) ≠ 0 := (v.ne_zero_iff).mpr y.ne_zero
    have hlog_pow : WithZero.log (v ((y ^ (k * d) : Kˣ) : K)) =
        (k * d : ℕ) * WithZero.log (v (y : K)) := by
      rw [Units.val_pow_eq_pow_val, map_pow, ← WithZero.exp_log hy0, ← WithZero.exp_nsmul,
        WithZero.log_exp, nsmul_eq_mul, WithZero.log_exp]
    apply Multiplicative.toAdd.injective
    have hfst : ((v.logUnitsHom.prod (MonoidHom.pi ξ) x) ^
        (-(WithZero.log (v (y : K))) * d)).fst =
        (v.logUnitsHom x) ^ (-(WithZero.log (v (y : K))) * d) := rfl
    rw [hfst]
    simp only [MonoidHom.prod_apply, logUnitsHom_apply, powMonoidHom_apply,
      toAdd_zpow, toAdd_ofAdd, hx, WithZero.log_exp, hlog_pow, zsmul_eq_mul, Nat.cast_mul,
      Int.cast_id]
    ring
  · ext i
    have hkill := htame _ hunit i
    rw [mul_pow, ← zpow_natCast, ← _root_.zpow_mul, ← pow_mul, map_mul, map_zpow, map_pow,
      ← inv_eq_iff_mul_eq_one, ← _root_.zpow_neg] at hkill
    have hcomm : -((WithZero.log (v (y : K))) * (d : ℤ)) = -(WithZero.log (v (y : K))) * (d : ℤ) :=
      by ring
    rw [hcomm] at hkill
    simpa [MonoidHom.prod_apply, powMonoidHom_apply, map_pow] using hkill

/-- If `ϖ` is a uniformizer (`v ϖ = exp (-1)`), `v x = exp (-k)`, and `(log (v y), ξ y)` is a
power of `(log (v x), ξ x)` for every `y : Kˣ`, then `k = 1` and every `ξ i` is unramified. -/
theorem order_eq_one_and_unramified_of_forall_mem_zpowers {ι H : Type*} [Group H]
    {ξ : ι → Kˣ →* H} {ϖ x : Kˣ} {k : ℕ}
    (hϖ : v (ϖ : K) = WithZero.exp (-1 : ℤ)) (hx : v (x : K) = WithZero.exp (-k : ℤ))
    (hgen : ∀ y : Kˣ,
      (v.logUnitsHom.prod (MonoidHom.pi ξ)) y ∈
        Subgroup.zpowers ((v.logUnitsHom.prod (MonoidHom.pi ξ)) x)) :
    k = 1 ∧ ∀ y : Kˣ, v (y : K) = 1 → ∀ i : ι, ξ i y = 1 := by
  have hpow (y : Kˣ) :
      ∃ a : ℤ, -(a * (k : ℤ)) = WithZero.log (v (y : K)) ∧ ∀ i : ι, ξ i x ^ a = ξ i y := by
    obtain ⟨a, ha⟩ := hgen y
    refine ⟨a, ?_, fun i ↦ ?_⟩
    · have h1 := congrArg (Multiplicative.toAdd ∘ Prod.fst) ha
      simpa [MonoidHom.prod_apply, logUnitsHom_apply, hx, zsmul_eq_mul] using h1
    · exact congrFun (congrArg Prod.snd ha) i
  have hk : k = 1 := by
    obtain ⟨a, ha, -⟩ := hpow ϖ
    rw [hϖ, WithZero.log_exp] at ha
    have hmul : a * (k : ℤ) = 1 := by linarith
    exact_mod_cast Int.eq_one_of_mul_eq_one_left (Int.natCast_nonneg k) hmul
  refine ⟨hk, fun y hy i ↦ ?_⟩
  obtain ⟨a, ha, hξ⟩ := hpow y
  have ha0 : a = 0 := by
    rw [hk, hy, WithZero.log_one] at ha
    simpa using ha
  simpa [ha0] using hξ i |>.symm

end Valuation
