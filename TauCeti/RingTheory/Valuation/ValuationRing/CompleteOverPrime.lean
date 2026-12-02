/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import Mathlib.Data.List.Intervals
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Valuation.AbsolutelyIntegrallyClosed

/-!
# Complete absolutely integrally closed valuation rings over primes

Constructs an `a`-adically complete, absolutely integrally closed valuation domain `W` and a ring
homomorphism `y : B →+* W` with `y a ≠ 0` sending a prime ideal `q ∋ a` into non-units whenever
`a` is not nilpotent in `B_q` (in particular, for any regular `a` in a proper ideal `q`).

## References

* Adapted from `New.Variety.preValuationRing_hyperfilter_germ`,
  `New.Variety.surjective_shiftDiff_hyperfilter_germ`, and `New.Variety.exists_cell_over` in
  `src/Lib/PadicComparison/Descent/TestCovers.lean` of
  [grh-lean](https://github.com/lsernau/grh-lean) (commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section
open Filter Ideal
universe u
namespace TauCeti

/-- Any absolutely integrally closed `PreValuationRing` `U` with a regular element `u` admits a
local ring homomorphism `ι : U →+* G` into an `(ι u)`-adically precomplete, absolutely integrally
closed `PreValuationRing` `G` in the same universe such that `ι u` is regular. -/
theorem exists_isPrecomplete_of_preValuationRing {U : Type u} [CommRing U] [PreValuationRing U]
    [IsAbsolutelyIntegrallyClosed U] {u : U} (hu_reg : IsRegular u) :
    ∃ (G : Type u) (_ : CommRing G) (_ : PreValuationRing G) (_ : IsAbsolutelyIntegrallyClosed G)
      (ι : U →+* G), IsPrecomplete (span {ι u}) G ∧ IsRegular (ι u) ∧ IsLocalHom ι := by
  classical
  let G : Type u := (hyperfilter ℕ).Germ U
  let γ : (ℕ → U) →+* G := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)
  have hγ : Function.Surjective γ := Quot.exists_rep
  let ι : U →+* G := γ.comp (RingHom.pi fun _ ↦ RingHom.id U)
  have hι_loc : IsLocalHom ι := ⟨fun z ⟨v, hv⟩ ↦ by
    obtain ⟨w, hw⟩ := hγ v.inv
    obtain ⟨n, hn⟩ := (Germ.coe_eq.mp (by rw [hw, ← hv, v.val_inv] : ι z * γ w = 1)).exists
    exact isUnit_of_dvd_one ⟨w n, hn.symm⟩⟩
  have hG_preval : PreValuationRing G := ⟨fun x y ↦ Germ.inductionOn₂ x y fun a b ↦ by
    choose c hc using fun i ↦ PreValuationRing.cond (a i) (b i)
    exact ⟨γ c, ((hyperfilter ℕ).eventually_or.mp (Eventually.of_forall hc)).imp
      Quotient.sound Quotient.sound⟩⟩
  have hG_reg : IsRegular (ι u) :=
    (Commute.isRegular_iff fun _ ↦ Commute.all _ _).mpr <| hγ.forall₂.mpr fun _ _ hxy ↦
      Quotient.sound ((Germ.coe_eq.mp hxy).mono fun _ hn ↦ hu_reg.left hn)
  have hG_prec : IsPrecomplete (span {ι u}) G := ⟨fun f hf ↦ by
    have hstep (n : ℕ) : ∃ c : G, ι u ^ n * c = f (n + 1) - f n :=
      (by simpa only [span_singleton_pow, smul_eq_mul, mul_top, mem_span_singleton] using
        SModEq.sub_mem.mp (hf (Nat.le_succ n)).symm : ι u ^ n ∣ f (n + 1) - f n).imp fun _ ↦ Eq.symm
    choose c hc using hstep
    choose c₀ hc₀ using fun j ↦ (Quot.exists_rep (c j) : ∃ g : ℕ → U, (g : G) = c j)
    let x : ℕ → ℕ → U := fun j k ↦ (List.Ico j k).foldr (fun i z ↦ c₀ i k + u * z) 0
    have hx (j : ℕ) : (x j : G) - ι u * x (j + 1) = c j := by
      rw [← hc₀ j]; exact Germ.coe_eq.mpr (Nat.hyperfilter_le_atTop <|
        (eventually_gt_atTop j).mono fun k hk ↦ by simp [x, List.Ico.eq_cons hk])
    refine ⟨f 0 + x 0, fun n ↦ ?_⟩
    have htel : ∑ j ∈ Finset.range n, ι u ^ j * c j = x 0 - ι u ^ n * x n := by
      have hterm (j : ℕ) : ι u ^ j * c j = ι u ^ j * x j - ι u ^ (j + 1) * x (j + 1) := by
        rw [← hx j, mul_sub, pow_succ, mul_assoc]
      simpa only [hterm, pow_zero, one_mul] using Finset.sum_range_sub' (fun j ↦ ι u ^ j * x j) n
    rw [SModEq.sub_mem, span_singleton_pow, smul_eq_mul, mul_top, mem_span_singleton]
    exact ⟨-x n, by rw [mul_neg, sub_add_eq_sub_sub, ← Finset.sum_range_sub f n,
      ← Finset.sum_congr rfl fun j _ ↦ hc j, htel, sub_sub_cancel_left]⟩⟩
  have : IsAbsolutelyIntegrallyClosed (ℕ → U) := .pi
  exact ⟨G, inferInstance, hG_preval, .of_surjective γ Quot.exists_rep, ι, hG_prec, hG_reg, hι_loc⟩

/-- Any absolutely integrally closed `PreValuationRing` `U` with a regular non-unit `u` admits a
local ring homomorphism `φ : U →+* W` into a `(φ u)`-adically complete, absolutely integrally
closed valuation domain `W` in the same universe with `φ u ≠ 0`. -/
theorem exists_isAdicComplete_of_preValuationRing {U : Type u} [CommRing U] [PreValuationRing U]
    [IsAbsolutelyIntegrallyClosed U] {u : U} (hu_reg : IsRegular u) (hu : ¬IsUnit u) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
      (_ : IsAbsolutelyIntegrallyClosed W) (φ : U →+* W),
      IsAdicComplete (span {φ u}) W ∧ φ u ≠ 0 ∧ IsLocalHom φ := by
  obtain ⟨G, _, _, _, ι, hG_prec, hG_reg, _⟩ := exists_isPrecomplete_of_preValuationRing hu_reg
  let W : Type u := AdicCompletion (span {ι u}) G
  let π : G →+* W := algebraMap G W
  have hπ : Function.Surjective π := AdicCompletion.of_surjective_iff.mpr hG_prec
  have : IsLocalHom π := ⟨fun x ⟨v, hv⟩ ↦ by
    obtain ⟨w, hw⟩ := hπ v.inv
    have hzero : AdicCompletion.of (span {ι u}) G (x * w - 1) = 0 :=
      (map_sub π (x * w) 1).trans (by rw [map_mul, map_one, hw, ← hv, v.val_inv, sub_self])
    have h0 := congrArg (AdicCompletion.eval (span {ι u}) G 1) hzero
    rw [AdicCompletion.eval_of, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      pow_one, smul_eq_mul, mul_top, mem_span_singleton] at h0
    obtain ⟨c, hc⟩ := h0
    have h1 : IsUnit (1 + ι u * c) :=
      (ValuationRing.dvd_total (ι u) (1 + ι u * c)).elim
        (fun ⟨d, hd⟩ ↦ absurd (isUnit_of_map_unit ι u
          (isUnit_of_dvd_one ⟨d - c, by linear_combination hd⟩)) hu)
        fun ⟨d, hd⟩ ↦ isUnit_of_dvd_one ⟨1 - d * c, by linear_combination -c * hd⟩
    exact isUnit_of_mul_isUnit_left (y := w) (by rw [eq_add_of_sub_eq hc, add_comm]; exact h1)⟩
  have : IsAdicComplete (span {π (ι u)}) W :=
    (by rw [Ideal.map_span, Set.image_singleton] : (span {ι u}).map π = span {π (ι u)}) ▸
      (IsAdicComplete.map_algebraMap_iff (span {ι u}) W).mpr
        (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (ι u)))
  have : Nontrivial W :=
    nontrivial_of_ne (π (ι u)) 1 fun h ↦ hu (isUnit_of_map_unit (π.comp ι) u (h ▸ isUnit_one))
  have : PreValuationRing W := hπ.preValuationRing π.toMulHom
  have hW_reg : IsRegular (π (ι u)) := hG_reg.adicCompletion
  have : NoZeroDivisors W := ⟨fun {x y} hxy ↦ or_iff_not_imp_right.mpr fun hy ↦
    (IsHausdorff.eq_iff_smodEq (I := span {π (ι u)})).mpr fun n ↦ by
      rw [SModEq.zero, span_singleton_pow, smul_eq_mul, mul_top, mem_span_singleton]
      exact (ValuationRing.dvd_total (π (ι u) ^ n) x).resolve_right fun ⟨d, hd⟩ ↦
        hy ((hW_reg.pow n).left (by dsimp only; rw [hd, mul_right_comm, hxy, zero_mul, mul_zero]))⟩
  have : IsDomain W := NoZeroDivisors.to_isDomain W
  exact ⟨W, inferInstance, inferInstance, ValuationRing.iff_dvd_total.mpr ⟨ValuationRing.dvd_total⟩,
    .of_surjective π hπ, π.comp ι, inferInstance, hW_reg.ne_zero, inferInstance⟩

/-- Given a prime ideal `q` containing `a` such that `a` is not nilpotent in `B_q`, there exist an
`a`-adically complete, absolutely integrally closed valuation domain `W` in the same universe as
`B` and a ring homomorphism `y : B →+* W` with `y a ≠ 0` sending `q` into non-units. -/
theorem exists_isAdicComplete_valuationRing_of_not_isNilpotent {B : Type u} [CommRing B] {a : B}
    {q : Ideal B} [q.IsPrime] (ha : a ∈ q)
    (ha_nil : ¬IsNilpotent (algebraMap B (Localization.AtPrime q) a)) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
      (_ : IsAbsolutelyIntegrallyClosed W) (y : B →+* W),
      IsAdicComplete (span {y a}) W ∧ y a ≠ 0 ∧ ∀ z ∈ q, ¬IsUnit (y z) := by
  let L : Type u := Localization.AtPrime q
  let A : Type u := Localization.Away (algebraMap B L a)
  have : Nontrivial A := nontrivial_of_ne 1 0 fun h ↦ by
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (algebraMap B L a))
      A).mp (by rw [map_one, map_zero, h] : algebraMap L A 1 = algebraMap L A 0)
    exact ha_nil ⟨n, by simpa only [mul_one, mul_zero] using hn⟩
  obtain ⟨P, _⟩ := Ideal.exists_maximal A
  let fLK : L →+* AlgebraicClosure P.ResidueField :=
    (algebraMap P.ResidueField _).comp ((algebraMap A P.ResidueField).comp (algebraMap L A))
  obtain ⟨U, hU, hU_loc⟩ := IsLocalRing.exists_factor_valuationRing fLK
  let φ₀ : B →+* U := (fLK.codRestrict U.toSubring hU).comp (algebraMap B L)
  have hφ₀_ne : φ₀ a ≠ 0 := fun h0 ↦ (((IsLocalization.Away.algebraMap_isUnit (S := A)
    (algebraMap B L a)).map (algebraMap A P.ResidueField)).map
    (algebraMap P.ResidueField (AlgebraicClosure P.ResidueField))).ne_zero (congrArg Subtype.val h0)
  have hφ₀_nu (z : B) (hz : z ∈ q) : ¬IsUnit (φ₀ z) := fun hu ↦
    (IsLocalization.AtPrime.isUnit_to_map_iff L q z).mp (hU_loc.map_nonunit _ hu) hz
  obtain ⟨W, _, _, _, _, ψ, hcomp, hne, _⟩ :=
    exists_isAdicComplete_of_preValuationRing (isRegular_iff_ne_zero.mpr hφ₀_ne) (hφ₀_nu a ha)
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, ψ.comp φ₀, hcomp, hne,
    fun z hz hu ↦ hφ₀_nu z hz (isUnit_of_map_unit ψ (φ₀ z) hu)⟩

/-- Given a regular element `a ∈ B` in a proper ideal `q`, there exist an `a`-adically complete,
absolutely integrally closed valuation domain `W` in the same universe as `B` and a ring
homomorphism `y : B →+* W` with `y a ≠ 0` sending `q` into non-units. -/
theorem exists_isAdicComplete_valuationRing_of_isRegular {B : Type u} [CommRing B] {a : B}
    {q : Ideal B} (hq : q ≠ ⊤) (ha_reg : IsRegular a) (ha : a ∈ q) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
      (_ : IsAbsolutelyIntegrallyClosed W) (y : B →+* W),
      IsAdicComplete (span {y a}) W ∧ y a ≠ 0 ∧ ∀ z ∈ q, ¬IsUnit (y z) := by
  obtain ⟨m, _, hqm⟩ := Ideal.exists_le_maximal q hq
  have ha_nil : ¬IsNilpotent (algebraMap B (Localization.AtPrime m) a) := fun ⟨n, hn⟩ ↦ by
    obtain ⟨⟨s, hs⟩, hmul⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ _).mp
      (map_pow (algebraMap B (Localization.AtPrime m)) a n ▸ hn)
    exact hs (((ha_reg.pow n).right (hmul.trans (zero_mul _).symm) : s = 0) ▸ m.zero_mem)
  obtain ⟨W, h1, h2, h3, h4, y, hcomp, hne, hnu⟩ :=
    exists_isAdicComplete_valuationRing_of_not_isNilpotent (hqm ha) ha_nil
  exact ⟨W, h1, h2, h3, h4, y, hcomp, hne, fun z hz ↦ hnu z (hqm hz)⟩

end TauCeti
