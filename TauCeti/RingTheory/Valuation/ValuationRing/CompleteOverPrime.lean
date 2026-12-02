/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.Order.Filter.Germ
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import Mathlib.Data.List.Intervals
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Ideal.Operations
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

/-- The germ magma of a `PreValuationRing` along an ultrafilter is a `PreValuationRing`. -/
instance instPreValuationRingGerm {α U : Type*} [Mul U] [PreValuationRing U]
    {φ : Ultrafilter α} : PreValuationRing ((φ : Filter α).Germ U) :=
  ⟨fun x y ↦ Germ.inductionOn₂ x y fun a b ↦ by
    classical
    choose c hc using fun i ↦ PreValuationRing.cond (a i) (b i)
    exact ⟨(c : (φ : Filter α).Germ U),
      (φ.eventually_or.mp (Eventually.of_forall hc)).imp
        (fun h ↦ by rw [← Germ.coe_mul]; exact Germ.coe_eq.mpr h)
        (fun h ↦ by rw [← Germ.coe_mul]; exact Germ.coe_eq.mpr h)⟩⟩

/-- The germ ring of an absolutely integrally closed commutative ring along any filter is
absolutely integrally closed. -/
instance instIsAbsolutelyIntegrallyClosedGerm {α U : Type*} [CommRing U]
    [IsAbsolutelyIntegrallyClosed U] {l : Filter α} :
    IsAbsolutelyIntegrallyClosed (l.Germ U) :=
  have : IsAbsolutelyIntegrallyClosed (α → U) := .pi
  .of_surjective (Germ.coeRingHom l) fun x ↦ Germ.inductionOn x fun f ↦ ⟨f, rfl⟩

/-- The constant germ of a regular element is regular along any filter. -/
theorem isRegular_germ_const {α U : Type*} [Mul U] {l : Filter α} {u : U} (hu : IsRegular u) :
    IsRegular (u : l.Germ U) := by
  have hu_eq : (u : l.Germ U) = ((fun _ : α ↦ u) : l.Germ U) := rfl
  refine ⟨fun x y hxy ↦ Germ.inductionOn₂ x y (fun a b hab ↦ ?_) hxy,
    fun x y hxy ↦ Germ.inductionOn₂ x y (fun a b hab ↦ ?_) hxy⟩
  · dsimp only at hab
    rw [hu_eq, ← Germ.coe_mul, ← Germ.coe_mul] at hab
    exact Germ.coe_eq.mpr ((Germ.coe_eq.mp hab).mono fun _ h ↦ hu.left h)
  · dsimp only at hab
    rw [hu_eq, ← Germ.coe_mul, ← Germ.coe_mul] at hab
    exact Germ.coe_eq.mpr ((Germ.coe_eq.mp hab).mono fun _ h ↦ hu.right h)

/-- The canonical algebra map `U →+* l.Germ U` is a local homomorphism whenever `l` is
nontrivial. -/
theorem isLocalHom_algebraMap_germ {α U : Type*} [CommSemiring U] {l : Filter α} [l.NeBot] :
    IsLocalHom (algebraMap U (l.Germ U)) :=
  ⟨fun z ⟨v, hv⟩ ↦ by
    obtain ⟨w, hw⟩ : ∃ w : α → U, (w : l.Germ U) = v.inv :=
      Germ.inductionOn v.inv fun w ↦ ⟨w, rfl⟩
    have hv' : (v : l.Germ U) = ((fun _ : α ↦ z) : l.Germ U) := by
      simpa [Germ.algebraMap_eq] using hv
    have h1 : ∀ᶠ i in l, z * w i = 1 :=
      Germ.coe_eq.mp ((Germ.coe_mul (fun _ ↦ z) w).trans <| by
        rw [hw, ← hv', v.val_inv]; exact Germ.coe_one.symm)
    have h2 : ∀ᶠ i in l, w i * z = 1 :=
      Germ.coe_eq.mp ((Germ.coe_mul w (fun _ ↦ z)).trans <| by
        rw [hw, ← hv', v.inv_val]; exact Germ.coe_one.symm)
    obtain ⟨i, hi1, hi2⟩ := (h1.and h2).exists
    exact ⟨⟨z, w i, hi1, hi2⟩, rfl⟩⟩

/-- For any commutative ring `U`, `u : U`, and filter `l ≤ atTop` on `ℕ`, the germ ring `l.Germ U`
is `(u)`-adically precomplete. -/
theorem isPrecomplete_germ_of_le_atTop {U : Type*} [CommRing U] {l : Filter ℕ} (hl : l ≤ atTop)
    (u : U) : IsPrecomplete (span {(u : l.Germ U)}) (l.Germ U) := ⟨fun f hf ↦ by
  classical
  let G := l.Germ U
  have hu_eq : (u : G) = ((fun _ : ℕ ↦ u) : G) := rfl
  have hstep (n : ℕ) : ∃ c : G, (u : G) ^ n * c = f (n + 1) - f n :=
    ((Ideal.mem_span_singleton_pow_smul_top_iff (u : G) (f (n + 1) - f n) n).mp
      (SModEq.sub_mem.mp (hf (Nat.le_succ n)).symm)).imp fun _ ↦ Eq.symm
  choose c hc using hstep
  choose c₀ hc₀ using fun j ↦ (Germ.inductionOn (c j) fun g ↦ ⟨g, rfl⟩ : ∃ g : ℕ → U, (g : G) = c j)
  let x : ℕ → ℕ → U := fun j k ↦ (List.Ico j k).foldr (fun i z ↦ c₀ i k + u * z) 0
  have hx (j : ℕ) : (x j : G) - (u : G) * (x (j + 1) : G) = c j := by
    rw [← hc₀ j, hu_eq, ← Germ.coe_mul, ← Germ.coe_sub]
    exact Germ.coe_eq.mpr (hl <|
      (eventually_gt_atTop j).mono fun k hk ↦ by simp [x, List.Ico.eq_cons hk])
  refine ⟨f 0 + (x 0 : G), fun n ↦ ?_⟩
  have htel : ∑ j ∈ Finset.range n, (u : G) ^ j * c j = (x 0 : G) - (u : G) ^ n * (x n : G) := by
    have hterm (j : ℕ) :
        (u : G) ^ j * c j = (u : G) ^ j * (x j : G) - (u : G) ^ (j + 1) * (x (j + 1) : G) := by
      rw [← hx j, mul_sub, pow_succ, mul_assoc]
    simpa only [hterm, pow_zero, one_mul] using
      Finset.sum_range_sub' (fun j ↦ (u : G) ^ j * (x j : G)) n
  rw [SModEq.sub_mem, Ideal.mem_span_singleton_pow_smul_top_iff]
  exact ⟨-(x n : G), by rw [mul_neg, sub_add_eq_sub_sub, ← Finset.sum_range_sub f n,
    ← Finset.sum_congr rfl fun j _ ↦ hc j, htel, sub_sub_cancel_left]⟩⟩

/-- If `I ≤ Ring.jacobson R`, then the canonical map `R →+* AdicCompletion I R` is a local
homomorphism. -/
theorem isLocalHom_algebraMap_adicCompletion {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) : IsLocalHom (algebraMap R (AdicCompletion I R)) := by
  have : IsLocalHom (Ideal.Quotient.mk I) := isLocalHom_of_le_jacobson hI
  refine ⟨fun x hx ↦ isUnit_of_map_unit (Ideal.Quotient.mk I) x ?_⟩
  rw [← AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk]
  exact hx.map (AdicCompletion.evalOneₐ I).toRingHom

/-- A `PreValuationRing` that is `t`-adically Hausdorff for a regular element `t` has no zero
divisors. -/
theorem noZeroDivisors_of_isHausdorff_of_isRegular {R : Type*} [CommRing R] [PreValuationRing R]
    {t : R} [IsHausdorff (span {t}) R] (ht : IsRegular t) : NoZeroDivisors R :=
  ⟨fun {x y} hxy ↦ or_iff_not_imp_right.mpr fun hy ↦
    (IsHausdorff.eq_iff_smodEq (I := span {t})).mpr fun n ↦ by
      rw [SModEq.zero, Ideal.mem_span_singleton_pow_smul_top_iff]
      exact (ValuationRing.dvd_total (t ^ n) x).resolve_right fun ⟨d, hd⟩ ↦
        hy ((ht.pow n).left (by dsimp only; rw [hd, mul_right_comm, hxy, zero_mul, mul_zero]))⟩

/-- Any absolutely integrally closed `PreValuationRing` `U` with a regular element `u` admits a
local ring homomorphism `ι : U →+* G` into an `(ι u)`-adically precomplete, absolutely integrally
closed `PreValuationRing` `G` in the same universe such that `ι u` is regular. -/
theorem exists_isPrecomplete_of_preValuationRing {U : Type u} [CommRing U] [PreValuationRing U]
    [IsAbsolutelyIntegrallyClosed U] {u : U} (hu_reg : IsRegular u) :
    ∃ (G : Type u) (_ : CommRing G) (_ : PreValuationRing G) (_ : IsAbsolutelyIntegrallyClosed G)
      (ι : U →+* G), IsPrecomplete (span {ι u}) G ∧ IsRegular (ι u) ∧ IsLocalHom ι := by
  have hι : algebraMap U ((hyperfilter ℕ).Germ U) u = (u : (hyperfilter ℕ).Germ U) := by
    simp [Germ.algebraMap_eq, Germ.const]
  exact ⟨(hyperfilter ℕ).Germ U, inferInstance, inferInstance, inferInstance,
    algebraMap U ((hyperfilter ℕ).Germ U),
    hι ▸ isPrecomplete_germ_of_le_atTop Nat.hyperfilter_le_atTop u,
    hι ▸ isRegular_germ_const hu_reg, isLocalHom_algebraMap_germ⟩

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
  have : Nontrivial G :=
    nontrivial_of_ne (ι u) 1 fun h ↦ hu (isUnit_of_map_unit ι u (h ▸ isUnit_one))
  have : IsLocalHom π := isLocalHom_algebraMap_adicCompletion <|
    (span_singleton_le_iff_mem _).mpr <|
      (IsLocalRing.ringJacobson_eq_maximalIdeal G).symm ▸
        (IsLocalRing.mem_maximalIdeal _).mpr fun h ↦ hu (isUnit_of_map_unit ι u h)
  have : IsAdicComplete (span {π (ι u)}) W :=
    (by rw [Ideal.map_span, Set.image_singleton] : (span {ι u}).map π = span {π (ι u)}) ▸
      (IsAdicComplete.map_algebraMap_iff (span {ι u}) W).mpr
        (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (ι u)))
  have : Nontrivial W :=
    nontrivial_of_ne (π (ι u)) 1 fun h ↦ hu (isUnit_of_map_unit (π.comp ι) u (h ▸ isUnit_one))
  have : PreValuationRing W := hπ.preValuationRing π.toMulHom
  have hW_reg : IsRegular (π (ι u)) := hG_reg.adicCompletion
  have : NoZeroDivisors W := noZeroDivisors_of_isHausdorff_of_isRegular hW_reg
  have : IsDomain W := NoZeroDivisors.to_isDomain W
  exact ⟨W, inferInstance, inferInstance, hπ.valuationRing π, .of_surjective π hπ,
    π.comp ι, inferInstance, hW_reg.ne_zero, inferInstance⟩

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
  have hφ₀_ne : φ₀ a ≠ 0 := fun h0 ↦ by
    have h1 : fLK (algebraMap B L a) = 0 := by
      simpa [φ₀, RingHom.comp_apply, RingHom.codRestrict_apply] using congrArg Subtype.val h0
    have h2 : IsUnit (fLK (algebraMap B L a)) := by
      simpa [fLK, RingHom.comp_apply] using
        ((IsLocalization.Away.algebraMap_isUnit (S := A) (algebraMap B L a)).map
          (algebraMap A P.ResidueField)).map
          (algebraMap P.ResidueField (AlgebraicClosure P.ResidueField))
    exact h2.ne_zero h1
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
