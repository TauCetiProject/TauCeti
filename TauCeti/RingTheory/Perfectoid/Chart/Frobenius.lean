/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.Perfectoid.Chart.Ring

import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Frobenius and Weierstrass division on the ring of a chart

Let `A` be a `p`-adically complete ring in which `p` is not a unit, `A♭ = PreTilt A p` its tilt,
and `c : TauCeti.Perfectoid.Chart p A f` a chart in `A_inf = W(A♭)` with constant ring
`Λ = W(frobeniusFixedSubring A♭ p f)`, Teichmüller coordinate `z = [ϖ♭]`, distinguished element
`E = z ^ e A(z) + p`, and chart ring `S = range c.seriesMap ⊆ A_inf`.

The chart equation `ϖ♭♯ ^ e * θ(A(z)) = -p` forces `A♭` to be `ϖ♭`-adically separated, so
`WittVector.isHausdorff_span_p_teichmuller` makes `W(A♭)` automatically `z`-adically separated
(`TauCeti.Perfectoid.Chart.isHausdorff_z`). Consequently, the Witt-vector Frobenius `φ` of `W(A♭)`
satisfies `φ(c.seriesMap F) = c.seriesMap (PowerSeries.map φ (PowerSeries.expand p F))` for every
power series `F ∈ Λ⟦X⟧`: the difference is divisible by `z ^ n` for every `n`, by induction on `n`
using `F = C a + X * G`, `φ([ϖ♭]) = [ϖ♭] ^ p`, and `WittVector.map_frobenius`. In particular `φ`
preserves `c.S` and restricts to a ring endomorphism `c.frobenius : c.S →+* c.S` with
`c.frobenius z = z ^ p`, and the iterates `c.frobE n = (c.frobenius ^ n) E` satisfy
`c.frobE n = z ^ (p ^ n * e) * U + p` for a unit `U` of `c.S`.

When in addition `A♭` is a domain and `(p : A) ≠ 0`, `Λ` is a complete discrete valuation ring with
maximal ideal `(p)` and `c.seriesEquiv` identifies `Λ⟦X⟧ ≃+* c.S`. Transporting Mathlib's
Weierstrass division (`PowerSeries.exists_isWeierstrassDivision`) along `c.seriesEquiv` yields
unique Weierstrass division in `c.S` by `c.frobE n` with remainder a polynomial over `Λ` of degree
strictly less than `p ^ n * c.e`.

## Main definitions

* `TauCeti.Perfectoid.Chart.frobenius`: the restriction of the Witt-vector Frobenius to `c.S`.
* `TauCeti.Perfectoid.Chart.frobE`: the element `φⁿ(E)` of `c.S`.

## Main results

* `TauCeti.Perfectoid.Chart.isHausdorff_z`: `W(A♭)` is `z`-adically separated for every chart `c`.
* `TauCeti.Perfectoid.Chart.frobenius_seriesMap`:
  `φ(c.seriesMap F) = c.seriesMap (map φ (expand p F))`.
* `TauCeti.Perfectoid.Chart.frobenius_mem_S`: the Witt-vector Frobenius preserves `c.S`.
* `TauCeti.Perfectoid.Chart.frobenius_z`, `TauCeti.Perfectoid.Chart.frobenius_iterate_z`:
  `φ(z) = z ^ p` and `φ^[n](z) = z ^ (p ^ n)` in `c.S`.
* `TauCeti.Perfectoid.Chart.frobE_eq`, `TauCeti.Perfectoid.Chart.z_dvd_frobE_sub_p`:
  `φⁿ(E) = z ^ (p ^ n * e) * φⁿ(A(z)) + p` and `z ∣ φⁿ(E) - p` in `c.S`.
* `TauCeti.Perfectoid.Chart.existsUnique_frobE_dvd_sub`: unique Weierstrass division by `c.frobE n`
  in `c.S` with remainder of degree `< p ^ n * c.e`.
* `TauCeti.Perfectoid.Chart.exists_frobE_dvd_sub_sum_z_pow`: every element of `c.S` is congruent
  modulo `c.frobE n` to a `Λ`-linear combination of `1, z, …, z ^ (p ^ n * c.e - 1)`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006).
* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  §4.
* Adapted from `New.Lift.Chart.frobEnd_mem`, `New.Lift.Chart.φ`, `New.Lift.Chart.frobE`,
  `New.Lift.Chart.z_dvd_frobE_sub_p`, `New.Lift.Chart.weierstrass_division`, and
  `New.Lift.Chart.exists_dvd_sub_sum_z_pow` in `src/Lib/PadicHodge/Kisin/Charts.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from
  `O_C` to any `p`-adically complete ring `A` with `¬IsUnit (p : A)` (and `IsDomain (PreTilt A p)`
  with `(p : A) ≠ 0` for Weierstrass division).
-/

public section

open Ideal PowerSeries _root_.WittVector

namespace TauCeti.Perfectoid.Chart

section Frobenius

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {f : ℕ} (c : Chart p A f)

/-- Every chart `c` makes `W(PreTilt A p)` automatically `z`-adically separated: the chart equation
`ϖ♭♯ ^ e * θ(A(z)) = -p` forces `PreTilt A p` to be `ϖ♭`-adically separated, whence
`WittVector.isHausdorff_span_p_teichmuller` gives `(p, z)`-adic and hence `z`-adic separatedness. -/
theorem isHausdorff_z : IsHausdorff (span {c.z}) (WittVector p (PreTilt A p)) := by
  have : IsHausdorff (span {c.uniformizer}) (PreTilt A p) := ⟨fun x hx ↦ by
    ext k
    rw [map_zero, PreTilt.coeff_eq_mk_untilt_iterate, Ideal.Quotient.eq_zero_iff_mem,
      mem_span_singleton]
    have hdvd : c.uniformizer ^ (c.e * p ^ k) ∣ x := by
      simpa only [smul_eq_mul, mul_top, SModEq.zero, span_singleton_pow, mem_span_singleton] using
        hx (c.e * p ^ k)
    obtain ⟨y, hy⟩ := hdvd
    set ψ : PreTilt A p ≃+* PreTilt A p := (frobeniusEquiv (PreTilt A p) p).symm
    have hψ : (ψ^[k]) x = ((ψ^[k]) c.uniformizer) ^ (c.e * p ^ k) * (ψ^[k]) y := by
      rw [hy, iterate_map_mul, iterate_map_pow]
    have hunt : PreTilt.untilt ((ψ^[k]) x) =
        c.uniformizer.untilt ^ c.e * PreTilt.untilt ((ψ^[k]) y) := by
      rw [hψ, map_mul, map_pow, mul_comm c.e, pow_mul,
        PreTilt.untilt_iterate_frobeniusEquiv_symm_pow]
    obtain ⟨u, hu⟩ := c.isUnit_fontaineTheta_unitSeries
    have hp_dvd : (p : A) ∣ c.uniformizer.untilt ^ c.e :=
      ⟨-(↑u⁻¹ : A), by
        have h := congrArg (· * (↑u⁻¹ : A)) c.untilt_pow_mul_fontaineTheta_unitSeries
        rw [← hu, mul_assoc, Units.mul_inv, mul_one] at h
        rw [h, neg_mul, mul_neg]⟩
    exact hunt ▸ dvd_mul_of_dvd_left hp_dvd _⟩
  have hle : span {c.z} ≤ span {(p : WittVector p (PreTilt A p)), teichmuller p c.uniformizer} :=
    span_le.mpr (Set.singleton_subset_iff.mpr (c.z_def ▸ subset_span (by simp)))
  exact ⟨fun x hx ↦ (isHausdorff_span_p_teichmuller (p := p) c.uniformizer).haus x fun n ↦ by
    simpa only [smul_eq_mul, mul_top, SModEq.zero] using
      Ideal.pow_right_mono hle n (by simpa only [smul_eq_mul, mul_top, SModEq.zero] using hx n)⟩

/-- On the image of `c.seriesMap`, the Witt-vector Frobenius applies `WittVector.frobenius` to
coefficients and substitutes `X ^ p` for `X`. -/
theorem frobenius_seriesMap
    (F : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧) :
    WittVector.frobenius (c.seriesMap F) =
      c.seriesMap (PowerSeries.map WittVector.frobenius
        (PowerSeries.expand p hp.out.ne_zero F)) := by
  let φ : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ →+*
      (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ :=
    (PowerSeries.map WittVector.frobenius).comp
      (PowerSeries.expand p hp.out.ne_zero : _ →ₐ[_] _).toRingHom
  have hdvd : ∀ n : ℕ, ∀ G, c.z ^ n ∣ WittVector.frobenius (c.seriesMap G) - c.seriesMap (φ G) := by
    intro n
    induction n with
    | zero => intro G; simp
    | succ n ih =>
      intro G
      set G' := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) G
      have hG : G = C (constantCoeff G) + X * G' := by
        rw [add_comm]
        exact G.eq_X_mul_shift_add_const
      have hφG : φ G = C (WittVector.frobenius (constantCoeff G)) + X ^ p * φ G' := by
        conv_lhs => rw [hG]
        simp [φ, PowerSeries.expand_C]
      have h1 : WittVector.frobenius (c.seriesMap G) =
          WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype
            (WittVector.frobenius (constantCoeff G)) +
            c.z ^ p * WittVector.frobenius (c.seriesMap G') := by
        rw [c.seriesMap_eq_const_add_z_mul G, map_add, map_mul, ← WittVector.map_frobenius,
          c.z_def, frobenius_teichmuller]
      have h2 : c.seriesMap (φ G) =
          WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype
            (WittVector.frobenius (constantCoeff G)) +
            c.z ^ p * c.seriesMap (φ G') := by
        rw [hφG]
        simp
      rw [h1, h2, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
      exact mul_dvd_mul (dvd_pow_self c.z hp.out.ne_zero) (ih G')
  have := c.isHausdorff_z
  exact sub_eq_zero.mp (IsHausdorff.eq_zero_of_forall_pow_dvd c.z fun n ↦ hdvd n F)

/-- The Witt-vector Frobenius of `W(A♭)` maps the chart ring `c.S` into itself. -/
theorem frobenius_mem_S {s : WittVector p (PreTilt A p)} (hs : s ∈ c.S) :
    WittVector.frobenius s ∈ c.S := by
  obtain ⟨F, rfl⟩ := c.mem_S.mp hs
  rw [c.frobenius_seriesMap]
  exact c.seriesMap_mem_S _

/-- The ring endomorphism of `c.S` obtained by restricting the Witt-vector Frobenius of `W(A♭)`. -/
noncomputable def frobenius : c.S →+* c.S :=
  WittVector.frobenius.restrict c.S c.S fun _ hs ↦ c.frobenius_mem_S hs

/-- Coercing `c.frobenius s` to `W(A♭)` equals `WittVector.frobenius s`. -/
@[simp]
theorem coe_frobenius_apply (s : c.S) :
    (c.frobenius s : WittVector p (PreTilt A p)) = WittVector.frobenius (s : WittVector p _) :=
  RingHom.coe_restrict_apply _ _ _ _ s

/-- Coercing `c.frobenius^[n] s` to `W(A♭)` equals `WittVector.frobenius^[n] s`. -/
@[simp]
theorem coe_frobenius_iterate_apply (n : ℕ) (s : c.S) :
    (c.frobenius^[n] s : WittVector p (PreTilt A p)) =
      WittVector.frobenius^[n] (s : WittVector p _) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_frobenius_apply, ih]

/-- The Frobenius of `c.S` sends `z` to `z ^ p`. -/
@[simp]
theorem frobenius_z :
    c.frobenius ⟨c.z, c.z_mem_S⟩ = ⟨c.z, c.z_mem_S⟩ ^ p := by
  apply Subtype.ext
  simp only [coe_frobenius_apply, Subring.coe_pow]
  rw [c.z_def, frobenius_teichmuller]

/-- The `n`-th iterate of the Frobenius of `c.S` sends `z` to `z ^ (p ^ n)`. -/
@[simp]
theorem frobenius_iterate_z (n : ℕ) :
    c.frobenius^[n] ⟨c.z, c.z_mem_S⟩ = ⟨c.z, c.z_mem_S⟩ ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_pow, frobenius_z, ← pow_mul, mul_comm, ← pow_succ]

/-- The element `φⁿ(E)` of the chart ring `c.S`. -/
noncomputable def frobE (n : ℕ) : c.S :=
  (c.frobenius ^ n) ⟨c.E, c.E_mem_S⟩

/-- At `n = 0`, `c.frobE 0` is `E`. -/
@[simp]
theorem frobE_zero : c.frobE 0 = ⟨c.E, c.E_mem_S⟩ := by
  simp [frobE]

/-- `c.frobE (n + 1)` is `c.frobenius (c.frobE n)`. -/
theorem frobE_succ (n : ℕ) : c.frobE (n + 1) = c.frobenius (c.frobE n) := by
  simp only [frobE, RingHom.coe_pow, Function.iterate_succ_apply']

/-- Coercing `c.frobE n` to `W(A♭)` equals `WittVector.frobenius^[n] c.E`. -/
@[simp]
theorem coe_frobE (n : ℕ) :
    (c.frobE n : WittVector p (PreTilt A p)) = WittVector.frobenius^[n] c.E := by
  simpa only [frobE, RingHom.coe_pow] using c.coe_frobenius_iterate_apply n ⟨c.E, c.E_mem_S⟩

/-- The unit power-series factor `A(z) = c.seriesMap c.unitSeries` as an element of `c.S`. -/
noncomputable def unitSeriesS : c.S :=
  ⟨c.seriesMap c.unitSeries, c.seriesMap_mem_S _⟩

/-- Coercing `c.unitSeriesS` to `W(A♭)` equals `c.seriesMap c.unitSeries`. -/
@[simp]
theorem coe_unitSeriesS :
    (c.unitSeriesS : WittVector p (PreTilt A p)) = c.seriesMap c.unitSeries := by
  simp [unitSeriesS]

/-- Explicit formula `φⁿ(E) = z ^ (p ^ n * e) * φ^[n](A(z)) + p` in `c.S`. -/
theorem frobE_eq (n : ℕ) :
    c.frobE n =
      ⟨c.z, c.z_mem_S⟩ ^ (p ^ n * c.e) * c.frobenius^[n] c.unitSeriesS + p := by
  have hE : (⟨c.E, c.E_mem_S⟩ : c.S) = ⟨c.z, c.z_mem_S⟩ ^ c.e * c.unitSeriesS + p :=
    Subtype.ext (by simp [c.E_def])
  rw [frobE, hE, map_add, map_mul, map_pow, map_natCast, RingHom.coe_pow, frobenius_iterate_z,
    ← pow_mul]

private theorem pow_mul_e_ne_zero (n : ℕ) : p ^ n * c.e ≠ 0 :=
  mul_ne_zero (pow_ne_zero n hp.out.ne_zero) c.e_ne_zero

/-- The element `z` divides `φⁿ(E) - p` in `c.S`. -/
theorem z_dvd_frobE_sub_p (n : ℕ) : ⟨c.z, c.z_mem_S⟩ ∣ c.frobE n - p := by
  rw [c.frobE_eq n, add_sub_cancel_right]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (c.pow_mul_e_ne_zero n)) _

/-- The factor `c.unitSeriesS = A(z)` is a unit in `c.S`. -/
theorem isUnit_unitSeriesS : IsUnit c.unitSeriesS :=
  c.unitSeries.isUnit.map (c.seriesMap.codRestrict c.S c.seriesMap_mem_S)

end Frobenius

section Weierstrass

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {f : ℕ} (c : Chart p A f) [IsDomain (PreTilt A p)]

/-- Under `c.seriesEquiv`, `c.frobenius` corresponds to applying `WittVector.frobenius` to
coefficients and expanding `X ↦ X ^ p`. -/
theorem frobenius_seriesEquiv (hpA : (p : A) ≠ 0)
    (F : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧) :
    c.frobenius (c.seriesEquiv hpA F) =
      c.seriesEquiv hpA (PowerSeries.map WittVector.frobenius
        (PowerSeries.expand p hp.out.ne_zero F)) :=
  Subtype.ext (by rw [coe_frobenius_apply, coe_seriesEquiv_apply, coe_seriesEquiv_apply,
    c.frobenius_seriesMap])

/-- Under `c.seriesEquiv`, `c.unitSeries` maps to `c.unitSeriesS`. -/
@[simp]
theorem seriesEquiv_unitSeries (hpA : (p : A) ≠ 0) :
    c.seriesEquiv hpA c.unitSeries = c.unitSeriesS :=
  Subtype.ext (by rw [coe_seriesEquiv_apply, coe_unitSeriesS])

/-- **Weierstrass division by `φⁿ(E)` in `c.S`.** When `A♭` is a domain and `(p : A) ≠ 0`, every
element `s ∈ c.S` has a unique remainder `r` of degree `< p ^ n * c.e` over `Λ` such that
`c.frobE n ∣ s - c.seriesEquiv hpA r` in `c.S`. -/
theorem existsUnique_frobE_dvd_sub (hpA : (p : A) ≠ 0) (n : ℕ) (s : c.S) :
    ∃! r : Polynomial.degreeLT
        (WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) (p ^ n * c.e),
      c.frobE n ∣ s - c.seriesEquiv hpA (r.val : _⟦X⟧) := by
  let : Field (frobeniusFixedSubring (PreTilt A p) p f) :=
    (isField_frobeniusFixedSubring (A := PreTilt A p) (p := p) c.f_ne_zero).toField
  let : PerfectRing (frobeniusFixedSubring (PreTilt A p) p f) p :=
    perfectRing_frobeniusFixedSubring (PreTilt A p) p f c.f_ne_zero
  set Λ := WittVector p (frobeniusFixedSubring (PreTilt A p) p f)
  set G : Λ⟦X⟧ := (c.seriesEquiv hpA).symm (c.frobE n) with hG_def
  set U : Λ⟦X⟧ := (c.seriesEquiv hpA).symm (c.frobenius^[n] c.unitSeriesS)
  have hU_map : IsUnit (U.map (IsLocalRing.residue Λ)) := by
    have hU : IsUnit U := by
      simpa only [U, RingHom.coe_pow] using
        (c.isUnit_unitSeriesS.map (c.frobenius ^ n)).map (c.seriesEquiv hpA).symm
    exact hU.map (PowerSeries.map (IsLocalRing.residue Λ))
  have hG_map : G.map (IsLocalRing.residue Λ) =
      X ^ (p ^ n * c.e) * U.map (IsLocalRing.residue Λ) := by
    have hG_eq : G = X ^ (p ^ n * c.e) * U + (p : Λ⟦X⟧) := by
      simp only [G, U, c.frobE_eq n, map_add, map_mul, map_pow, map_natCast, c.seriesEquiv_symm_z]
    have hp_res : (p : (IsLocalRing.ResidueField Λ)⟦X⟧) = 0 := by
      simpa [map_natCast] using congrArg C
        ((IsLocalRing.residue_eq_zero_iff (p : Λ)).mpr (WittVector.irreducible p).not_isUnit)
    simp [hG_eq, hp_res]
  have hG_ne : G.map (IsLocalRing.residue Λ) ≠ 0 :=
    hG_map ▸ mul_ne_zero (pow_ne_zero _ X_ne_zero) hU_map.ne_zero
  have hG_ord : (G.map (IsLocalRing.residue Λ)).order.toNat = p ^ n * c.e := by
    rw [hG_map, PowerSeries.order_mul, PowerSeries.order_X_pow,
      PowerSeries.order_zero_of_isUnit hU_map, add_zero, ENat.toNat_natCast]
  have : IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ := by
    rw [(WittVector.irreducible p).maximalIdeal_eq]; infer_instance
  have h_iff (r : Polynomial Λ) : c.frobE n ∣ s - c.seriesEquiv hpA (r : Λ⟦X⟧) ↔
      ∃ q : Λ⟦X⟧, (c.seriesEquiv hpA).symm s = G * q + r := by
    rw [← map_dvd_iff (c.seriesEquiv hpA).symm, map_sub, RingEquiv.symm_apply_apply, ← hG_def,
      dvd_def]
    exact exists_congr fun _ ↦ sub_eq_iff_eq_add
  obtain ⟨q, r, H⟩ := PowerSeries.exists_isWeierstrassDivision ((c.seriesEquiv hpA).symm s) hG_ne
  refine ⟨⟨r, Polynomial.mem_degreeLT.mpr (hG_ord ▸ H.degree_lt)⟩,
    (h_iff r).mpr ⟨q, H.eq_mul_add⟩, fun r' hr' ↦ ?_⟩
  obtain ⟨q', hq'⟩ := (h_iff r'.val).mp hr'
  exact Subtype.ext
    (H.elim hG_ne ⟨hG_ord.symm ▸ Polynomial.mem_degreeLT.mp r'.property, hq'⟩).2.symm

/-- Every element of `c.S` is congruent modulo `c.frobE n` to a `Λ`-linear combination of
`1, z, …, z ^ (p ^ n * c.e - 1)`. -/
theorem exists_frobE_dvd_sub_sum_z_pow (hpA : (p : A) ≠ 0) (n : ℕ) (s : c.S) :
    ∃ w : Fin (p ^ n * c.e) → WittVector p (frobeniusFixedSubring (PreTilt A p) p f),
      c.frobE n ∣ s - ∑ i : Fin (p ^ n * c.e),
        c.seriesEquiv hpA (C (w i)) * ⟨c.z, c.z_mem_S⟩ ^ i.val := by
  obtain ⟨⟨r, hr⟩, hdvd⟩ := (c.existsUnique_frobE_dvd_sub hpA n s).exists
  refine ⟨fun i ↦ r.coeff i.val, ?_⟩
  have hpoly : r = ∑ i : Fin (p ^ n * c.e), Polynomial.C (r.coeff i) * Polynomial.X ^ (i : ℕ) :=
    ((Polynomial.sum_fin (fun i a ↦ Polynomial.C a * Polynomial.X ^ i) (by simp)
      (Polynomial.mem_degreeLT.mp hr)).trans r.sum_C_mul_X_pow_eq).symm
  have hser : c.seriesEquiv hpA (r : _⟦X⟧) = ∑ i : Fin (p ^ n * c.e),
      c.seriesEquiv hpA (C (r.coeff i.val)) * ⟨c.z, c.z_mem_S⟩ ^ i.val := by
    conv_lhs => rw [hpoly]
    -- View the polynomial-to-power-series coercion as the ring hom `coeToPowerSeries.ringHom`.
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [map_sum, map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X, c.seriesEquiv_X]
  rwa [← hser]

end Weierstrass

end TauCeti.Perfectoid.Chart
