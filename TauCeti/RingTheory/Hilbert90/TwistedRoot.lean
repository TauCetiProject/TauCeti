/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Algebra.Star.RootQuotient
public import TauCeti.RingTheory.Hilbert90.Profinite

import TauCeti.Algebra.Polynomial.Star
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Twisted polynomial roots over profinite rings with involution

Let `O` be a profinite commutative `StarRing` (`TauCeti.IsProfiniteRing O`) and `τ : O →+* O` a
ring endomorphism commuting with `star`, tame at a `star`-fixed level `m` with exponent `p`,
having an element `e` of trace `∑ i < p, (τ ^ i) e = 1`, and fixing an element `c` with `c - star c`
a unit. For a monic `τ`-fixed polynomial `Q : O[X]` with `a * Q + w * (1 + m • X) = 1` and
`Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))`, this file constructs polynomials `z, z' : O[X]`
whose congruence factors `1 + m • z` and `1 + m • z'` are inverse modulo `Q` and whose twisted norm
splits `1 + m • B` along `star` at every root `B` of `Q` satisfying `star B * (1 + m • B) = -B`.

## Main results

* `TauCeti.TameHilbert90.IsTameAtLevel.of_semiconj`: tameness transfers along a ring homomorphism.
* `TauCeti.TameHilbert90.exists_fixed_unit_mul_map_eq_self`: Hilbert's Theorem 90 along an
  involution of the fixed subring of a finite-order endomorphism of a profinite ring.
* `TauCeti.TameHilbert90.adjoinRootSkewInvolution`, `adjoinRootSkewInvolution_of`,
  `adjoinRootSkewInvolution_root`, `adjoinRootSkewInvolution_comp_self`: the skew-Cayley involution
  on `AdjoinRoot Q` sending `root Q ↦ -(root Q * mk Q w)`.
* `TauCeti.TameHilbert90.exists_adjoinRoot_twistedRoot`: constructs `z, z' : O[X]` in
  `AdjoinRoot Q` whose congruence factors are inverse and whose twisted norm splits `1 + m • X`.
* `TauCeti.TameHilbert90.exists_twistedRoot_of_dvd_comp_neg_mul`: evaluates the twisted roots at
  any root `B` of `Q` in an `O`-algebra `A` with compatible `star`, yielding `IsRootQuotient`.

## References

* P. Scholze, *The Langlands–Kottwitz approach for some simple Shimura varieties*, Invent. Math.
  192 (2013), Prop. 2.1 and Lemma 2.2.
* Adapted and generalized from `New.IsTwistedRoot` and `New.exists_isTwistedRoot_of_charpoly_eq`
  (`k = 1`) in `src/Lib/GaloisRep/Hilbert90/UnitaryGroups.lean` of
  [grh-lean](https://github.com/lsernau/grh-lean) (commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Finset Polynomial

namespace TauCeti.TameHilbert90

/-- Tameness at level `m` transfers along any ring homomorphism `f : R →+* S` intertwining `σ` with
an endomorphism `θ : S →+* S` satisfying `θ ^ p = 1`. -/
theorem IsTameAtLevel.of_semiconj {R S : Type*} [CommRing R] [CommRing S] {σ : R →+* R}
    {θ : S →+* S} {p : ℕ} {m : R} (h_tame : IsTameAtLevel σ p m) (f : R →+* S)
    (h_semi : θ.comp f = f.comp σ) (hθ : θ ^ p = 1) : IsTameAtLevel θ p (f m) where
  map_level := by rw [← RingHom.comp_apply, h_semi, RingHom.comp_apply, h_tame.map_level]
  exists_dvd_sum_range_pow_sub_one := by
    obtain ⟨e, he⟩ := h_tame.exists_dvd_sum_range_pow_sub_one
    refine ⟨f e, ?_⟩
    have hpow (k : ℕ) : (θ ^ k) (f e) = f ((σ ^ k) e) := by
      induction k with
      | zero => rfl
      | succ k ih => simpa only [pow_succ', RingHom.coe_mul, Function.comp_apply, ih,
          RingHom.comp_apply] using RingHom.congr_fun h_semi ((σ ^ k) e)
    simpa only [hpow, ← map_sum, ← map_one f, ← map_sub] using map_dvd f he
  pow_eq_one := hθ
  pos := h_tame.pos
  mem_of_forall_sub_mem i hi P _ hP := by
    have hpow (k : ℕ) (x : R) : (θ ^ k) (f x) = f ((σ ^ k) x) := by
      induction k with
      | zero => rfl
      | succ k ih => simpa only [pow_succ', RingHom.coe_mul, Function.comp_apply, ih,
          RingHom.comp_apply] using RingHom.congr_fun h_semi ((σ ^ k) x)
    exact h_tame.mem_of_forall_sub_mem hi (P.comap f) fun x ↦ by
      simpa only [Ideal.mem_comap, map_sub, ← hpow] using hP (f x)

/-- **Hilbert's Theorem 90 along an involution of a fixed subring.** Let `θ` and `ρ` be commuting
ring endomorphisms of a profinite commutative ring `R`, with `θ ^ p = 1`, an element `e` of trace
`∑ i < p, (θ ^ i) e = 1`, `ρ` an involution, and `γ` fixed by `θ` with `γ - ρ γ` a unit. For any
`θ`- and `ρ`-fixed level `m`, every `θ`-fixed unit `ξ` congruent to `1` modulo `m` with
`ξ * ρ ξ = 1` splits as `ξ * ρ g = g` for a `θ`-fixed unit `g` congruent to `1` modulo `m`. -/
theorem exists_fixed_unit_mul_map_eq_self {R : Type*} [CommRing R] [IsProfiniteRing R]
    {θ ρ : R →+* R} {p : ℕ} (hθ : θ ^ p = 1) {e : R} (he : ∑ i ∈ range p, (θ ^ i) e = 1)
    (hρρ : ρ.comp ρ = RingHom.id R) (h_comm : θ.comp ρ = ρ.comp θ) {γ : R} (hγ : θ γ = γ)
    (hγ_unit : IsUnit (γ - ρ γ)) {m : R} (hθm : θ m = m) (hρm : ρ m = m) {ξ : Rˣ}
    (hθξ : θ ξ = ξ) (hξ_one : m ∣ (ξ : R) - 1) (hξ_norm : (ξ : R) * ρ ξ = 1) :
    ∃ g : Rˣ, θ g = g ∧ m ∣ (g : R) - 1 ∧ (ξ : R) * ρ g = g := by
  let F := θ.eqLocus (RingHom.id R)
  have : IsProfiniteRing F := isProfiniteRing_eqLocus hθ he
  let r : F →+* F := ρ.restrict F F fun x (hx : θ x = x) ↦
    (RingHom.congr_fun h_comm x).trans (congrArg ρ hx)
  have hr (x : F) : (r x : R) = ρ x := RingHom.coe_restrict_apply _ _ _ _ x
  have hr_sq : r ^ 2 = 1 :=
    RingHom.ext fun x ↦ Subtype.ext (by simpa [sq, hr] using RingHom.congr_fun hρρ x)
  let mF : F := ⟨m, hθm⟩
  have hr_tame : IsTameAtLevel r 2 mF :=
    .of_sq_eq_one_of_isUnit_sub (x := ⟨γ, hγ⟩) hr_sq (.of_map F.subtype _ hγ_unit)
      (Subtype.ext (by simp [mF, hr, hρm]))
  obtain ⟨ξF, hξF⟩ := IsUnit.of_map F.subtype (⟨(ξ : R), hθξ⟩ : F) ξ.isUnit
  have hξ_sub : mF ∣ (ξF : F) - 1 := by
    obtain ⟨d, hd⟩ := hξ_one
    have hθ_sum (y : R) : θ (∑ i ∈ range p, (θ ^ i) y) = ∑ i ∈ range p, (θ ^ i) y := by
      have h1 : ∑ i ∈ range (p + 1), (θ ^ i) y = y + ∑ i ∈ range p, (θ ^ i) y := by
        rw [sum_range_succ, hθ, RingHom.coe_one, id_eq, add_comm]
      have h2 : ∑ i ∈ range (p + 1), (θ ^ i) y = y + ∑ i ∈ range p, θ ((θ ^ i) y) := by
        rw [sum_range_succ', pow_zero, RingHom.coe_one, id_eq, add_comm]
        congr 1; exact sum_congr rfl fun i _ ↦ by
          rw [pow_succ', RingHom.coe_mul, Function.comp_apply]
      rw [map_sum]; exact add_left_cancel (h2.symm.trans h1)
    refine ⟨⟨∑ i ∈ range p, (θ ^ i) (e * d), hθ_sum (e * d)⟩, Subtype.ext ?_⟩
    have hpow_m (i : ℕ) : (θ ^ i) m = m := by
      rw [RingHom.coe_pow]; exact Function.iterate_fixed hθm i
    have hpow_ξ (i : ℕ) : (θ ^ i) ((ξ : R) - 1) = (ξ : R) - 1 := by
      rw [RingHom.coe_pow]; exact Function.iterate_fixed (by rw [map_sub, hθξ, map_one]) i
    calc (ξF : F).val - 1 = (∑ i ∈ range p, (θ ^ i) e) * ((ξ : R) - 1) := by rw [he, one_mul, hξF]
      _ = ∑ i ∈ range p, (θ ^ i) e * (θ ^ i) (m * d) := by
          rw [sum_mul]; exact sum_congr rfl fun i _ ↦ by rw [← hd, hpow_ξ]
      _ = m * ∑ i ∈ range p, (θ ^ i) (e * d) := by
          rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [map_mul, map_mul, hpow_m]; ring
  have hξ_prod : ∏ i ∈ range 2, (r ^ i) (ξF : F) = 1 :=
    Subtype.ext (by simpa [prod_range_succ, hr, hξF] using hξ_norm)
  obtain ⟨g, hg_one, hg⟩ := hr_tame.exists_mul_map_eq_of_prod_eq_one_of_isProfiniteRing
    hξ_sub hξ_prod
  refine ⟨Units.map F.subtype.toMonoidHom g, g.val.property,
    by simpa [mF] using map_dvd F.subtype hg_one,
    by simpa [hr, hξF] using congrArg (fun u : Fˣ ↦ (u.val : R)) hg⟩

/-- The skew-Cayley involution on `AdjoinRoot Q` sending `of Q x ↦ of Q (star x)` and
`root Q ↦ -(root Q * mk Q w)`, where `Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))`. -/
noncomputable def adjoinRootSkewInvolution {O : Type*} [CommRing O] [StarRing O] {Q w : O[X]}
    (hQ_dvd : Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))) : AdjoinRoot Q →+* AdjoinRoot Q :=
  AdjoinRoot.lift ((AdjoinRoot.of Q).comp (starRingEnd O)) (AdjoinRoot.mk Q (-(X * w))) <| by
    rw [← Polynomial.eval₂_map]
    exact (AdjoinRoot.aeval_mk Q (Q.map (starRingEnd O)) (-(X * w))).trans
      (AdjoinRoot.mk_eq_zero.mpr hQ_dvd)

@[simp]
theorem adjoinRootSkewInvolution_of {O : Type*} [CommRing O] [StarRing O] {Q w : O[X]}
    (hQ_dvd : Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))) (x : O) :
    adjoinRootSkewInvolution hQ_dvd (AdjoinRoot.of Q x) = AdjoinRoot.of Q (star x) := by
  simp [adjoinRootSkewInvolution, starRingEnd_apply]

@[simp]
theorem adjoinRootSkewInvolution_root {O : Type*} [CommRing O] [StarRing O] {Q w : O[X]}
    (hQ_dvd : Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))) :
    adjoinRootSkewInvolution hQ_dvd (AdjoinRoot.root Q) =
      -(AdjoinRoot.root Q * AdjoinRoot.mk Q w) := by
  simp [adjoinRootSkewInvolution]

/-- `adjoinRootSkewInvolution` is an involution whenever `a * Q + w * (1 + m • X) = 1` and
`star m = m`. -/
theorem adjoinRootSkewInvolution_comp_self {O : Type*} [CommRing O] [StarRing O] {m : O}
    (hm_star : star m = m) {Q a w : O[X]} (hw : a * Q + w * (1 + m • X) = 1)
    (hQ_dvd : Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))) :
    (adjoinRootSkewInvolution hQ_dvd).comp (adjoinRootSkewInvolution hQ_dvd) =
      RingHom.id (AdjoinRoot Q) := by
  set ρ := adjoinRootSkewInvolution hQ_dvd
  have hw_mk : AdjoinRoot.mk Q w * (1 + AdjoinRoot.of Q m * AdjoinRoot.root Q) = 1 := by
    simpa [smul_eq_C_mul] using congrArg (AdjoinRoot.mk Q) hw
  have hρw : ρ (AdjoinRoot.mk Q w) * AdjoinRoot.mk Q w = 1 := by
    have h1 := congrArg ρ hw_mk
    simp only [map_mul, map_add, map_one, ρ, adjoinRootSkewInvolution_of,
      adjoinRootSkewInvolution_root, hm_star] at h1
    have h2 : 1 + AdjoinRoot.of Q m * -(AdjoinRoot.root Q * AdjoinRoot.mk Q w) =
        AdjoinRoot.mk Q w := by linear_combination -hw_mk
    rwa [h2] at h1
  refine AdjoinRoot.ringHom_ext (RingHom.ext fun x ↦ by simp [ρ]) ?_
  simp only [RingHom.comp_apply, RingHom.id_apply, ρ, adjoinRootSkewInvolution_root, map_neg,
    map_mul]
  linear_combination AdjoinRoot.root Q * hρw

/-- **Twisted polynomial roots inside `AdjoinRoot Q`.** Constructs `z, z' : O[X]` such that
`1 + m • z'` inverts `1 + m • z` modulo `Q`, and the twisted norm of `1 + m • z` splits
`1 + m • X` along `adjoinRootSkewInvolution hQ_dvd` in `AdjoinRoot Q`. -/
theorem exists_adjoinRoot_twistedRoot {O : Type*} [CommRing O] [StarRing O] [IsProfiniteRing O]
    {τ : O →+* O} {p : ℕ} {m : O} (h_tame : IsTameAtLevel τ p m) {e : O}
    (he : ∑ i ∈ range p, (τ ^ i) e = 1) (hτ_star : ∀ x : O, τ (star x) = star (τ x)) {c : O}
    (hc : τ c = c) (hc_unit : IsUnit (c - star c)) (hm_star : star m = m) {Q a w : O[X]}
    (hQ_monic : Q.Monic) (hQτ : Q.map τ = Q) (hw : a * Q + w * (1 + m • X) = 1)
    (hQ_dvd : Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))) :
    ∃ z z' : O[X], AdjoinRoot.mk Q ((1 + m • z') * (1 + m • z)) = 1 ∧
      (1 + AdjoinRoot.of Q m * AdjoinRoot.root Q) * adjoinRootSkewInvolution hQ_dvd
          (AdjoinRoot.mk Q (MonoidHom.twistedNorm (Polynomial.mapRingHom τ) p (1 + m • z))) =
        AdjoinRoot.mk Q (MonoidHom.twistedNorm (Polynomial.mapRingHom τ) p (1 + m • z)) := by
  have := hQ_monic.free_adjoinRoot; have := hQ_monic.finite_adjoinRoot
  have : IsProfiniteRing (AdjoinRoot Q) := IsProfiniteRing.of_free_of_finite O
  let θ : AdjoinRoot Q →+* AdjoinRoot Q := AdjoinRoot.map τ Q Q (by rw [hQτ])
  have hθ_of : θ.comp (AdjoinRoot.of Q) = (AdjoinRoot.of Q).comp τ :=
    RingHom.ext fun _ ↦ by simp [θ]
  have hθ_pow_of (k : ℕ) (x : O) : (θ ^ k) (AdjoinRoot.of Q x) = AdjoinRoot.of Q ((τ ^ k) x) := by
    induction k with
    | zero => rfl
    | succ k ih => simpa only [pow_succ', RingHom.coe_mul, Function.comp_apply, ih,
        RingHom.comp_apply] using RingHom.congr_fun hθ_of ((τ ^ k) x)
  have hθ_pow : θ ^ p = 1 := AdjoinRoot.ringHom_ext
    (RingHom.ext fun x ↦ by simp only [RingHom.comp_apply, hθ_pow_of, h_tame.pow_eq_one,
      RingHom.coe_one, id_eq])
    (by rw [RingHom.coe_pow, Function.iterate_fixed (by simp [θ]), RingHom.coe_one, id_eq])
  have hw_mk : AdjoinRoot.mk Q w * (1 + AdjoinRoot.of Q m * AdjoinRoot.root Q) = 1 := by
    simpa [smul_eq_C_mul] using congrArg (AdjoinRoot.mk Q) hw
  have hθw : θ (AdjoinRoot.mk Q w) = AdjoinRoot.mk Q w := left_inv_eq_right_inv
    (by simpa [θ, h_tame.map_level] using congrArg θ hw_mk) ((mul_comm _ _).trans hw_mk)
  let ξ : (AdjoinRoot Q)ˣ := Units.mkOfMulEqOne (1 + AdjoinRoot.of Q m * AdjoinRoot.root Q)
    (AdjoinRoot.mk Q w) (by rw [mul_comm, hw_mk])
  obtain ⟨g, hθg, hg_one, hg_rel⟩ := exists_fixed_unit_mul_map_eq_self hθ_pow
    (e := AdjoinRoot.of Q e) (by simp only [hθ_pow_of, ← map_sum, he, map_one])
    (adjoinRootSkewInvolution_comp_self hm_star hw hQ_dvd)
    (AdjoinRoot.ringHom_ext (RingHom.ext fun x ↦ by simp [θ, hτ_star]) (by simp [θ, hθw]))
    (γ := AdjoinRoot.of Q c) (by simp [θ, hc])
    (by simpa using hc_unit.map (AdjoinRoot.of Q))
    (m := AdjoinRoot.of Q m) (by simp [θ, h_tame.map_level]) (by simp [hm_star])
    (ξ := ξ) (by simp [ξ, θ, h_tame.map_level]) ⟨AdjoinRoot.root Q, by simp [ξ]⟩
    (by simp only [ξ, Units.val_mkOfMulEqOne, map_add, map_one, map_mul,
          adjoinRootSkewInvolution_of, adjoinRootSkewInvolution_root, hm_star]
        linear_combination -(AdjoinRoot.of Q m * AdjoinRoot.root Q) * hw_mk)
  obtain ⟨u, ⟨y, hy⟩, ⟨y', hy'⟩, hu_prod⟩ :=
    (h_tame.of_semiconj (AdjoinRoot.of Q) hθ_of hθ_pow).exists_prod_range_pow_eq_of_isProfiniteRing
      hθg hg_one
  obtain ⟨z, rfl⟩ := AdjoinRoot.mk_surjective y; obtain ⟨z', rfl⟩ := AdjoinRoot.mk_surjective y'
  have hu_eq : (u : AdjoinRoot Q) = AdjoinRoot.mk Q (1 + m • z) := by
    rw [eq_add_of_sub_eq' hy]; simp [smul_eq_C_mul]
  have hu'_eq : ((u⁻¹ : (AdjoinRoot Q)ˣ) : AdjoinRoot Q) = AdjoinRoot.mk Q (1 + m • z') := by
    rw [eq_add_of_sub_eq' hy']; simp [smul_eq_C_mul]
  have hg_eq : (g : AdjoinRoot Q) =
      AdjoinRoot.mk Q (MonoidHom.twistedNorm (Polynomial.mapRingHom τ) p (1 + m • z)) := by
    rw [← hu_prod, hu_eq, ← MonoidHom.twistedNorm_ringHom_eq_prod_pow]
    exact (MonoidHom.map_twistedNorm (AdjoinRoot.mk Q).toMonoidHom
      (fun q ↦ (AdjoinRoot.map_mk (by rw [hQτ]) q).symm) p (1 + m • z)).symm
  exact ⟨z, z', by rw [map_mul, ← hu'_eq, ← hu_eq, Units.inv_mul], by rwa [← hg_eq]⟩

/-- **Twisted polynomial roots evaluated at roots of `Q`.** Under the hypotheses of
`exists_adjoinRoot_twistedRoot`, at every root `B` of `Q` in any `O`-algebra `A` with compatible
`star`, `(1 + m • z') * (1 + m • z)` evaluates to `1`, and whenever `star B * (1 + m • B) = -B`,
the twisted norm of `1 + m • z` satisfies the root quotient identity `(1 + m • B) * star T = T`. -/
theorem exists_twistedRoot_of_dvd_comp_neg_mul {O : Type*} [CommRing O] [StarRing O]
    [IsProfiniteRing O] {τ : O →+* O} {p : ℕ} {m : O} (h_tame : IsTameAtLevel τ p m) {e : O}
    (he : ∑ i ∈ range p, (τ ^ i) e = 1) (hτ_star : ∀ x : O, τ (star x) = star (τ x)) {c : O}
    (hc : τ c = c) (hc_unit : IsUnit (c - star c)) (hm_star : star m = m) {Q a w : O[X]}
    (hQ_monic : Q.Monic) (hQτ : Q.map τ = Q) (hw : a * Q + w * (1 + m • X) = 1)
    (hQ_dvd : Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))) :
    ∃ z z' : O[X], ∀ ⦃A : Type*⦄ [Ring A] [StarRing A] [Algebra O A] [StarModule O A] ⦃B : A⦄,
      aeval B Q = 0 →
      aeval B ((1 + m • z') * (1 + m • z)) = 1 ∧
      (star B * (1 + m • B) = -B →
        IsRootQuotient (MonoidHom.twistedNorm (Polynomial.mapRingHom τ) p (1 + m • z))
          B (1 + m • B)) := by
  obtain ⟨z, z', hz_inv, hz_rel⟩ := exists_adjoinRoot_twistedRoot h_tame he hτ_star hc hc_unit
    hm_star hQ_monic hQτ hw hQ_dvd
  refine ⟨z, z', fun A _ _ _ _ B hB ↦ ?_⟩
  let ev : AdjoinRoot Q →ₐ[O] A := (AdjoinRoot.algHomEquiv A Q).symm ⟨B, hB⟩
  have hev (q : O[X]) : ev (AdjoinRoot.mk Q q) = aeval B q := by
    rw [AdjoinRoot.algHom_mk, AdjoinRoot.algHomEquiv_symm_apply_root]
  refine ⟨by rw [← hev, hz_inv, map_one], fun hB_rel ↦ ?_⟩
  have hwB : (1 + m • B) * aeval B w = 1 := by
    have h1 := congrArg (aeval B) (by rwa [mul_comm w] at hw : a * Q + (1 + m • X) * w = 1)
    simpa [hB] using h1
  have hstarB : star B = aeval B (-(X * w)) := by
    calc star B = star B * ((1 + m • B) * aeval B w) := by rw [hwB, mul_one]
      _ = (star B * (1 + m • B)) * aeval B w := by rw [mul_assoc]
      _ = aeval B (-(X * w)) := by rw [hB_rel, map_neg, map_mul, aeval_X, neg_mul]
  have hev_ρ (q : O[X]) : ev (adjoinRootSkewInvolution hQ_dvd (AdjoinRoot.mk Q q)) =
      star (aeval B q) := by
    have hρ_mk : adjoinRootSkewInvolution hQ_dvd (AdjoinRoot.mk Q q) =
        AdjoinRoot.mk Q ((q.map (starRingEnd O)).comp (-(X * w))) := by
      rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.hom_eval₂]
      simp only [AdjoinRoot.algebraMap_eq, adjoinRootSkewInvolution_root]
      have hcomp : (adjoinRootSkewInvolution hQ_dvd).comp (AdjoinRoot.of Q) =
          (AdjoinRoot.of Q).comp (starRingEnd O) := RingHom.ext fun x ↦ by simp [starRingEnd_apply]
      rw [hcomp, ← Polynomial.eval₂_map, ← AdjoinRoot.mk_X, ← map_mul, ← map_neg]
      exact AdjoinRoot.aeval_mk Q (q.map (starRingEnd O)) (-(X * w))
    rw [hρ_mk, hev, aeval_comp, ← hstarB, ← star_aeval]
  have hval := congrArg ev hz_rel
  rw [map_mul, hev_ρ, hev] at hval
  rw [isRootQuotient_iff]
  simpa [ev, AdjoinRoot.algHomEquiv_symm_apply_root, Algebra.smul_def, ← AdjoinRoot.algebraMap_eq,
    AlgHom.commutes] using hval

end TauCeti.TameHilbert90
