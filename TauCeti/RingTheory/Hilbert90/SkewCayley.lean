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
# Skew-Cayley lifts and twisted norm splittings over profinite star rings

Let `O` be a profinite commutative `StarRing` (`TauCeti.IsProfiniteRing O`) and `τ : O →+* O` a
ring endomorphism commuting with `star`, tame at a `star`-fixed level `m` with exponent `p`,
having an element `e` of trace `∑ i < p, (τ ^ i) e = 1`, and fixing an element `c` with `c - star c`
a unit. For a monic `τ`-fixed polynomial `Q : O[X]` with `a * Q + w * (1 + m • X) = 1` and
`Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))`, this file defines the skew-Cayley ring endomorphism
`adjoinRootLiftStarNegMul` on `AdjoinRoot Q` sending `root Q ↦ -(root Q * mk Q w)`, proves it is an
involution, and constructs polynomials `z, z' : O[X]` whose congruence factors `1 + m • z` and
`1 + m • z'` are inverse modulo `Q` and whose twisted norm splits `1 + m • B` along `star` at every
root `B` of `Q` satisfying `star B * (1 + m • B) = -B`.

## Main results

* `TauCeti.TameHilbert90.adjoinRoot_mk_mul_one_add_of_mul_root`: `a * Q + w * (1 + m • X) = 1`
  implies `mk Q w * (1 + of Q m * root Q) = 1` in `AdjoinRoot Q`.
* `TauCeti.TameHilbert90.adjoinRootLiftStarNegMul`, `adjoinRootLiftStarNegMul_of`,
  `adjoinRootLiftStarNegMul_root`, `adjoinRootLiftStarNegMul_comp_of`,
  `adjoinRootLiftStarNegMul_mk`, `adjoinRootLiftStarNegMul_comp_self`: the skew-Cayley lift on
  `AdjoinRoot Q`, its characterizing lemmas, and involutivity.
* `TauCeti.TameHilbert90.exists_mk_mul_eq_one_and_mul_map_mk_twistedNorm_eq`: constructs
  `z, z' : O[X]` whose congruence factors are inverse in `AdjoinRoot Q` and whose twisted norm
  splits `1 + of Q m * root Q` along `adjoinRootLiftStarNegMul hQ_dvd`.
* `TauCeti.TameHilbert90.exists_isRootQuotient_twistedNorm_of_aeval_eq_zero`: evaluates the
  resulting polynomials at any root `B` of `Q` in an `O`-algebra `A` with compatible `star`,
  yielding `IsRootQuotient`.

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

/-- A Bézout relation `a * Q + w * (1 + m • X) = 1` makes `AdjoinRoot.mk Q w` a left inverse of
`1 + AdjoinRoot.of Q m * AdjoinRoot.root Q` in `AdjoinRoot Q`. -/
theorem adjoinRoot_mk_mul_one_add_of_mul_root {O : Type*} [CommRing O] {m : O} {Q a w : O[X]}
    (hw : a * Q + w * (1 + m • X) = 1) :
    AdjoinRoot.mk Q w * (1 + AdjoinRoot.of Q m * AdjoinRoot.root Q) = 1 := by
  simpa [smul_eq_C_mul] using congrArg (AdjoinRoot.mk Q) hw

/-- The ring endomorphism of `AdjoinRoot Q` sending `of Q x ↦ of Q (star x)` and
`root Q ↦ -(root Q * mk Q w)`, defined whenever `Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))`. -/
noncomputable def adjoinRootLiftStarNegMul {O : Type*} [CommRing O] [StarRing O] {Q w : O[X]}
    (hQ_dvd : Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))) : AdjoinRoot Q →+* AdjoinRoot Q :=
  AdjoinRoot.lift ((AdjoinRoot.of Q).comp (starRingEnd O)) (AdjoinRoot.mk Q (-(X * w))) <| by
    rw [← Polynomial.eval₂_map]
    exact (AdjoinRoot.aeval_mk Q (Q.map (starRingEnd O)) (-(X * w))).trans
      (AdjoinRoot.mk_eq_zero.mpr hQ_dvd)

/-- `adjoinRootLiftStarNegMul` acts on scalars via `star`. -/
@[simp]
theorem adjoinRootLiftStarNegMul_of {O : Type*} [CommRing O] [StarRing O] {Q w : O[X]}
    (hQ_dvd : Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))) (x : O) :
    adjoinRootLiftStarNegMul hQ_dvd (AdjoinRoot.of Q x) = AdjoinRoot.of Q (star x) := by
  simp [adjoinRootLiftStarNegMul, starRingEnd_apply]

/-- `adjoinRootLiftStarNegMul` sends `AdjoinRoot.root Q` to
`-(AdjoinRoot.root Q * AdjoinRoot.mk Q w)`. -/
@[simp]
theorem adjoinRootLiftStarNegMul_root {O : Type*} [CommRing O] [StarRing O] {Q w : O[X]}
    (hQ_dvd : Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))) :
    adjoinRootLiftStarNegMul hQ_dvd (AdjoinRoot.root Q) =
      -(AdjoinRoot.root Q * AdjoinRoot.mk Q w) := by
  simp [adjoinRootLiftStarNegMul]

/-- `adjoinRootLiftStarNegMul` intertwines `AdjoinRoot.of Q` with `starRingEnd O`. -/
theorem adjoinRootLiftStarNegMul_comp_of {O : Type*} [CommRing O] [StarRing O] {Q w : O[X]}
    (hQ_dvd : Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))) :
    (adjoinRootLiftStarNegMul hQ_dvd).comp (AdjoinRoot.of Q) =
      (AdjoinRoot.of Q).comp (starRingEnd O) :=
  RingHom.ext fun x ↦ by simp [starRingEnd_apply]

/-- Action of `adjoinRootLiftStarNegMul` on `AdjoinRoot.mk Q q`. -/
@[simp]
theorem adjoinRootLiftStarNegMul_mk {O : Type*} [CommRing O] [StarRing O] {Q w : O[X]}
    (hQ_dvd : Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))) (q : O[X]) :
    adjoinRootLiftStarNegMul hQ_dvd (AdjoinRoot.mk Q q) =
      AdjoinRoot.mk Q ((q.map (starRingEnd O)).comp (-(X * w))) := by
  rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.hom_eval₂]
  simp only [AdjoinRoot.algebraMap_eq, adjoinRootLiftStarNegMul_root]
  rw [adjoinRootLiftStarNegMul_comp_of, ← Polynomial.eval₂_map, ← AdjoinRoot.mk_X, ← map_mul,
    ← map_neg]
  exact AdjoinRoot.aeval_mk Q (q.map (starRingEnd O)) (-(X * w))

/-- `adjoinRootLiftStarNegMul` is an involution whenever `a * Q + w * (1 + m • X) = 1` and
`star m = m`. -/
theorem adjoinRootLiftStarNegMul_comp_self {O : Type*} [CommRing O] [StarRing O] {m : O}
    (hm_star : star m = m) {Q a w : O[X]} (hw : a * Q + w * (1 + m • X) = 1)
    (hQ_dvd : Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))) :
    (adjoinRootLiftStarNegMul hQ_dvd).comp (adjoinRootLiftStarNegMul hQ_dvd) =
      RingHom.id (AdjoinRoot Q) := by
  set ρ := adjoinRootLiftStarNegMul hQ_dvd
  have hw_mk := adjoinRoot_mk_mul_one_add_of_mul_root hw
  have hρw : ρ (AdjoinRoot.mk Q w) * AdjoinRoot.mk Q w = 1 := by
    have h1 := congrArg ρ hw_mk
    simp only [map_mul, map_add, map_one, ρ, adjoinRootLiftStarNegMul_of,
      adjoinRootLiftStarNegMul_root, hm_star] at h1
    have h2 : 1 + AdjoinRoot.of Q m * -(AdjoinRoot.root Q * AdjoinRoot.mk Q w) =
        AdjoinRoot.mk Q w := by linear_combination -hw_mk
    rwa [h2] at h1
  refine AdjoinRoot.ringHom_ext (RingHom.ext fun x ↦ by simp [ρ]) ?_
  simp only [RingHom.comp_apply, RingHom.id_apply, ρ, adjoinRootLiftStarNegMul_root, map_neg,
    map_mul]
  linear_combination AdjoinRoot.root Q * hρw

/-- **Twisted norm splitting inside `AdjoinRoot Q`.** Constructs `z, z' : O[X]` such that
`1 + m • z'` inverts `1 + m • z` modulo `Q`, and the twisted norm of `1 + m • z` splits
`1 + of Q m * root Q` along `adjoinRootLiftStarNegMul hQ_dvd` in `AdjoinRoot Q`. -/
theorem exists_mk_mul_eq_one_and_mul_map_mk_twistedNorm_eq {O : Type*} [CommRing O] [StarRing O]
    [IsProfiniteRing O] {τ : O →+* O} {p : ℕ} {m : O} (h_tame : IsTameAtLevel τ p m) {e : O}
    (he : ∑ i ∈ range p, (τ ^ i) e = 1) (hτ_star : ∀ x : O, τ (star x) = star (τ x)) {c : O}
    (hc : τ c = c) (hc_unit : IsUnit (c - star c)) (hm_star : star m = m) {Q a w : O[X]}
    (hQ_monic : Q.Monic) (hQτ : Q.map τ = Q) (hw : a * Q + w * (1 + m • X) = 1)
    (hQ_dvd : Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))) :
    ∃ z z' : O[X], AdjoinRoot.mk Q ((1 + m • z') * (1 + m • z)) = 1 ∧
      (1 + AdjoinRoot.of Q m * AdjoinRoot.root Q) * adjoinRootLiftStarNegMul hQ_dvd
          (AdjoinRoot.mk Q (MonoidHom.twistedNorm (Polynomial.mapRingHom τ) p (1 + m • z))) =
        AdjoinRoot.mk Q (MonoidHom.twistedNorm (Polynomial.mapRingHom τ) p (1 + m • z)) := by
  have := hQ_monic.free_adjoinRoot; have := hQ_monic.finite_adjoinRoot
  have : IsProfiniteRing (AdjoinRoot Q) := IsProfiniteRing.of_free_of_finite O
  let θ : AdjoinRoot Q →+* AdjoinRoot Q := AdjoinRoot.map τ Q Q (by rw [hQτ])
  have hθ_of : θ.comp (AdjoinRoot.of Q) = (AdjoinRoot.of Q).comp τ :=
    RingHom.ext fun _ ↦ by simp [θ]
  have hθ_pow_of (k : ℕ) (x : O) : (θ ^ k) (AdjoinRoot.of Q x) = AdjoinRoot.of Q ((τ ^ k) x) :=
    RingHom.congr_fun (pow_comp_of_comp_eq hθ_of k) x
  have hθ_pow : θ ^ p = 1 := AdjoinRoot.ringHom_ext
    (RingHom.ext fun x ↦ by simp only [RingHom.comp_apply, hθ_pow_of, h_tame.pow_eq_one,
      RingHom.coe_one, id_eq])
    (by rw [RingHom.coe_pow, Function.iterate_fixed (by simp [θ]), RingHom.coe_one, id_eq])
  have hw_mk := adjoinRoot_mk_mul_one_add_of_mul_root hw
  have hθw : θ (AdjoinRoot.mk Q w) = AdjoinRoot.mk Q w := left_inv_eq_right_inv
    (by simpa [θ, h_tame.map_level] using congrArg θ hw_mk) ((mul_comm _ _).trans hw_mk)
  let ξ : (AdjoinRoot Q)ˣ := Units.mkOfMulEqOne (1 + AdjoinRoot.of Q m * AdjoinRoot.root Q)
    (AdjoinRoot.mk Q w) (by rw [mul_comm, hw_mk])
  obtain ⟨g, hθg, hg_one, hg_rel⟩ := exists_fixed_unit_mul_map_eq_self hθ_pow
    (e := AdjoinRoot.of Q e) (by simp only [hθ_pow_of, ← map_sum, he, map_one])
    (adjoinRootLiftStarNegMul_comp_self hm_star hw hQ_dvd)
    (AdjoinRoot.ringHom_ext (RingHom.ext fun x ↦ by simp [θ, hτ_star]) (by simp [θ, hθw]))
    (γ := AdjoinRoot.of Q c) (by simp [θ, hc])
    (by simpa using hc_unit.map (AdjoinRoot.of Q))
    (m := AdjoinRoot.of Q m) (by simp [θ, h_tame.map_level]) (by simp [hm_star])
    (ξ := ξ) (by simp [ξ, θ, h_tame.map_level]) ⟨AdjoinRoot.root Q, by simp [ξ]⟩
    (by simp only [ξ, Units.val_mkOfMulEqOne, map_add, map_one, map_mul,
          adjoinRootLiftStarNegMul_of, adjoinRootLiftStarNegMul_root, hm_star]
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

/-- **Twisted norm root quotients at roots of `Q`.** Under the hypotheses of
`exists_mk_mul_eq_one_and_mul_map_mk_twistedNorm_eq`, at every root `B` of `Q` in any `O`-algebra
`A` with compatible `star`, `(1 + m • z') * (1 + m • z)` evaluates to `1`, and whenever
`star B * (1 + m • B) = -B`, the twisted norm of `1 + m • z` satisfies the root quotient identity
`(1 + m • B) * star T = T`. -/
theorem exists_isRootQuotient_twistedNorm_of_aeval_eq_zero {O : Type*} [CommRing O] [StarRing O]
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
  obtain ⟨z, z', hz_inv, hz_rel⟩ := exists_mk_mul_eq_one_and_mul_map_mk_twistedNorm_eq
    h_tame he hτ_star hc hc_unit hm_star hQ_monic hQτ hw hQ_dvd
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
  have hev_ρ (q : O[X]) : ev (adjoinRootLiftStarNegMul hQ_dvd (AdjoinRoot.mk Q q)) =
      star (aeval B q) := by
    rw [adjoinRootLiftStarNegMul_mk, hev, aeval_comp, ← hstarB, ← star_aeval]
  have hval := congrArg ev hz_rel
  rw [map_mul, hev_ρ, hev] at hval
  rw [isRootQuotient_iff]
  simpa [ev, AdjoinRoot.algHomEquiv_symm_apply_root, Algebra.smul_def, ← AdjoinRoot.algebraMap_eq,
    AlgHom.commutes] using hval

end TauCeti.TameHilbert90
