/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Algebra.Star.RootQuotient
public import TauCeti.RingTheory.AdjoinRoot.Basic
public import TauCeti.RingTheory.Hilbert90.Profinite

import TauCeti.Algebra.Polynomial.Star
import TauCeti.RingTheory.AdjoinRoot.Automorphism

/-!
# Skew-Cayley lifts and twisted norm splittings over profinite star rings

Let `O` be a profinite commutative `StarRing` (`TauCeti.IsProfiniteRing O`) and `τ : O →+* O` a
ring endomorphism commuting with `star`, tame at a `star`-fixed level `m` with exponent `p`,
having an element `e` of trace `∑ i < p, (τ ^ i) e = 1`, and fixing an element `c` with `c - star c`
a unit. For a monic `τ`-fixed polynomial `Q : O[X]` with `a * Q + w * (1 + m • X) = 1` and
`Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))`, this file proves that the skew-Cayley lift
`AdjoinRoot.liftMap hQ_dvd` on `AdjoinRoot Q` sending `root Q ↦ -(root Q * mk Q w)` is an
involution, and constructs polynomials `z, z' : O[X]` whose congruence factors `1 + m • z` and
`1 + m • z'` are inverse modulo `Q` and whose twisted norm splits `1 + m • B` along `star` at every
root `B` of `Q` satisfying `star B * (1 + m • B) = -B`.

## Main results

* `TauCeti.TameHilbert90.liftMap_starRingEnd_neg_mul_comp_self`: involutivity of the skew-Cayley
  lift `AdjoinRoot.liftMap hQ_dvd` on `AdjoinRoot Q`.
* `TauCeti.TameHilbert90.exists_mk_mul_eq_one_and_mul_map_mk_twistedNorm_eq`: constructs
  `z, z' : O[X]` whose congruence factors are inverse in `AdjoinRoot Q` and whose twisted norm
  splits `1 + of Q m * root Q` along `adjoinRootLiftStarNegMul hQ_dvd`.
* `TauCeti.TameHilbert90.exists_aeval_mul_eq_one_and_isRootQuotient_twistedNorm`: evaluates the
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

/-- The skew-Cayley lift `AdjoinRoot.liftMap hQ_dvd` sending `of Q x ↦ of Q (star x)` and
`root Q ↦ -(root Q * mk Q w)` is an involution whenever `a * Q + w * (1 + m • X) = 1` and
`star m = m`. -/
theorem liftMap_starRingEnd_neg_mul_comp_self {O : Type*} [CommRing O] [StarRing O] {m : O}
    (hm_star : star m = m) {Q a w : O[X]} (hw : a * Q + w * (1 + m • X) = 1)
    (hQ_dvd : Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))) :
    (AdjoinRoot.liftMap hQ_dvd).comp (AdjoinRoot.liftMap hQ_dvd) =
      RingHom.id (AdjoinRoot Q) := by
  set ρ := AdjoinRoot.liftMap hQ_dvd
  have hw_mk : AdjoinRoot.mk Q w * (1 + AdjoinRoot.of Q m * AdjoinRoot.root Q) = 1 := by
    simpa [smul_eq_C_mul] using AdjoinRoot.mk_mul_mk_eq_one_of_add_mul_eq_one hw
  have hρw : ρ (AdjoinRoot.mk Q w) * AdjoinRoot.mk Q w = 1 := by
    have h1 := congrArg ρ hw_mk
    simp only [map_mul, map_add, map_one, ρ, AdjoinRoot.liftMap_of, AdjoinRoot.liftMap_root,
      starRingEnd_apply, hm_star, map_neg, AdjoinRoot.mk_X] at h1
    have h2 : 1 + AdjoinRoot.of Q m * -(AdjoinRoot.root Q * AdjoinRoot.mk Q w) =
        AdjoinRoot.mk Q w := by linear_combination -hw_mk
    rwa [h2] at h1
  refine AdjoinRoot.ringHom_ext (RingHom.ext fun x ↦ by simp [ρ, starRingEnd_apply]) ?_
  simp only [RingHom.comp_apply, RingHom.id_apply, ρ, AdjoinRoot.liftMap_root, map_neg, map_mul,
    AdjoinRoot.mk_X]
  linear_combination AdjoinRoot.root Q * hρw

/-- **Twisted norm splitting inside `AdjoinRoot Q`.** Constructs `z, z' : O[X]` such that
`1 + m • z'` inverts `1 + m • z` modulo `Q`, and the twisted norm of `1 + m • z` splits
`1 + of Q m * root Q` along `AdjoinRoot.liftMap hQ_dvd` in `AdjoinRoot Q`. -/
theorem exists_mk_mul_eq_one_and_mul_map_mk_twistedNorm_eq {O : Type*} [CommRing O] [StarRing O]
    [IsProfiniteRing O] {τ : O →+* O} {p : ℕ} {m : O} (h_tame : IsTameAtLevel τ p m) {e : O}
    (he : ∑ i ∈ range p, (τ ^ i) e = 1) (hτ_star : ∀ x : O, τ (star x) = star (τ x)) {c : O}
    (hc : τ c = c) (hc_unit : IsUnit (c - star c)) (hm_star : star m = m) {Q a w : O[X]}
    (hQ_monic : Q.Monic) (hQτ : Q.map τ = Q) (hw : a * Q + w * (1 + m • X) = 1)
    (hQ_dvd : Q ∣ (Q.map (starRingEnd O)).comp (-(X * w))) :
    ∃ z z' : O[X], AdjoinRoot.mk Q ((1 + m • z') * (1 + m • z)) = 1 ∧
      (1 + AdjoinRoot.of Q m * AdjoinRoot.root Q) * AdjoinRoot.liftMap hQ_dvd
          (AdjoinRoot.mk Q (MonoidHom.twistedNorm (Polynomial.mapRingHom τ) p (1 + m • z))) =
        AdjoinRoot.mk Q (MonoidHom.twistedNorm (Polynomial.mapRingHom τ) p (1 + m • z)) := by
  have : IsProfiniteRing (AdjoinRoot Q) := IsProfiniteRing.adjoinRoot_of_monic hQ_monic
  let θ : AdjoinRoot Q →+* AdjoinRoot Q := AdjoinRoot.map τ Q Q (dvd_of_eq hQτ.symm)
  have hθ_of : θ.comp (AdjoinRoot.of Q) = (AdjoinRoot.of Q).comp τ :=
    RingHom.ext fun _ ↦ by simp [θ]
  have hθ_pow : θ ^ p = 1 := AdjoinRoot.map_pow_eq_one h_tame.pow_eq_one hQτ
  have hw_mk : AdjoinRoot.mk Q w * (1 + AdjoinRoot.of Q m * AdjoinRoot.root Q) = 1 := by
    simpa [smul_eq_C_mul] using AdjoinRoot.mk_mul_mk_eq_one_of_add_mul_eq_one hw
  have hθw : θ (AdjoinRoot.mk Q w) = AdjoinRoot.mk Q w := left_inv_eq_right_inv
    (by simpa [θ, h_tame.map_level] using congrArg θ hw_mk) ((mul_comm _ _).trans hw_mk)
  let ξ : (AdjoinRoot Q)ˣ := Units.mkOfMulEqOne (1 + AdjoinRoot.of Q m * AdjoinRoot.root Q)
    (AdjoinRoot.mk Q w) (by rw [mul_comm, hw_mk])
  obtain ⟨g, hθg, hg_one, hg_rel⟩ := exists_fixed_unit_mul_map_eq_self hθ_pow
    (e := AdjoinRoot.of Q e) (by rw [AdjoinRoot.sum_map_pow_of hQτ, he, map_one])
    (liftMap_starRingEnd_neg_mul_comp_self hm_star hw hQ_dvd)
    (AdjoinRoot.ringHom_ext (RingHom.ext fun x ↦ by simp [θ, starRingEnd_apply, hτ_star])
      (by simp [θ, hθw]))
    (γ := AdjoinRoot.of Q c) (by simp [θ, hc])
    (by simpa [starRingEnd_apply] using hc_unit.map (AdjoinRoot.of Q))
    (m := AdjoinRoot.of Q m) (by simp [θ, h_tame.map_level])
    (by simp [starRingEnd_apply, hm_star])
    (ξ := ξ) (by simp [ξ, θ, h_tame.map_level]) ⟨AdjoinRoot.root Q, by simp [ξ]⟩
    (by simp only [ξ, Units.val_mkOfMulEqOne, map_add, map_one, map_mul, map_neg,
          AdjoinRoot.liftMap_of, AdjoinRoot.liftMap_root, AdjoinRoot.mk_X, starRingEnd_apply,
          hm_star]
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
theorem exists_aeval_mul_eq_one_and_isRootQuotient_twistedNorm {O : Type*} [CommRing O] [StarRing O]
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
  refine ⟨by rw [← AdjoinRoot.algHomEquiv_symm_apply_mk ⟨B, hB⟩, hz_inv, map_one], fun hB_rel ↦ ?_⟩
  have hwB : (1 + m • B) * aeval B w = 1 := by
    have h1 := congrArg (aeval B) (by rwa [mul_comm w] at hw : a * Q + (1 + m • X) * w = 1)
    simpa [hB] using h1
  have hstarB : star B = aeval B (-(X * w)) := by
    calc star B = star B * ((1 + m • B) * aeval B w) := by rw [hwB, mul_one]
      _ = (star B * (1 + m • B)) * aeval B w := by rw [mul_assoc]
      _ = aeval B (-(X * w)) := by rw [hB_rel, map_neg, map_mul, aeval_X, neg_mul]
  have hev_ρ (q : O[X]) : ev (AdjoinRoot.liftMap hQ_dvd (AdjoinRoot.mk Q q)) =
      star (aeval B q) := by
    rw [AdjoinRoot.liftMap_mk, AdjoinRoot.algHomEquiv_symm_apply_mk, aeval_comp, ← hstarB,
      ← star_aeval]
  have h1m : ev (1 + AdjoinRoot.of Q m * AdjoinRoot.root Q) = 1 + m • B := by
    have hmk : 1 + AdjoinRoot.of Q m * AdjoinRoot.root Q = AdjoinRoot.mk Q (1 + m • X) := by
      simp [smul_eq_C_mul]
    rw [hmk, AdjoinRoot.algHomEquiv_symm_apply_mk, map_add, map_one, map_smul, aeval_X]
  have hval := congrArg ev hz_rel
  rw [map_mul, h1m, hev_ρ, AdjoinRoot.algHomEquiv_symm_apply_mk] at hval
  exact isRootQuotient_iff.mpr hval

end TauCeti.TameHilbert90
