/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import TauCeti.Algebra.DirectSum.Comap
public import TauCeti.AlgebraicGeometry.WeilDivisor.Dedekind.Basic
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Ramification-weighted restriction of residue direct sums

Let `B` be a Dedekind domain, integral over a domain `A` with injective algebra map. Every height
one prime `w` of `B` lies over the height one prime `under A w` of `A`, with ramification index
`e(w/v)`, and only finitely many `w` lie over a given `v`. For families `M v` indexed by the
primes of `A` and `N w` indexed by those of `B`, together with additive maps
`res w : M (under A w) →+ N w`, `TauCeti.ramifiedResiduePullback res` is the additive map
`(⨁ v, M v) →+ ⨁ w, N w` whose `w`-coordinate is `e(w/v) • res w (x v)` for `v = under A w`.

When `M v` and `N w` are the `K`-groups of the residue fields and `res w` is restriction along
the residue field extension, this is the restriction map between the residue terms of the
localization sequences of `A` and `B` (Weibel, Remark III.6.3.1): a uniformizer at `v` has
order `e(w/v)` at `w`, so the ramification index, not the residue degree, is the weight. The
`K`-groups themselves are not used here; the construction and its laws hold for arbitrary
families. What is proved here about the boundary is degree one, with residue groups `K₀ = ℤ`
and the order of vanishing as boundary: for fraction fields `K` of `A` and `L` of `B`,
`TauCeti.ramifiedResiduePullback_principalDivisor` says the weighted pullback of the divisor of
`x : Kˣ` is the divisor of `x` in `L`.

## Main definitions

* `TauCeti.ramifiedResiduePullback`: the ramification-weighted pullback, a special case of
  `DirectSum.comap` along `HeightOneSpectrum.under A`.

## Main results

* `TauCeti.ramifiedResiduePullback_apply`, `TauCeti.ramifiedResiduePullback_of`,
  `TauCeti.ramifiedResiduePullback_of_of_ne`: the coordinate formula, and its value on a single
  summand at `v`: `e(w/v)` times residue restriction at the primes `w` over `v`, and zero at the
  others.
* `TauCeti.ramifiedResiduePullback_unique`: these single-summand values determine the map.
* `TauCeti.ramifiedResiduePullback_self`: for the identity extension every weight is one.
* `TauCeti.ramifiedResiduePullback_tower_apply`: in a tower the weights multiply and the residue
  restrictions compose.
* `TauCeti.AlgebraicGeometry.WeilDivisor.adicOrd_unitsMap_algebraMap`: the order at `w` of an
  element of `K` is `e(w/v)` times its order at `v`.
* `TauCeti.ramifiedResiduePullback_principalDivisor`: in degree one with integer coefficients
  the map carries principal divisors of `K` to principal divisors of `L`.

## References

* C. A. Weibel, *The K-book*, Remark III.6.3.1 and V.6.6.3–6.6.4.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum DirectSum

namespace TauCeti

section Pullback

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Algebra.IsIntegral A B] [FaithfulSMul A B]
  {M : HeightOneSpectrum A → Type*} {N : HeightOneSpectrum B → Type*}
  [∀ v, AddCommMonoid (M v)] [∀ w, AddCommMonoid (N w)]

/-- **Ramification-weighted restriction.** For additive maps `res w : M (under A w) →+ N w`,
the additive map `(⨁ v, M v) →+ ⨁ w, N w` whose `w`-coordinate is
`e(w/v) • res w (x v)` with `v = under A w` and `e(w/v)` the ramification index of `w` over
`A` (`TauCeti.ramifiedResiduePullback_apply`). The output has finite support because only
finitely many primes of `B` lie over each prime of `A`. -/
noncomputable def ramifiedResiduePullback (res : ∀ w : HeightOneSpectrum B, M (w.under A) →+ N w) :
    (⨁ v, M v) →+ ⨁ w, N w :=
  DirectSum.comap (under A) (tendsto_under_cofinite A B) fun w ↦ w.asIdeal.ramificationIdx A • res w

/-- The `w`-coordinate of `TauCeti.ramifiedResiduePullback res x` is the ramification index of
`w` over `A` times `res w` applied to the coordinate of `x` at the prime under `w`. -/
@[simp]
theorem ramifiedResiduePullback_apply (res : ∀ w : HeightOneSpectrum B, M (w.under A) →+ N w)
    (x : ⨁ v, M v) (w : HeightOneSpectrum B) :
    ramifiedResiduePullback res x w = w.asIdeal.ramificationIdx A • res w (x (w.under A)) := by
  simp [ramifiedResiduePullback]

/-- On a single summand at the prime `under A w`, the `w`-coordinate of
`TauCeti.ramifiedResiduePullback res` is the ramification index of `w` over `A` times residue
restriction. -/
theorem ramifiedResiduePullback_of [DecidableEq (HeightOneSpectrum A)]
    (res : ∀ w : HeightOneSpectrum B, M (w.under A) →+ N w)
    (w : HeightOneSpectrum B) (b : M (w.under A)) :
    ramifiedResiduePullback res (of M (w.under A) b) w = w.asIdeal.ramificationIdx A • res w b := by
  simp

/-- On a single summand at `v`, the coordinate of `TauCeti.ramifiedResiduePullback res` at a
prime `w` not lying over `v` vanishes. -/
theorem ramifiedResiduePullback_of_of_ne [DecidableEq (HeightOneSpectrum A)]
    (res : ∀ w : HeightOneSpectrum B, M (w.under A) →+ N w)
    {v : HeightOneSpectrum A} {w : HeightOneSpectrum B} (hw : w.under A ≠ v) (b : M v) :
    ramifiedResiduePullback res (of M v b) w = 0 := by
  simp [of_eq_of_ne _ _ _ hw]

/-- **Uniqueness of the ramification-weighted restriction.** An additive map with the
single-summand values of `TauCeti.ramifiedResiduePullback_of` and
`TauCeti.ramifiedResiduePullback_of_of_ne` is `TauCeti.ramifiedResiduePullback res`. -/
theorem ramifiedResiduePullback_unique [DecidableEq (HeightOneSpectrum A)]
    (res : ∀ w : HeightOneSpectrum B, M (w.under A) →+ N w)
    (G : (⨁ v, M v) →+ ⨁ w, N w)
    (hG : ∀ w (b : M (w.under A)), G (of M (w.under A) b) w = w.asIdeal.ramificationIdx A • res w b)
    (hG' : ∀ v (b : M v) w, w.under A ≠ v → G (of M v b) w = 0) :
    G = ramifiedResiduePullback res :=
  comap_unique _ G hG hG'

end Pullback

section Self

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {M N : HeightOneSpectrum A → Type*} [∀ v, AddCommMonoid (M v)] [∀ v, AddCommMonoid (N v)]

/-- **Identity extensions.** For the identity extension of `A` every ramification index is one,
so `TauCeti.ramifiedResiduePullback res` is the unweighted pullback of `res` along contraction
`HeightOneSpectrum.under A`. -/
theorem ramifiedResiduePullback_self
    (res : ∀ w : HeightOneSpectrum A, M (w.under A) →+ N w) :
    ramifiedResiduePullback res = comap (under A) (tendsto_under_cofinite A A) res := by
  ext x w
  rw [ramifiedResiduePullback_apply, Ideal.ramificationIdx_eq_one, one_smul, comap_apply]

end Self

section Tower

variable {A B C : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDedekindDomain B]
  [CommRing C] [IsDedekindDomain C] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
  [Algebra.IsIntegral A B] [FaithfulSMul A B] [Algebra.IsIntegral B C] [FaithfulSMul B C]
  {M : HeightOneSpectrum A → Type*} {N : HeightOneSpectrum B → Type*}
  {P : HeightOneSpectrum C → Type*}
  [∀ v, AddCommMonoid (M v)] [∀ w, AddCommMonoid (N w)] [∀ u, AddCommMonoid (P u)]

/-- **Towers.** Restricting from `A` to `B` and then from `B` to `C` multiplies the ramification
indices, `e(u/v) = e(u/w) e(w/v)`, and composes the residue restrictions. -/
theorem ramifiedResiduePullback_tower_apply
    (res₁ : ∀ w : HeightOneSpectrum B, M (w.under A) →+ N w)
    (res₂ : ∀ u : HeightOneSpectrum C, N (u.under B) →+ P u) (x : ⨁ v, M v)
    (u : HeightOneSpectrum C) :
    ramifiedResiduePullback res₂ (ramifiedResiduePullback res₁ x) u =
      u.asIdeal.ramificationIdx A • res₂ u (res₁ (u.under B) (x ((u.under B).under A))) := by
  rw [ramifiedResiduePullback_apply, ramifiedResiduePullback_apply, map_nsmul,
    Ideal.ramificationIdx_tower (R := A) (u.under B).asIdeal u.asIdeal, mul_smul]
  exact smul_comm _ _ _

end Tower

section Divisor

open AlgebraicGeometry.WeilDivisor

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Algebra.IsIntegral A B] [Module.IsTorsionFree A B]
  (K L : Type*) [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra B L]
  [IsFractionRing B L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]

/-- The order of vanishing at a prime `w` of `B` of a nonzero element of `K`, viewed in `L`, is
the ramification index of `w` over `A` times its order at the prime `under A w`. -/
theorem AlgebraicGeometry.WeilDivisor.adicOrd_unitsMap_algebraMap (x : Kˣ)
    (w : HeightOneSpectrum B) :
    adicOrd B L w (.ofMul (Units.map (algebraMap K L) x)) =
      w.asIdeal.ramificationIdx A * adicOrd A K (w.under A) (.ofMul x) := by
  rw [adicOrd_ofMul, adicOrd_ofMul, Units.coe_map, MonoidHom.coe_ofClass,
    ← valuation_liesOver L (w.under A) w, WithZero.log_pow, nsmul_eq_mul, mul_neg]

/-- **The degree-one boundary square.** With integer coefficients and identity residue maps,
`TauCeti.ramifiedResiduePullback` carries the principal divisor of a nonzero element `x` of `K`
to the principal divisor of `x` in `L`: a uniformizer at `v` acquires order `e(w/v)` at each
prime `w` over `v`. -/
theorem ramifiedResiduePullback_principalDivisor (x : Kˣ) :
    ramifiedResiduePullback (fun _ : HeightOneSpectrum B ↦ AddMonoidHom.id ℤ)
        ((OrderSystem.ofDedekindDomain A K).principalDivisor (.ofMul x)).toDFinsupp =
      ((OrderSystem.ofDedekindDomain B L).principalDivisor
        (.ofMul (Units.map (algebraMap K L) x))).toDFinsupp := by
  ext w
  simp only [ramifiedResiduePullback_apply, Finsupp.toDFinsupp_coe, AddMonoidHom.id_apply,
    ← coeff_eq_apply, OrderSystem.coeff_principalDivisor, OrderSystem.ofDedekindDomain_ord,
    nsmul_eq_mul]
  exact (adicOrd_unitsMap_algebraMap K L x w).symm

end Divisor

end TauCeti
