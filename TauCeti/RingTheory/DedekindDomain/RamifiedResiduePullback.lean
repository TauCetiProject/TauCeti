/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.Algebra.DirectSum.Comap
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
families. The degree-one case of the boundary square, with residue groups `K₀ = ℤ` and the
order of vanishing as boundary, is `TauCeti.ramifiedResiduePullback_principalDivisor` in
`TauCeti.AlgebraicGeometry.WeilDivisor.Dedekind.Ramification`: for fraction fields `K` of `A`
and `L` of `B`, the weighted pullback of the divisor of `x : Kˣ` is the divisor of `x` in `L`.

## Main definitions

* `TauCeti.ramifiedResiduePullback`: the ramification-weighted pullback, a special case of
  `DirectSum.comap` along `HeightOneSpectrum.under A`.

## Main results

* `TauCeti.ramifiedResiduePullback_apply`, `TauCeti.ramifiedResiduePullback_of`,
  `TauCeti.ramifiedResiduePullback_of_of_ne`: the coordinate formula, and its value on a single
  summand at `v`: `e(w/v)` times residue restriction at the primes `w` over `v`, and zero at the
  others.
* `TauCeti.ramifiedResiduePullback_unique`: these single-summand values determine the map.
* `TauCeti.ramifiedResiduePullback_support`: the support of the output lies over the support of
  the input.
* `TauCeti.ramifiedResiduePullback_id`: for the identity extension every weight is one.
* `TauCeti.ramifiedResiduePullback_tower_apply`: in a tower the weights multiply and the residue
  restrictions compose.

## References

* C. A. Weibel, *The K-book*, Remark III.6.3.1 and V.6.6.3–6.6.4.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum DirectSum

namespace TauCeti

section Pullback

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Algebra.IsIntegral A B]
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
    ramifiedResiduePullback res (of M (w.under A) b) w = w.asIdeal.ramificationIdx A • res w b :=
  comap_of _ _ _ w b

/-- On a single summand at `v`, the coordinate of `TauCeti.ramifiedResiduePullback res` at a
prime `w` not lying over `v` vanishes. -/
theorem ramifiedResiduePullback_of_of_ne [DecidableEq (HeightOneSpectrum A)]
    (res : ∀ w : HeightOneSpectrum B, M (w.under A) →+ N w)
    {v : HeightOneSpectrum A} {w : HeightOneSpectrum B} (hw : w.under A ≠ v) (b : M v) :
    ramifiedResiduePullback res (of M v b) w = 0 :=
  comap_of_of_ne _ _ _ hw b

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

/-- The support of `TauCeti.ramifiedResiduePullback res x` consists of primes of `B` lying over
the support of `x`. -/
theorem ramifiedResiduePullback_support [DecidableEq (HeightOneSpectrum A)]
    [DecidableEq (HeightOneSpectrum B)] [∀ v (b : M v), Decidable (b ≠ 0)]
    [∀ w (c : N w), Decidable (c ≠ 0)]
    (res : ∀ w : HeightOneSpectrum B, M (w.under A) →+ N w) (x : ⨁ v, M v) :
    (DFinsupp.support (ramifiedResiduePullback res x) : Set (HeightOneSpectrum B)) ⊆
      under A ⁻¹' ↑(DFinsupp.support x) :=
  support_comap_subset _ _ _ x

end Pullback

section Id

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {M N : HeightOneSpectrum A → Type*} [∀ v, AddCommMonoid (M v)] [∀ v, AddCommMonoid (N v)]

/-- **Identity extensions.** For the identity extension of `A` every ramification index is one,
so the `w`-coordinate of `TauCeti.ramifiedResiduePullback res x` is the unweighted residue
restriction `res w` of the coordinate of `x` at `under A w`. -/
theorem ramifiedResiduePullback_id
    (res : ∀ w : HeightOneSpectrum A, M (w.under A) →+ N w) (x : ⨁ v, M v)
    (w : HeightOneSpectrum A) :
    ramifiedResiduePullback res x w = res w (x (w.under A)) := by
  simp [Ideal.ramificationIdx_eq_one]

end Id

section Tower

variable {A B C : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDedekindDomain B]
  [CommRing C] [IsDedekindDomain C] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
  [Algebra.IsIntegral A B] [Algebra.IsIntegral B C]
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
  -- As `C` has the nonzero prime `u` and is integral over `B`, the map `B → C` is injective.
  have : FaithfulSMul B C := by
    rw [faithfulSMul_iff_algebraMap_injective, RingHom.injective_iff_ker_eq_bot,
      RingHom.ker_eq_comap_bot]
    exact Ring.DimensionLEOne.eq_bot_of_lt _ _ <| Ideal.IsIntegral.under_lt_under (R := B) <|
      bot_lt_iff_ne_bot.mpr u.ne_bot
  simp [Ideal.ramificationIdx_tower (R := A) (u.under B).asIdeal u.asIdeal, smul_smul, mul_comm]

end Tower

end TauCeti
