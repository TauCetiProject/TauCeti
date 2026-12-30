/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.KrullDimension.Basic

import Mathlib.Algebra.Group.Pi.Units
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.LocalRing.RingHom.Basic
import TauCeti.RingTheory.Ideal.Quotient.Coprime

/-!
# Lifting units and coprime pairs between ideal quotients of a Dedekind domain

Reduction between quotients by nonzero ideals is surjective on units. This is stronger than
surjectivity on ring elements: a representative must also avoid the extra prime divisors of the
larger modulus.

`Ideal.krullDimLE_zero_quotient_of_ne_bot` shows that if every nonzero prime of `R` is maximal,
then `R ⧸ J` is zero-dimensional for every nonzero ideal `J`. If `R` is also Noetherian, this
makes `R ⧸ J` Artinian and in particular semilocal. The statement is then the special case of
`RingHom.surjective_units_map_of_surjective`, which lifts units along any surjective map out of
a semilocal ring. This lifting statement supplies the residue-unit transition maps for ray class
groups.

It also lifts coprime pairs: if `a` and `c` are coprime in `R ⧸ I`, they are the residues of
coprime elements of `R` (`IsCoprime.exists_quotientMk_lifts`). Lift `c` to a nonzero `y`; then a
lift of `a` is a unit modulo `(y) + I`, and lifting that unit to `R ⧸ (y)` changes it only by an
element of `I`. So every unimodular row of `(R ⧸ I)²` is the bottom row of a matrix of `SL₂(R)`.

## Main results

* `TauCeti.units_map_quotient_factor_surjective`: reduction `R ⧸ J → R ⧸ I` is surjective on units
  for `J ≤ I` and `J ≠ ⊥`.
* `TauCeti.exists_units_map_quotient_factor_eq`: the Chinese remainder theorem for units, lifting
  a family of units modulo pairwise coprime ideals `I i ⊇ J` to one unit modulo `J`.
* `IsCoprime.exists_quotientMk_lifts`: coprime residues modulo any ideal lift to coprime elements.
-/

public section

open Ideal.Quotient

/-- If every nonzero prime of a commutative ring is maximal, its quotient by a nonzero ideal
has Krull dimension at most zero. -/
theorem Ideal.krullDimLE_zero_quotient_of_ne_bot {R : Type*} [CommRing R] [Ring.DimensionLEOne R]
    (I : Ideal R) (hI : I ≠ ⊥) : Ring.KrullDimLE 0 (R ⧸ I) :=
  Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr fun _ hP ↦
    hP.isPrime.isMaximal (ne_bot_of_le_ne_bot hI hP.le)

namespace TauCeti

/-- Reduction between ideal quotients of a Noetherian ring whose nonzero primes are maximal, such as
a Dedekind domain, is surjective on units when the source ideal is nonzero. No finiteness assumption
on the residue fields is needed. -/
theorem units_map_quotient_factor_surjective {R : Type*} [CommRing R] [IsNoetherianRing R]
    [Ring.DimensionLEOne R] {I J : Ideal R} (h : J ≤ I) (hJ : J ≠ ⊥) :
    Function.Surjective (Units.map (factor h).toMonoidHom) := by
  -- Every prime over `J` is maximal, so `R ⧸ J` is Artinian and has finitely many maximal ideals.
  have : Ring.KrullDimLE 0 (R ⧸ J) := J.krullDimLE_zero_quotient_of_ne_bot hJ
  have : IsArtinianRing (R ⧸ J) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  exact (factor h).surjective_units_map_of_surjective (factor_surjective h)

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- **The Chinese remainder theorem for units**: if a nonzero ideal `J` of a Dedekind domain is
contained in each of the pairwise coprime ideals `I i`, then every family of units modulo the
`I i` is the reduction of a single unit modulo `J`. -/
theorem exists_units_map_quotient_factor_eq {ι : Type*} [Finite ι] {I : ι → Ideal R}
    {J : Ideal R} (hI : Pairwise fun i j ↦ IsCoprime (I i) (I j)) (h : ∀ i, J ≤ I i) (hJ : J ≠ ⊥)
    (u : ∀ i, (R ⧸ I i)ˣ) :
    ∃ v : (R ⧸ J)ˣ, ∀ i, Units.map (factor (h i)).toMonoidHom v = u i := by
  have : Ring.KrullDimLE 0 (R ⧸ J) := J.krullDimLE_zero_quotient_of_ne_bot hJ
  have : IsArtinianRing (R ⧸ J) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  -- Reduction `R ⧸ J → ∏ i, R ⧸ I i` is onto by the Chinese remainder theorem, so it is onto
  -- on units because `R ⧸ J` is semilocal.
  let f : R ⧸ J →+* ∀ i, R ⧸ I i := RingHom.pi fun i ↦ factor (h i)
  have hf : Function.Surjective f := fun x ↦ by
    obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective hI x
    exact ⟨mk J r, funext hr⟩
  obtain ⟨v, hv⟩ := f.surjective_units_map_of_surjective hf
    (MulEquiv.piUnits.symm u : (∀ i, R ⧸ I i)ˣ)
  refine ⟨v, fun i ↦ Units.ext ?_⟩
  simpa [f] using congrFun (congrArg Units.val hv) i

/-- **Coprime pairs lift along reduction modulo an ideal of a Dedekind domain**: if `a` and `c`
are coprime in `R ⧸ I`, they are the residues of coprime elements of `R`. Over `ℤ` this is the
classical fact that a primitive vector modulo `N` lifts to a primitive vector of `ℤ²`. -/
theorem _root_.IsCoprime.exists_quotientMk_lifts {I : Ideal R} {a c : R ⧸ I}
    (hac : IsCoprime a c) :
    ∃ x y : R, mk I x = a ∧ mk I y = c ∧ IsCoprime x y := by
  obtain rfl | hI := eq_or_ne I ⊥
  · obtain ⟨x, rfl⟩ := mk_surjective a
    obtain ⟨y, rfl⟩ := mk_surjective c
    exact ⟨x, y, rfl, rfl, by simpa using hac.map (RingEquiv.quotientBot R).toRingHom⟩
  obtain ⟨x, rfl⟩ := mk_surjective a
  -- Lift `c` to a nonzero `y`, so that `R ⧸ (y)` is a quotient by a nonzero ideal.
  obtain ⟨y, rfl, hy⟩ : ∃ y : R, mk I y = c ∧ y ≠ 0 := by
    obtain ⟨y, rfl⟩ := mk_surjective c
    by_cases hy : y = 0
    · obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      exact ⟨z, by rw [hy, map_zero, eq_zero_iff_mem.mpr hz], hz0⟩
    · exact ⟨y, rfl, hy⟩
  -- `x` is a unit modulo `(y) + I`, since `u x + v y - 1 ∈ I`.
  have hx : IsUnit (mk (Ideal.span {y} ⊔ I) x) := by
    obtain ⟨u, v, huv⟩ := hac
    obtain ⟨u, rfl⟩ := mk_surjective u
    obtain ⟨v, rfl⟩ := mk_surjective v
    have h1 : u * x + v * y - 1 ∈ I := by
      rw [← eq_zero_iff_mem, map_sub, map_add, map_mul, map_mul, huv, map_one, sub_self]
    rw [Ideal.Quotient.isUnit_mk_iff, Ideal.eq_top_iff_one, Ideal.mem_span_singleton_sup]
    refine ⟨u, 1 - u * x, ?_, by ring⟩
    rw [Ideal.mem_span_singleton_sup]
    exact ⟨v, -(u * x + v * y - 1), I.neg_mem h1, by ring⟩
  -- A unit of `R ⧸ (y)` above it is coprime to `y` and differs from `x` by `t y + i` with `i ∈ I`.
  obtain ⟨w, hw⟩ := units_map_quotient_factor_surjective (le_sup_left : Ideal.span {y} ≤ _)
    (Ideal.span_singleton_eq_bot.not.mpr hy) hx.unit
  obtain ⟨x', hx'⟩ := mk_surjective (w : R ⧸ Ideal.span {y})
  have hw' : mk (Ideal.span {y} ⊔ I) x' = mk (Ideal.span {y} ⊔ I) x := by
    simpa [← hx'] using congrArg Units.val hw
  obtain ⟨t, i, hi, hti⟩ := Ideal.mem_span_singleton_sup.mp (Ideal.Quotient.eq.mp hw')
  refine ⟨x + i, y, by rw [map_add, eq_zero_iff_mem.mpr hi, add_zero], rfl, ?_⟩
  have hcop : IsCoprime y x' :=
    Ideal.Quotient.isUnit_mk_span_singleton_iff.mp (hx' ▸ w.isUnit)
  -- The lift `x + i` is `x'` shifted by a multiple of `y`, so it is coprime to `y` as `x'` is.
  have hxi : x + i = x' + y * -t := by linear_combination hti
  rw [hxi]
  exact (IsCoprime.add_mul_left_right_iff.mpr hcop).symm

end TauCeti
