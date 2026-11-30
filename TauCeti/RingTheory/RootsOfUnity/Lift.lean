/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Lifting roots of unity to cyclotomic rings over `ℤ`

Any `m`-th root of unity `u` in an integral domain `R` (`m ≠ 0`) has some positive order `d ∣ m`.
Since the minimal polynomial of `ζ = exp(2πi / d)` over `ℤ` is the `d`-th cyclotomic polynomial
`Φ_d(X)` (`Polynomial.cyclotomic_eq_minpoly`), which annihilates `u`
(`IsPrimitiveRoot.eval₂_cyclotomic`), the cyclotomic ring `A = ℤ[X] / (Φ_d(X))` embeds into `ℂ`
via `minpoly.equivAdjoin` and maps to `R` via `AdjoinRoot.lift`, sending the adjoined root `z` to
`u`.

This allows polynomial or character-sum identities proved over `ℂ` to be transferred to arbitrary
integral domains `R` (`TauCeti.exists_cyclotomic_lift`).

## Main results

* `TauCeti.exists_cyclotomic_lift`: any `m`-th root of unity (`m ≠ 0`) in an integral domain `R`
  lifts to an `m`-th root of unity in an integral domain `A` equipped with an injective ring
  homomorphism `A →+* ℂ` and a ring homomorphism `A →+* R`.
-/

public section

namespace TauCeti

/-- Any `m`-th root of unity `u` (`m ≠ 0`) in an integral domain `R` lifts to a root of unity `z`
in an integral domain `A` equipped with an injective ring homomorphism `A →+* ℂ` and a ring
homomorphism `A →+* R` sending `z` to `u`. -/
theorem exists_cyclotomic_lift {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} (hm : m ≠ 0) (u : rootsOfUnity m R) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (ι : A →+* ℂ) (f : A →+* R)
      (z : rootsOfUnity m A), Function.Injective ι ∧ f ((z : Aˣ) : A) = ((u : Rˣ) : R) := by
  let d := orderOf (u : Rˣ)
  have hu_fin : IsOfFinOrder (u : Rˣ) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero hm, (mem_rootsOfUnity m _).1 u.prop⟩
  have hdpos : 0 < d := orderOf_pos_iff.2 hu_fin
  have : NeZero d := ⟨hdpos.ne'⟩
  have : NeZero m := ⟨hm⟩
  have hdm : d ∣ m := orderOf_dvd_of_pow_eq_one ((mem_rootsOfUnity m _).1 u.prop)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hdpos.ne'
  have hmin : Polynomial.cyclotomic d ℤ = minpoly ℤ ζ := Polynomial.cyclotomic_eq_minpoly hζ hdpos
  let A := AdjoinRoot (minpoly ℤ ζ)
  let ι : A →+* ℂ := (Algebra.adjoin ℤ ({ζ} : Set ℂ)).val.toRingHom.comp
    (minpoly.equivAdjoin (hζ.isIntegral hdpos)).toRingHom
  have hι : Function.Injective ι :=
    Subtype.val_injective.comp (minpoly.equivAdjoin (hζ.isIntegral hdpos)).injective
  have hA : IsDomain A := hι.isDomain
  have hu_prim : IsPrimitiveRoot ((u : Rˣ) : R) d :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.orderOf (u : Rˣ))
  have hu_eval : (minpoly ℤ ζ).eval₂ (Int.castRingHom R) ((u : Rˣ) : R) = 0 := by
    rw [← hmin]
    exact hu_prim.eval₂_cyclotomic (Int.castRingHom R)
  let f : A →+* R := AdjoinRoot.lift (Int.castRingHom R) ((u : Rˣ) : R) hu_eval
  let z0 : A := AdjoinRoot.root (minpoly ℤ ζ)
  have hιz : ι z0 = ζ := by
    have hgen : (minpoly.equivAdjoin (hζ.isIntegral hdpos)) z0 =
        (Algebra.adjoin.powerBasis' (hζ.isIntegral hdpos)).gen := by
      rw [Algebra.adjoin.powerBasis', PowerBasis.map_gen, AdjoinRoot.powerBasis'_gen]
    simp [ι, hgen]
  have hz_pow : z0 ^ d = 1 := hι (by rw [map_pow, map_one, hιz, hζ.pow_eq_one])
  have hz_pow_m : z0 ^ m = 1 := by
    obtain ⟨q, hq⟩ := hdm
    rw [hq, pow_mul, hz_pow, one_pow]
  let z : rootsOfUnity m A := rootsOfUnity.mkOfPowEq z0 hz_pow_m
  refine ⟨A, inferInstance, hA, ι, f, z, hι, ?_⟩
  rw [rootsOfUnity.coe_mkOfPowEq hz_pow_m]
  exact AdjoinRoot.lift_root hu_eval

end TauCeti
