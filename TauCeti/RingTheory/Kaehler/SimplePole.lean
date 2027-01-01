/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.LocalRing
import TauCeti.RingTheory.LocalRing.Associated
import TauCeti.RingTheory.LocalRing.Module

/-!
# Simple poles over a local ring with principal maximal ideal

Let `A` be a local ring over a ring `R` with residue field `κ`, and `F` a formally unramified
`A`-algebra, for instance the fraction field of a local domain or a separable algebraic extension of
it. Suppose that the maximal ideal of `A` is principal, `Ω[A⁄R]` is finitely generated, `Ω[κ⁄R] = 0`
and `Ω[F⁄R] ≠ 0`. Let `p` be a generator of the maximal ideal. If a differential `ω` of `F`
satisfies `p ω = a dp` with `a ∈ A`, then the class of `a` in `κ` depends only on `ω`, and not on
`p` or `a`. It is the residue of `ω`.

## References

* J.-P. Serre, *Algebraic Groups and Class Fields*, Chapter II, for the
  independence of the residue of the local coordinate. For simple poles no completion is needed.
-/

public section

open IsLocalRing

namespace TauCeti.KaehlerDifferential

open _root_.KaehlerDifferential

/-- **The residue at a simple pole does not depend on the coordinate.** Let `A` be a local ring over
`R` with residue field `κ`, and `F` a formally unramified `A`-algebra, with `Ω[A⁄R]` finitely
generated, `Ω[κ⁄R] = 0` and `Ω[F⁄R] ≠ 0`. Let `p` and `p'` be generators of the maximal ideal of
`A`, let `a, a' ∈ A` and `ω ∈ Ω[F⁄R]` with `p ω = a dp` and `p' ω = a' dp'`. Then `a` and `a'` have
the same class in `κ`. -/
theorem residue_eq_residue_of_smul_eq_smul_D (R : Type*) {A F : Type*} [CommRing R] [CommRing A]
    [IsLocalRing A] [Algebra R A] [Module.Finite A Ω[A⁄R]] [Subsingleton Ω[ResidueField A⁄R]]
    [CommRing F] [Algebra A F] [Algebra R F] [IsScalarTower R A F]
    [Algebra.FormallyUnramified A F] [Nontrivial Ω[F⁄R]] {p p' a a' : A} {ω : Ω[F⁄R]}
    (hp : Ideal.span {p} = maximalIdeal A) (hp' : Ideal.span {p'} = maximalIdeal A)
    (h : algebraMap A F p • ω = algebraMap A F a • D R F (algebraMap A F p))
    (h' : algebraMap A F p' • ω = algebraMap A F a' • D R F (algebraMap A F p')) :
    residue A a = residue A a' := by
  have hne := D_algebraMap_ne_zero_of_span_eq_maximalIdeal R (F := F) hp
  obtain ⟨u, rfl⟩ := IsLocalRing.span_singleton_eq_span_singleton.mp (hp.trans hp'.symm)
  have hgen := span_image_D_eq_top_of_span_eq_maximalIdeal R hp
  rw [Set.image_singleton] at hgen
  -- Write `du = v dp`; then `d(p u) = (p v + u) dp`.
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp
    (hgen ▸ Submodule.mem_top : D R A (u : A) ∈ _)
  have hDu : D R F (algebraMap A F u) = algebraMap A F v • D R F (algebraMap A F p) := by
    simpa only [map_smul, map_D, algebraMap_smul] using (congrArg (map R R A F) hv).symm
  have hDpu : D R F (algebraMap A F (p * u)) =
      algebraMap A F (p * v + u) • D R F (algebraMap A F p) := by
    simp only [map_mul, map_add, Derivation.leibniz, hDu, add_smul, mul_smul]
  have hsmul : algebraMap A F (u * a) • D R F (algebraMap A F p) =
      algebraMap A F (a' * (p * v + u)) • D R F (algebraMap A F p) :=
    calc
      _ = algebraMap A F (p * u) • ω := by
        simp only [mul_comm p, map_mul, mul_smul, h]
      _ = _ := by rw [h', hDpu, map_mul _ a', mul_smul]
  -- The difference of the coefficients annihilates `dp`, so it is not a unit.
  have key : residue A (u * a - a' * (p * v + u)) = 0 := by
    refine (residue_eq_zero_iff _).mpr (IsLocalRing.mem_maximalIdeal_of_smul_eq_zero hne ?_)
    rw [← IsScalarTower.algebraMap_smul F, map_sub, sub_smul, hsmul, sub_self]
  have hp0 : residue A p = 0 :=
    (residue_eq_zero_iff _).mpr (hp ▸ Ideal.mem_span_singleton_self p)
  simp only [map_sub, map_mul, map_add, hp0, zero_mul, zero_add] at key
  exact mul_left_cancel₀ (u.isUnit.map (residue A)).ne_zero
    ((sub_eq_zero.mp key).trans (mul_comm _ _))

end TauCeti.KaehlerDifferential
