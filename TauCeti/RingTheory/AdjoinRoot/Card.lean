/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Fintype
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Counting classes modulo a polynomial

The quotient by a polynomial of degree `m` whose leading coefficient is a unit, in particular by
a monic one, has cardinality `q ^ m` over a commutative ring of cardinality `q`.
Over a finite commutative ring of size `q`, a polynomial of degree `m`
with unit constant coefficient gives a quotient with at most `q ^ m` elements. The
leading coefficient need not be a unit. The inverse root satisfies a monic relation, and its powers
include the root itself.
-/

public section

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {f : R[X]}

/-- The cardinality of the quotient by a monic polynomial is the cardinality of the coefficient
ring raised to the polynomial's degree. Here infinite rings have natural cardinality zero. -/
theorem natCard_eq_pow_natDegree_of_monic (hf : f.Monic) :
    Nat.card (AdjoinRoot f) = Nat.card R ^ f.natDegree := by
  rw [Nat.card_congr (AdjoinRoot.powerBasis' hf).basis.equivFun.toEquiv, Nat.card_fun,
    Nat.card_fin, AdjoinRoot.powerBasis'_dim]

/-- The cardinality of the quotient by a polynomial whose leading coefficient is a unit is the
cardinality of the coefficient ring raised to the polynomial's degree. Here infinite rings have
natural cardinality zero. -/
theorem natCard_eq_pow_natDegree (hf : IsUnit f.leadingCoeff) :
    Nat.card (AdjoinRoot f) = Nat.card R ^ f.natDegree := by
  obtain ⟨u, hu⟩ := hf
  have hf' : Associated f (f * C (↑u⁻¹ : R)) :=
    associated_mul_unit_right f _ (isUnit_C.mpr u⁻¹.isUnit)
  rw [Nat.card_congr (algEquivOfAssociated R f _ hf').toEquiv, natCard_eq_pow_natDegree_of_monic
    (monic_mul_C_of_leadingCoeff_mul_eq_one (hu ▸ u.mul_inv)),
    natDegree_mul_C_of_isUnit u⁻¹.isUnit]

variable [Finite R]

/-- Over a finite ring, adjoining a root of a polynomial with unit constant term gives a
finite quotient of size at most the size of the ring raised to the polynomial's degree. -/
theorem finite_and_card_le_of_isUnit_coeff_zero (hc : IsUnit (f.coeff 0)) :
    Finite (AdjoinRoot f) ∧ Nat.card (AdjoinRoot f) ≤ Nat.card R ^ f.natDegree := by
  rcases subsingleton_or_nontrivial R with h | h
  · have : Subsingleton (AdjoinRoot f) := Algebra.subsingleton R _
    exact ⟨inferInstance, by simp⟩
  have hu := isUnit_root_of_isUnit_coeff_zero hc
  have hr : IsUnit f.reverse.leadingCoeff := by
    rwa [reverse_leadingCoeff, trailingCoeff, natTrailingDegree_eq_zero.mpr (.inr hc.ne_zero)]
  obtain ⟨u, hu'⟩ := hr
  let g := f.reverse * C (↑u⁻¹ : R)
  have hg : g.Monic := monic_mul_C_of_leadingCoeff_mul_eq_one (hu' ▸ u.mul_inv)
  let invRoot := hu.invertible
  -- The inverse of the root satisfies a monic relation of degree at most `f.natDegree`.
  have hev : g.eval₂ (AdjoinRoot.of f) (⅟(AdjoinRoot.root f)) = 0 := by
    exact eval₂_mul_eq_zero_of_left _ _ _ ((eval₂_reverse_eq_zero_iff _ _ f).mpr
      (AdjoinRoot.eval₂_root f))
  let φ := AdjoinRoot.liftAlgHom g (Algebra.ofId R (AdjoinRoot f)) _ hev
  have : Module.Finite R (AdjoinRoot g) := hg.finite_adjoinRoot
  have : Finite (AdjoinRoot g) := Module.finite_of_finite R
  -- Two powers of the inverse root agree, so its powers include the root.
  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top]
    apply Algebra.adjoin_singleton_le
    obtain ⟨i, j, hij, he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
      (f := fun n : ℕ ↦ AdjoinRoot.root g ^ n) fun _ ↦ Set.mem_univ _
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    refine ⟨AdjoinRoot.root g ^ k, ?_⟩
    have hroot : φ (AdjoinRoot.root g) = ⅟(AdjoinRoot.root f) :=
      AdjoinRoot.liftAlgHom_root _ _ _ _
    have hp := congrArg φ he.symm
    rw [map_pow, map_pow, hroot, Nat.add_assoc, pow_add] at hp
    have hki := ((isUnit_of_invertible (⅟(AdjoinRoot.root f))).pow i).mul_left_cancel
      (hp.trans (mul_one _).symm)
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_pow, hroot]
    rwa [pow_succ', invOf_mul_eq_iff_eq_mul_left, mul_one] at hki
  refine ⟨Finite.of_surjective φ hsurj, (Nat.card_le_card_of_surjective φ hsurj).trans ?_⟩
  rw [natCard_eq_pow_natDegree_of_monic hg]
  exact Nat.pow_le_pow_right Nat.card_pos ((natDegree_mul_C_le _ _).trans f.reverse_natDegree_le)

end AdjoinRoot
