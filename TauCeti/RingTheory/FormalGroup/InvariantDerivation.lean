/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Logarithm.Basic

/-!
# Invariant derivatives under a change of formal group coordinate

For a homomorphism `f : F → G` of one-dimensional formal group laws over a commutative ring,
pullback of functions intertwines the invariant derivations up to the linear coefficient of `f`.
The `n`th iterate has the corresponding `n`th power as its scalar. For a strict homomorphism the
scalar is one. For an isomorphism it is a unit, so the set of values at the origin of the `n`th
invariant derivative is independent of the coordinate. This identifies the derivative values
used in divisibility estimates over valuation rings.

## Main results

* `FormalGroup.invariantDerivation_𝔾ₐ` identifies the additive invariant derivation.
* `TauCeti.FormalGroupHom.invariantDerivation_subst` gives the pullback formula.
* `TauCeti.FormalGroupHom.iterate_invariantDerivation_subst` gives the iterated pullback formula.
* `TauCeti.FormalGroupIso.range_constantCoeff_iterate_invariantDerivation_eq` shows that an
  isomorphism preserves the range of values of iterated invariant derivatives at the origin.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IV.4.2(b), the pullback
  formula for the invariant differential.
-/

public section

namespace FormalGroup

variable {R : Type*} [CommRing R]

/-- Over a commutative ring the invariant derivation of the additive formal group is the
ordinary derivative. -/
@[simp]
theorem invariantDerivation_𝔾ₐ : (𝔾ₐ (R := R)).invariantDerivation = PowerSeries.derivative := by
  apply Derivation.ext
  intro g
  simpa only [invariantDifferential_𝔾ₐ, one_mul] using
    (𝔾ₐ (R := R)).invariantDifferential_mul_invariantDerivation g

end FormalGroup

namespace TauCeti

open PowerSeries

variable {R : Type*} [CommRing R] {F G : FormalGroup R}

namespace FormalGroupHom

/-- For a homomorphism `f : F → G` of formal groups over a commutative ring, applying the
invariant derivation of `F` to the pullback of a series `g` gives the pullback of its invariant
derivative for `G`, multiplied by the linear coefficient of `f`. -/
theorem invariantDerivation_subst (f : FormalGroupHom F G) (g : PowerSeries R) :
    F.invariantDerivation (subst f.toPowerSeries g) =
      coeff 1 f.toPowerSeries • subst f.toPowerSeries (G.invariantDerivation g) := by
  have hunit : IsUnit F.invariantDifferential :=
    isUnit_iff_constantCoeff.mpr (by
      rw [F.constantCoeff_invariantDifferential]
      exact isUnit_one)
  apply hunit.mul_left_cancel
  rw [F.invariantDifferential_mul_invariantDerivation]
  calc
    derivative (subst f.toPowerSeries g) = subst f.toPowerSeries (G.invariantDerivation g) *
        (subst f.toPowerSeries G.invariantDifferential * derivative f.toPowerSeries) := by
      rw [derivative_subst f.hasSubst, ← G.invariantDifferential_mul_invariantDerivation g,
        subst_mul f.hasSubst]
      ac_rfl
    _ = _ := by
      simp only [f.subst_invariantDifferential_mul_derivative, smul_eq_C_mul]
      ac_rfl

/-- For a homomorphism `f : F → G` of formal groups over a commutative ring, pullback of a
series intertwines the `n`th iterates of the invariant derivations up to the `n`th power of the
linear coefficient of `f`. -/
theorem iterate_invariantDerivation_subst (f : FormalGroupHom F G) (g : PowerSeries R) (n : ℕ) :
    F.invariantDerivation^[n] (subst f.toPowerSeries g) =
      coeff 1 f.toPowerSeries ^ n • subst f.toPowerSeries (G.invariantDerivation^[n] g) := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, one_smul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_smul, invariantDerivation_subst,
      smul_smul, pow_succ, Function.iterate_succ_apply']

end FormalGroupHom

namespace FormalGroupIso

/-- Isomorphic formal groups over a commutative ring have the same set of values at the origin
of their `n`th invariant derivatives, taken over all power series over that ring. -/
theorem range_constantCoeff_iterate_invariantDerivation_eq (f : FormalGroupIso F G) (n : ℕ) :
    Set.range (fun g ↦ constantCoeff (F.invariantDerivation^[n] g)) =
      Set.range (fun g ↦ constantCoeff (G.invariantDerivation^[n] g)) := by
  let atOrigin (H : FormalGroup R) (g : PowerSeries R) :=
    constantCoeff (H.invariantDerivation^[n] g)
  let c : R := coeff 1 f.toHom.toPowerSeries ^ n
  have hsub : Function.Surjective (subst f.toHom.toPowerSeries : PowerSeries R → PowerSeries R) :=
    (Function.rightInverse_iff_comp.mpr f.right_inv).surjective
  have hunit : IsUnit c := f.isUnit_coeff_one.pow n
  have hsmul : Function.Surjective (fun g : PowerSeries R ↦ c • g) :=
    hunit.smul_bijective.surjective
  have hlin : Function.Semiconj (fun g : PowerSeries R ↦ c • g) G.invariantDerivation
      G.invariantDerivation := fun g ↦ (G.invariantDerivation.map_smul c g).symm
  have hscale (g : PowerSeries R) : G.invariantDerivation^[n] (c • g) =
      c • G.invariantDerivation^[n] g := ((hlin.iterate_right n) g).symm
  have hcompare (g : PowerSeries R) :
      atOrigin F (subst f.toHom.toPowerSeries g) = atOrigin G (c • g) := by
    dsimp only [atOrigin]
    rw [f.toHom.iterate_invariantDerivation_subst, hscale]
    dsimp only [c]
    rw [← subst_smul f.toHom.hasSubst, constantCoeff_subst_of_constantCoeff_zero'
      (by rw [constantCoeff_eq]; exact f.toHom.zero_constantCoeff), Algebra.algebraMap_self_apply]
  calc
    Set.range (atOrigin F) = Set.range (atOrigin F ∘ subst f.toHom.toPowerSeries) :=
      (hsub.range_comp (atOrigin F)).symm
    _ = Set.range (atOrigin G ∘ fun g ↦ c • g) := by
      congr 1
      funext g
      simpa only [Function.comp_apply] using hcompare g
    _ = Set.range (atOrigin G) := hsmul.range_comp (atOrigin G)

end FormalGroupIso

end TauCeti
