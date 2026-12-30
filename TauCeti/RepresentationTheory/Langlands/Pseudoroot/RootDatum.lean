/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.Pseudoroot.Basic
public import TauCeti.RepresentationTheory.Langlands.WeylTwist

/-!
# Pseudoroots of a root datum

Let `P` be the root datum of a reductive group with a base `b`, with character lattice `M` and
cocharacter lattice `N`, and let `Σ = 2ρ : M` be the sum of the positive roots. The cocycle
`RootPairing.weylTwist` of the twisted Weyl action on the points `N → kˣ` of the dual torus sends
`w` to `((w Σ - Σ) / 2)(q)`. This file gives its pseudoroots, the points `a` fixed by the twisted
action with `a ^ 2 = Σ(q)⁻¹`.

A square root `r` of `q` gives the pseudoroot `Σ(r)⁻¹`, and a weight `η` with `2 η = Σ` gives the
pseudoroot `η(q)⁻¹`, which does not depend on a choice of square root.

For an unramified group, Frobenius acts on the root datum by an automorphism `σ`, and the twisted
action is that of `RootPairing.fixedWeylTwist`, on the lattice fixed by `σ`. The pseudoroots for `P`
restrict to this lattice. A half of `Σ` on this lattice also gives a pseudoroot.

## Main results

* `RootPairing.isPseudoroot_of_sq_eq`: the pseudoroot of a square root of `q`.
* `RootPairing.isPseudoroot_of_two_smul_eq`: the pseudoroot of a half of `Σ`.
* `RootPairing.isPseudoroot_one_of_isEmpty`: without roots, `1` is a pseudoroot.
* `RootPairing.isPseudoroot_fixedWeylTwist_of_two_mul_eq`: for an unramified group, the pseudoroot
  of a half of `Σ` on the lattice fixed by Frobenius.
* `TauCeti.IsPseudoroot.fixedWeylTwist`: pseudoroots for `P` restrict to the unramified group.

## References

* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §7.4. The pseudoroots there are the inverses of those here.
-/

public section

open TauCeti

namespace RootPairing

variable {ι M N k : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)

section Twist

variable [Finite ι] [CommMonoid k] (b : P.Base) {q : kˣ}

/-- **A square root `r` of `q` gives a pseudoroot**, the inverse of the value at `r` of the sum of
the positive roots. It is the parameter of the square root of the modulus character. -/
theorem isPseudoroot_of_sq_eq {r : kˣ} (hr : r ^ 2 = q) :
    IsPseudoroot (P.weylTwist b q) (P.flip.cocharacterHom (twoWeylVector P b) q)
      (P.flip.cocharacterHom (twoWeylVector P b) r)⁻¹ where
  sq_eq := by rw [inv_pow, ← map_pow, hr]
  affineAction_eq w := by
    subst hr
    have h : P.weylTwist b (r ^ 2) w =
        P.flip.cocharacterHom (w • twoWeylVector P b - twoWeylVector P b) r := by
      rw [← weylTwist_sq, weylTwist_apply, weylTwist_apply, map_pow]
    simp [h, cocharacterHom_sub, div_eq_mul_inv]

/-- **A half `η` of the sum of the positive roots gives a pseudoroot**, the inverse of the value of
`η` at `q`, without a square root of `q`. -/
theorem isPseudoroot_of_two_smul_eq {η : M} (hη : (2 : ℤ) • η = twoWeylVector P b) :
    IsPseudoroot (P.weylTwist b q) (P.flip.cocharacterHom (twoWeylVector P b) q)
      (P.flip.cocharacterHom η q)⁻¹ where
  sq_eq := by rw [inv_pow, ← _root_.pow_apply, ← cocharacterHom_nsmul, ← hη, ofNat_zsmul]
  affineAction_eq w := by
    have h (μ : N) : P.toLinearMap (latticeDotAction P b w 0) μ =
        P.toLinearMap (w • η) μ - P.toLinearMap η μ := by
      have := two_mul_toLinearMap_latticeDotAction_zero P b w μ
      simp only [← hη, smul_comm w (2 : ℤ) η, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
      lia
    ext μ
    simp [h, zpow_sub]

end Twist

/-- For a torus, which has no roots, `1` is a pseudoroot. -/
theorem isPseudoroot_one_of_isEmpty [IsEmpty ι] [CommMonoid k] (b : P.Base) (q : kˣ) :
    IsPseudoroot (P.weylTwist b q) (P.flip.cocharacterHom (twoWeylVector P b) q) 1 := by
  simpa using P.isPseudoroot_of_two_smul_eq b (q := q) (η := 0) (by simp)

/-! ### Unramified groups -/

section Fixed

variable (σ : P.Aut) [Finite ι] [CommMonoid k] (b : P.Base) {q : kˣ}

/-- **A half `η` of the sum of the positive roots on the lattice fixed by Frobenius gives a
pseudoroot** of the unramified group, the inverse of the value of `η` at `q`. The sum of the
positive roots need not have a half in `M`. -/
theorem isPseudoroot_fixedWeylTwist_of_two_mul_eq
    {η : LinearMap.fixedSubmodule σ.coweightMap →+ ℤ}
    (hη : ∀ y, 2 * η y = P.toLinearMap (twoWeylVector P b) y) :
    IsPseudoroot (P.fixedWeylTwist σ b q)
      ((P.flip.cocharacterHom (twoWeylVector P b) q).comp (P.fixedCoweightsSubtype σ))
      ((zpowersHom kˣ q).comp η.toMultiplicative)⁻¹ where
  sq_eq := by
    refine MonoidHom.ext fun μ ↦ ?_
    simp [← hη, two_mul, zpow_add, sq]
  affineAction_eq w := by
    refine MonoidHom.ext fun μ ↦ ?_
    obtain ⟨μ, rfl⟩ := (P.fixedWeylCoweightAction σ w).surjective μ
    have h := P.inv_fixedWeylTwist_apply_fixedWeylCoweightAction σ b q w μ
    rw [← hη, ← hη, ← mul_sub, Int.mul_ediv_cancel_left _ two_ne_zero, zpow_sub,
      inv_eq_iff_eq_inv] at h
    rw [CrossedCocycle.affineAction_apply, _root_.mul_apply, h, MonoidHom.dualAction_apply,
      MulEquiv.symm_apply_apply]
    simp

variable {P σ b} in
/-- **Pseudoroots restrict to the unramified group**: a pseudoroot for the absolute root datum
restricts to one for the relative Weyl group and the lattice fixed by Frobenius. -/
theorem _root_.TauCeti.IsPseudoroot.fixedWeylTwist {s a : Multiplicative N →* kˣ}
    (h : IsPseudoroot (P.weylTwist b q) s a) :
    IsPseudoroot (P.fixedWeylTwist σ b q) (s.comp (P.fixedCoweightsSubtype σ))
      (a.comp (P.fixedCoweightsSubtype σ)) := by
  rw [fixedWeylTwist_def]
  exact h.compDual _ _ _

end Fixed

end RootPairing
