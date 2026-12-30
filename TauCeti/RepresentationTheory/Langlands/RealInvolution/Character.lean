/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Character
public import TauCeti.RepresentationTheory.Langlands.RealInvolution

/-!
# The Buzzard–Gee involution for split GL₁ over ℝ

A character of the real Weil group with radial exponent `s` and parity `ε` restricts
to the monomial `x^a y^b` on the real points `(z, star z)` precisely when both exponents
equal `s`. Thus the integral cases have extension `(xy)^n`. Evaluating on the diagonal
at a square root of minus one contributes a factor of `(-1)^n` in addition to the
value at the Weil generator. In particular the trivial character gives `1`, while
the sign character and the absolute value of the norm both give `-1`.

See Buzzard and Gee, *The conjectural connections between automorphic representations
and Galois representations*, §2.3.
-/

public section

namespace TauCeti.ClassFieldTheory.WeilGroupReal

/-- The restriction of a real Weil character has integral exponents `a, b` exactly
when they coincide and give its radial exponent. -/
theorem character_includeComplex_eq_zpow_mul_iff (s : ℂ) (ε : ZMod 2) (a b : ℤ) :
    (∀ z : ℂˣ, character s ε (includeComplex z) = z ^ a * star z ^ b) ↔
      a = b ∧ s = a := by
  have h (z : ℂˣ) : z ^ a * star z ^ b =
      complexUnitsCharacter ((a + b : ℤ) : ℂ) (a - b) z := by
    apply Units.ext
    simpa using (coe_complexUnitsCharacter_intCast a b z).symm
  simp only [character_includeComplex, h]
  rw [← DFunLike.ext_iff, complexUnitsCharacter_inj, and_comm,
    show (0 : ℤ) = a - b ↔ a = b by omega]
  exact and_congr_right fun hab ↦ by simp [← hab, ← two_mul]

open DeligneTorus

/-- For the split torus extension `(xy)^n`, the dual coordinate of the involution
is the product of the signs from the integral exponent and the parity. -/
theorem realInvolution_character (n : ℤ) (ε : ZMod 2) {i : ℂˣ} (hi : i ^ 2 = -1) :
    MonoidHom.realInvolution
      ((characterGroup ℂ (.ofAdd (n, n))).comp ((complexSplitting ℂ).symm : _ →* _))
      (character n ε).toMonoidHom i = (-1) ^ n * (-1) ^ ε.val := by
  have hj : character n ε j = (-1) ^ ε.val := by
    apply Units.ext
    simp
  rw [MonoidHom.realInvolution_comp_complexSplitting_symm, characterGroup_apply,
    complexSplitting_diagonal]
  change i ^ n * i ^ n * character n ε j = _
  rw [← mul_zpow, ← sq, hi, hj]

end TauCeti.ClassFieldTheory.WeilGroupReal
