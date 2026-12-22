/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal

/-!
# Characters of a quotient of the integral finite adeles

For a nonzero ideal `N` of a Dedekind domain `R`, the diagonal map induces `R ⧸ N ≃ Ô ⧸ NÔ`
(`IsDedekindDomain.FiniteAdeleRing.quotientEquivQuotientCompletedIdeal`). A character `χ` of
`(R ⧸ N)ˣ` with values in the unit circle therefore gives a multiplicative character of `Ô ⧸ NÔ`,
equal to `χ` on the units and to `0` elsewhere
(`IsDedekindDomain.FiniteAdeleRing.quotientCompletedIdealMulChar`).

## References

Adapted from `New.Exchange.isLocalHom_and_semilocalChar_eq_of_modulusResidue` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where the character is written out on
`R ⧸ N`.
-/

public section
noncomputable section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} (K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {N : Ideal R}

/-- For a nonzero ideal `N`, the character `χ` of `(R ⧸ N)ˣ`, read on the units of `Ô ⧸ NÔ` through
`R ⧸ N ≃ Ô ⧸ NÔ` and extended by zero to the other elements. -/
def quotientCompletedIdealMulChar (hN₀ : N ≠ ⊥) (χ : (R ⧸ N)ˣ →* Circle) :
    MulChar (integralAdeles R K ⧸ completedIdeal K N) ℂ :=
  MulChar.ofUnitHom <| Circle.toUnits.comp <| χ.comp <|
    Units.map (quotientEquivQuotientCompletedIdeal K hN₀).symm.toMonoidHom

/-- On a unit of `Ô ⧸ NÔ`, `quotientCompletedIdealMulChar` is the value of `χ` at the corresponding
unit of `R ⧸ N`. -/
@[simp]
theorem quotientCompletedIdealMulChar_apply_units (hN₀ : N ≠ ⊥) (χ : (R ⧸ N)ˣ →* Circle)
    (u : (integralAdeles R K ⧸ completedIdeal K N)ˣ) :
    quotientCompletedIdealMulChar K hN₀ χ u =
      χ (Units.map (quotientEquivQuotientCompletedIdeal K hN₀).symm.toMonoidHom u) := by
  simp [quotientCompletedIdealMulChar]

/-- At the image of a unit `u` of `R ⧸ N`, `quotientCompletedIdealMulChar` is `χ u`. -/
@[simp]
theorem quotientCompletedIdealMulChar_apply_quotientEquivQuotientCompletedIdeal (hN₀ : N ≠ ⊥)
    (χ : (R ⧸ N)ˣ →* Circle) (u : (R ⧸ N)ˣ) :
    quotientCompletedIdealMulChar K hN₀ χ (quotientEquivQuotientCompletedIdeal K hN₀ u) =
      χ u := by
  rw [show quotientEquivQuotientCompletedIdeal K hN₀ u =
      Units.map (quotientEquivQuotientCompletedIdeal K hN₀).toMonoidHom u from rfl,
    quotientCompletedIdealMulChar_apply_units]
  congr 2
  ext
  simp

end IsDedekindDomain.FiniteAdeleRing
