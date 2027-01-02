/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.DeltaRing.Basic
import TauCeti.RingTheory.DeltaRing.WittSection
import TauCeti.RingTheory.WittVector.GhostDerivation

/-!
# Absolute differentials of a perfect `δ`-ring

Let `A` be a `δ`-ring with Frobenius lift `φ x = x ^ p + p • δ x`. The derivation `d ∘ φ` along `φ`
is divisible by `p`: it is `p • F` for the divided Frobenius `F x = x ^ (p - 1) • d x + d (δ x)`. If
`A` is perfect, that is, if `φ` is bijective, then `F ∘ φ⁻¹` is a derivation with
`p • F (φ⁻¹ x) = d x`, and the endomorphism of `Ω¹_{A/ℤ}` attached to it is an inverse of
multiplication by `p`. Hence `Ω¹_{A/ℤ}` is uniquely `p`-divisible. This applies to the Witt vectors
of a perfect ring of characteristic `p`, by `TauCeti.DeltaRing.isPerfect_wittVector`.

## Main results

* `TauCeti.DeltaRing.IsPerfect.bijective_natCast_smul_kaehlerDifferential`: multiplication by `p` is
  bijective on the absolute differentials of a perfect `δ`-ring.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003),
  §2.2, Lemma 2.2.4, for the Witt vectors of a perfect field.
-/

public section

open KaehlerDifferential

namespace TauCeti

namespace DeltaRing

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]

/-- The divided Frobenius `F : x ↦ x ^ (p - 1) • d x + d (δ x)` on functions, with
`p • F x = d (φ x)`: the twisted derivation `F d` on Witt vectors of length two, composed with the
section `x ↦ (x, δ x)`. -/
private noncomputable def dividedFrobeniusD (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [DeltaRing p A] : A →+ Ω[A⁄ℤ] :=
  ((D ℤ A).truncatedGhostDeriv 1).comp (wittSection p A).toAddMonoidHom

private theorem ghostComponent_one_wittSection (x : A) :
    TruncatedWittVector.ghostComponent 1 (wittSection p A x) = frobenius p A x :=
  congr($(ghostComponent_one_comp_wittSection p A) x)

/-- The divided Frobenius is a derivation along the Frobenius lift. -/
private theorem dividedFrobeniusD_mul (x y : A) :
    dividedFrobeniusD p A (x * y) =
      frobenius p A x • dividedFrobeniusD p A y + frobenius p A y • dividedFrobeniusD p A x := by
  simp [dividedFrobeniusD, Derivation.truncatedGhostDeriv_mul, ghostComponent_one_wittSection]

private theorem natCast_smul_dividedFrobeniusD (x : A) :
    (p : A) • dividedFrobeniusD p A x = D ℤ A (frobenius p A x) := by
  have h := (D ℤ A).map_truncatedGhostComponent 1 (wittSection p A x)
  simpa [dividedFrobeniusD, ghostComponent_one_wittSection, Nat.cast_smul_eq_nsmul] using h.symm

/-- On a perfect `δ`-ring, the derivation `d / p`. -/
private noncomputable def IsPerfect.dividedD (h : IsPerfect p A) : Derivation ℤ A Ω[A⁄ℤ] :=
  Derivation.mk' ((dividedFrobeniusD p A).comp h.frobeniusEquiv.symm.toAddMonoidHom).toIntLinearMap
    fun x y ↦ by simp [dividedFrobeniusD_mul]

/-- **The absolute differentials of a perfect `δ`-ring are uniquely `p`-divisible.** -/
theorem IsPerfect.bijective_natCast_smul_kaehlerDifferential (h : IsPerfect p A) :
    Function.Bijective fun ω : Ω[A⁄ℤ] ↦ (p : A) • ω := by
  have key : (p : A) • h.dividedD.liftKaehlerDifferential = LinearMap.id := by
    ext x
    simp [dividedD, natCast_smul_dividedFrobeniusD]
  refine Function.bijective_iff_has_inverse.2 ⟨h.dividedD.liftKaehlerDifferential,
    fun ω ↦ ?_, fun ω ↦ congr($key ω)⟩
  simpa using congr($key ω)

end DeltaRing

end TauCeti
