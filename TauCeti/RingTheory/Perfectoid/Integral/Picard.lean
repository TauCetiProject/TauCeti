/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import TauCeti.RingTheory.PicardGroup.Frobenius
import TauCeti.RingTheory.PicardGroup.WittVector
import TauCeti.RingTheory.WittVector.Quotient.Basic

/-!
# Picard groups of integral perfectoid rings

Let `A` be an integral perfectoid ring in which `p` is not a unit, that is, a nonzero one, and let
`A♭` be its tilt. The projections `A♭ ← W(A♭) → A`, the zeroth Witt coordinate and Fontaine's map
`θ`, induce isomorphisms of Picard groups. Hence `Pic A♭ ≃ Pic A`, naturally for homomorphisms
between such rings. The tilt is perfect of characteristic `p`, so its Frobenius is an automorphism,
which acts on `Pic A♭` by the `p`-th power; therefore the `p`-th power map of `Pic A` is bijective.
This last statement also holds for the zero ring, so it needs no condition on `p`. The ring `A` may
have `p`-torsion, and may have characteristic `p`.

The isomorphism is compatible with the ring homomorphisms `A♭ → A ⧸ p ← A`: an invertible
`A♭`-module and the corresponding invertible `A`-module have the same reduction to `A ⧸ p`.

## Main definitions

* `TauCeti.Perfectoid.IsIntegralPerfectoid.picTiltEquiv`: the isomorphism `Pic A♭ ≃* Pic A`,
  when `p` is not a unit in `A`.

## Main results

* `TauCeti.Perfectoid.IsIntegralPerfectoid.mapRingHom_fontaineTheta_bijective`: Fontaine's map
  `θ : W(A♭) → A` induces a bijection on Picard groups, when `p` is not a unit in `A`.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.picTiltEquiv_mapRingHom_map`: naturality of
  `Pic A♭ ≃* Pic A` for homomorphisms `A → B`, when `p` is not a unit in `A` or in `B`.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.pic_pow_left_bijective`: the Picard group of an integral
  perfectoid ring, possibly zero, is uniquely `p`-divisible.

## References

* B. Bhatt, P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Corollary 9.7 and its proof.
-/

public section

noncomputable section

open CommRing Ideal WittVector

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]

section Tilt

variable [Fact ¬IsUnit (p : A)]

/-- Fontaine's map `θ : W(A♭) → A` of an integral perfectoid ring `A` in which `p` is not a unit
induces a bijection on Picard groups. -/
theorem mapRingHom_fontaineTheta_bijective :
    Function.Bijective (Pic.mapRingHom (fontaineTheta A p)) := by
  obtain ⟨g, -, hg⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  have : IsAdicComplete ((RingHom.ker (fontaineTheta A p)).map constantCoeff) (PreTilt A p) := by
    rw [hg, map_constantCoeff_span_singleton]
    exact isAdicComplete_span_coeff_zero hg
  exact (Pic.mapRingHom_quotientMk_ker_bijective_iff surjective_fontaineTheta).mp
    (Pic.mapRingHom_wittVectorQuotientMk_bijective _)

variable (p A) in
/-- The Picard groups of an integral perfectoid ring `A` in which `p` is not a unit and of its tilt
`A♭` are isomorphic: the base changes of an invertible `W(A♭)`-module along `W(A♭) → A♭` and along
Fontaine's map `θ : W(A♭) → A` correspond. -/
def picTiltEquiv : Pic (PreTilt A p) ≃* Pic A :=
  (MulEquiv.ofBijective _
      (Pic.mapRingHom_constantCoeff_bijective (p := p) (S := PreTilt A p))).symm.trans
    (MulEquiv.ofBijective _ mapRingHom_fontaineTheta_bijective)

/-- The isomorphism `Pic A♭ ≃* Pic A` sends the base change to `A♭` of an invertible
`W(A♭)`-module to its base change along Fontaine's map. -/
@[simp]
theorem picTiltEquiv_mapRingHom_constantCoeff (L : Pic (WittVector p (PreTilt A p))) :
    picTiltEquiv p A (Pic.mapRingHom constantCoeff L) = Pic.mapRingHom (fontaineTheta A p) L := by
  rw [picTiltEquiv, MulEquiv.trans_apply, MulEquiv.ofBijective_apply]
  congr 1
  rw [MulEquiv.symm_apply_eq, MulEquiv.ofBijective_apply]

/-- The inverse isomorphism `Pic A ≃* Pic A♭` sends the base change along Fontaine's map of an
invertible `W(A♭)`-module to its base change to `A♭`. -/
@[simp]
theorem picTiltEquiv_symm_mapRingHom_fontaineTheta (L : Pic (WittVector p (PreTilt A p))) :
    (picTiltEquiv p A).symm (Pic.mapRingHom (fontaineTheta A p) L) =
      Pic.mapRingHom constantCoeff L := by
  rw [MulEquiv.symm_apply_eq, picTiltEquiv_mapRingHom_constantCoeff]

/-- Corresponding classes of `Pic A♭` and `Pic A` have the same image in `Pic (A ⧸ p)`. -/
@[simp]
theorem mapRingHom_quotientMk_picTiltEquiv (L : Pic (PreTilt A p)) :
    Pic.mapRingHom (Ideal.Quotient.mk (span {(p : A)})) (picTiltEquiv p A L) =
      Pic.mapRingHom (PreTilt.coeff 0) L := by
  obtain ⟨L, rfl⟩ := (Pic.mapRingHom_constantCoeff_bijective (p := p)).surjective L
  rw [picTiltEquiv_mapRingHom_constantCoeff, Pic.mapRingHom_mapRingHom, Pic.mapRingHom_mapRingHom]
  congr 2
  exact RingHom.ext mk_fontaineTheta

/-- The isomorphism `Pic A♭ ≃* Pic A` is natural for ring homomorphisms `A → B` between integral
perfectoid rings in which `p` is not a unit. -/
theorem picTiltEquiv_mapRingHom_map {B : Type*} [CommRing B] [IsIntegralPerfectoid p B]
    [Fact ¬IsUnit (p : B)] (f : A →+* B) (L : Pic (PreTilt A p)) :
    picTiltEquiv p B (Pic.mapRingHom (PreTilt.map p f) L) =
      Pic.mapRingHom f (picTiltEquiv p A L) := by
  obtain ⟨L, rfl⟩ := (Pic.mapRingHom_constantCoeff_bijective (p := p)).surjective L
  have h : (PreTilt.map p f).comp (constantCoeff (p := p)) =
      constantCoeff.comp (WittVector.map (PreTilt.map p f)) :=
    RingHom.ext fun x ↦ (map_coeff (PreTilt.map p f) x 0).symm
  rw [Pic.mapRingHom_mapRingHom, h, ← Pic.mapRingHom_mapRingHom,
    picTiltEquiv_mapRingHom_constantCoeff, picTiltEquiv_mapRingHom_constantCoeff,
    Pic.mapRingHom_mapRingHom, Pic.mapRingHom_mapRingHom, theta_natural_comp]

end Tilt

variable (p A) in
/-- **The Picard group of an integral perfectoid ring is uniquely `p`-divisible**: `L ↦ L ^ p` is a
bijection of `Pic A` (Bhatt–Scholze, *Prisms and prismatic cohomology*, Corollary 9.7). The zero
ring is included. -/
theorem pic_pow_left_bijective : Function.Bijective fun L : Pic A ↦ L ^ p := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Function.bijective_of_subsingleton _
  · have : Fact ¬IsUnit (p : A) := ⟨not_isUnit_natCast⟩
    exact (picTiltEquiv p A).bijective.bijective_pow_iff.mp
      (Pic.pow_left_bijective (R := PreTilt A p) p)

end TauCeti.Perfectoid.IsIntegralPerfectoid
