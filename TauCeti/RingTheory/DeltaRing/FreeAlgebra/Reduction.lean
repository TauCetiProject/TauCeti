/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.FreeAlgebra.CoefficientFrobenius
public import TauCeti.RingTheory.MvPolynomial.Expand
public import TauCeti.RingTheory.Ideal.Maps

/-!
# Faithful flatness of relative Frobenius on the free delta algebra modulo p

The reduced endomorphism fixes the coefficients and raises every delta
variable to the `p`-th power. This polynomial expansion is faithfully flat,
without any finiteness or perfection assumption on the coefficient ring.
-/

public noncomputable section

namespace TauCeti.FreeDeltaAlgebra

variable (p : ℕ) (A : Type*) [CommRing A] (S : Type*)

local notation "F" => FreeDeltaAlgebra p A S
local notation "M" T:max => Ideal.span {(p : T)}
local notation "q" T:max => Ideal.Quotient.mk (M T)
local notation "E" => MvPolynomial (S × ℕ) (A ⧸ M A)

private theorem cast_eq_zero (R : Type*) [CommRing R] : (p : R ⧸ M R) = 0 := by
  rw [← map_natCast (q R)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

private def toPoly : F ⧸ M F →+* E :=
  Ideal.Quotient.lift _ (eval₂ p (MvPolynomial.C.comp (q A))
    fun s n ↦ MvPolynomial.X (s, n)) <| by
      change M F ≤ RingHom.ker _
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast,
        ← map_natCast (MvPolynomial.C (σ := S × ℕ) (R := A ⧸ M A)), cast_eq_zero, map_zero]

private def fromPoly : E →+* F ⧸ M F :=
  MvPolynomial.eval₂Hom (Ideal.quotientMap _ (algebraMap A F) Ideal.span_natCast_le_comap)
    fun i ↦ (q F) (X i.1 i.2)

private theorem toPoly_X (s : S) (n : ℕ) :
    toPoly p A S ((q F) (X s n)) = MvPolynomial.X (s, n) := by
  rw [toPoly, Ideal.Quotient.lift_mk, eval₂_X]

private theorem toPoly_algebraMap (a : A) :
    toPoly p A S ((q F) (algebraMap A F a)) = MvPolynomial.C ((q A) a) := by
  rw [toPoly, Ideal.Quotient.lift_mk, eval₂_algebraMap, RingHom.comp_apply]

private theorem left_inv :
    (fromPoly p A S).comp (toPoly p A S) = RingHom.id _ := by
  have he : ((fromPoly p A S).comp (toPoly p A S)).comp (q F) = q F := by
    apply ringHom_ext
    · intro a
      rw [RingHom.comp_apply, RingHom.comp_apply, toPoly_algebraMap, fromPoly,
        MvPolynomial.eval₂Hom_C, Ideal.quotientMap_mk]
    · intro s n
      rw [RingHom.comp_apply, RingHom.comp_apply, toPoly_X, fromPoly, MvPolynomial.eval₂Hom_X']
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun he x

private theorem right_inv :
    (toPoly p A S).comp (fromPoly p A S) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [RingHom.comp_apply, fromPoly, MvPolynomial.eval₂Hom_C, Ideal.quotientMap_mk,
      toPoly_algebraMap, RingHom.id_apply]
  · rintro ⟨s, n⟩
    rw [RingHom.comp_apply, fromPoly, MvPolynomial.eval₂Hom_X', RingHom.id_apply]
    exact toPoly_X p A S s n

/-- Polynomial coordinates on the special fibre, including every delta iterate. -/
def equivMvPolynomialMod : F ⧸ M F ≃+* E :=
  RingEquiv.ofRingHom (toPoly p A S) (fromPoly p A S) (right_inv p A S) (left_inv p A S)

@[simp]
theorem equivMvPolynomialMod_X (s : S) (n : ℕ) :
    equivMvPolynomialMod p A S ((q F) (X s n)) = MvPolynomial.X (s, n) :=
  toPoly_X _ _ _ _ _

theorem equivMvPolynomialMod_algebraMap (a : A) :
    equivMvPolynomialMod p A S ((q F) (algebraMap A F a)) = MvPolynomial.C ((q A) a) :=
  toPoly_algebraMap _ _ _ _

/-- The reduction of the Frobenius substitution over the identity. -/
def relativeFrobeniusMod : F ⧸ M F →+* F ⧸ M F :=
  Ideal.quotientMap _ (frobeniusSubst p (RingHom.id A) id) Ideal.span_natCast_le_comap

@[simp]
theorem relativeFrobeniusMod_mk (x : F) :
    relativeFrobeniusMod p A S ((q F) x) =
      (q F) (frobeniusSubst p (RingHom.id A) id x) :=
  Ideal.quotientMap_mk

/-- On the special fibre the relative Frobenius is polynomial expansion. -/
theorem equivMvPolynomialMod_relativeFrobeniusMod (x : F ⧸ M F) :
    equivMvPolynomialMod p A S (relativeFrobeniusMod p A S x) =
      MvPolynomial.expand p (equivMvPolynomialMod p A S x) := by
  let e := (equivMvPolynomialMod p A S).toRingHom
  have he : (e.comp (relativeFrobeniusMod p A S)).comp (q F) =
      ((MvPolynomial.expand p).toRingHom.comp e).comp (q F) := by
    apply ringHom_ext
    · intro a
      simp only [e, RingHom.comp_apply, RingEquiv.coe_toRingHom,
        relativeFrobeniusMod_mk, frobeniusSubst_algebraMap, RingHom.id_apply,
        equivMvPolynomialMod_algebraMap]
      simp
    · intro s n
      simp [e, cast_eq_zero]
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun he x

/-- Faithful flatness in arbitrary rank, with no assumptions on the base. -/
theorem faithfullyFlat_relativeFrobeniusMod (hp : 0 < p) :
    (relativeFrobeniusMod p A S).FaithfullyFlat := by
  let e := equivMvPolynomialMod p A S
  have hh : relativeFrobeniusMod p A S =
      e.symm.toRingHom.comp ((MvPolynomial.expand p).toRingHom.comp e.toRingHom) := by
    apply RingHom.ext
    intro x
    exact e.eq_symm_apply.mpr (equivMvPolynomialMod_relativeFrobeniusMod p A S x)
  rw [hh]
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _
    (RingHom.FaithfullyFlat.stableUnderComposition _ _
      (.of_bijective e.bijective) (TauCeti.MvPolynomial.faithfullyFlat_expand hp))
    (.of_bijective e.symm.bijective)

variable {A S} {B T : Type*} [CommRing B] (f : A →+* B) (u : S → T)

local notation "G" => FreeDeltaAlgebra p B T

/-- The special-fibre coordinates are natural in both coefficients and variables. -/
theorem equivMvPolynomialMod_map (x : F ⧸ M F) :
    equivMvPolynomialMod p B T (Ideal.quotientMap (M G) (map p f u)
        Ideal.span_natCast_le_comap x) =
      MvPolynomial.rename (Prod.map u id) (MvPolynomial.map
        (Ideal.quotientMap (M B) f Ideal.span_natCast_le_comap)
        (equivMvPolynomialMod p A S x)) := by
  let g := Ideal.quotientMap (M G) (map p f u) Ideal.span_natCast_le_comap
  let h := Ideal.quotientMap (M B) f Ideal.span_natCast_le_comap
  let r := (MvPolynomial.rename (R := B ⧸ M B) (Prod.map u (@id ℕ))).toRingHom
  have he : ((equivMvPolynomialMod p B T).toRingHom.comp g).comp (q F) =
      ((r.comp (MvPolynomial.map h)).comp (equivMvPolynomialMod p A S).toRingHom).comp (q F) := by
    apply ringHom_ext
    · intro a
      simp only [g, RingHom.comp_apply, RingEquiv.coe_toRingHom, Ideal.quotientMap_mk,
        map_algebraMap, equivMvPolynomialMod_algebraMap]
      simp [r, h, Ideal.quotientMap_mk]
    · intro s n
      simp [r, g, Ideal.quotientMap_mk]
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun he x

end TauCeti.FreeDeltaAlgebra
