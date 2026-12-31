/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Induced maps between residue fields of local rings

This file provides typeclass infrastructure for maps and equivalences between residue fields
induced by local ring homomorphisms and ring isomorphisms of local rings, allowing semilinear
maps and equivalences (including their identity, composition, and inverse laws) to be stated
directly over `IsLocalRing.ResidueField.map` and `IsLocalRing.ResidueField.mapEquiv`.

## Main declarations

* `IsLocalRing.ResidueField.ringHomId_map`, `IsLocalRing.ResidueField.ringHomId_mapEquiv`,
  `IsLocalRing.ResidueField.ringHomId_mapEquiv_symm`: identity instances for residue-field maps.
* `IsLocalRing.ResidueField.ringHomInvPair_mapEquiv`,
  `IsLocalRing.ResidueField.ringHomInvPair_mapEquiv_symm`: inverse-pair instances for
  `ResidueField.mapEquiv σ` and `ResidueField.mapEquiv σ.symm`.
* `IsLocalRing.ResidueField.ringHomCompTriple_map`,
  `IsLocalRing.ResidueField.ringHomCompTriple_mapEquiv`: low-priority composition-triple instances
  for induced residue-field maps and equivalences.
* `IsLocalRing.ResidueField.finrank_eq_of_ringEquiv`: the degree of the residue field extension of a
  local algebra is invariant under compatible ring isomorphisms.
* `IsLocalRing.map_maximalIdeal_le_of_residue_eq`: a homomorphism which induces a map of residue
  fields maps the maximal ideal into the maximal ideal.
* `IsLocalRing.isUnit_and_not_isUnit_of_transcendental`: if `φ a = u * φ b` for a local
  homomorphism `φ` and the residue of `u` is transcendental over the residue field of the source,
  then `u` is a unit and neither `a` nor `b` is.
-/

public section

namespace IsLocalRing

/-- A commutative square with vertical ring isomorphisms transports finiteness of the
induced maps on residue fields. -/
theorem _root_.RingHom.finite_residueFieldMap_of_comm
    {A B A' B' : Type*} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing A'] [IsLocalRing B']
    (f : A' →+* B') [IsLocalHom f] (φ : A →+* B) [IsLocalHom φ]
    (eL : A' ≃+* A) (eR : B' ≃+* B)
    (hcomm : eR.toRingHom.comp f = φ.comp eL.toRingHom)
    (hfin : (ResidueField.map φ).Finite) :
    (ResidueField.map f).Finite := by
  let : IsLocalHom eL.toRingHom := isLocalHom_toRingHom eL
  let : IsLocalHom eR.toRingHom := isLocalHom_toRingHom eR
  have hres : (ResidueField.map eR.toRingHom).comp (ResidueField.map f) =
      (ResidueField.map φ).comp (ResidueField.map eL.toRingHom) := by
    rw [← ResidueField.map_comp, ← ResidueField.map_comp]
    simp only [hcomm]
  have heq : ResidueField.map f =
      (ResidueField.mapEquiv eR).symm.toRingHom.comp
        ((ResidueField.map φ).comp (ResidueField.mapEquiv eL).toRingHom) :=
    RingHom.ext fun z ↦ by
      apply (ResidueField.mapEquiv eR).injective
      simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply, ResidueField.mapEquiv_apply] using
        congrFun (congrArg DFunLike.coe hres) z
  rw [heq]
  have hR := RingHom.Finite.of_surjective _ (ResidueField.mapEquiv eR).symm.surjective
  have hL := RingHom.Finite.of_surjective _ (ResidueField.mapEquiv eL).surjective
  exact hR.comp (hfin.comp hL)

/-- **Isomorphic local extensions have the same residue degree**: ring isomorphisms `i : R ≃+* R'`
and `j : S ≃+* S'` of local rings that commute with the local algebra maps `R → S` and `R' → S'`
give `[k_S : k_R] = [k_S' : k_R']`. -/
theorem ResidueField.finrank_eq_of_ringEquiv {R S R' S' : Type*}
    [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing R'] [IsLocalRing S']
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra R' S'] [IsLocalHom (algebraMap R' S')]
    (i : R ≃+* R') (j : S ≃+* S') (h : ∀ x, j (algebraMap R S x) = algebraMap R' S' (i x)) :
    Module.finrank (ResidueField R) (ResidueField S) =
      Module.finrank (ResidueField R') (ResidueField S') := by
  refine Algebra.finrank_eq_of_equiv_equiv (mapEquiv i) (mapEquiv j) (RingHom.ext fun x ↦ ?_)
  obtain ⟨x, rfl⟩ := residue_surjective x
  simp [h]

section ResidueField

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [IsLocalRing R] [IsLocalRing S] [IsLocalRing T]

/-- A homomorphism of local rings which induces a map of the residue fields maps the maximal ideal
into the maximal ideal. -/
theorem map_maximalIdeal_le_of_residue_eq {φ : R →+* S}
    {τ : ResidueField R →+* ResidueField S} (hφ : ∀ x, residue S (φ x) = τ (residue R x)) :
    (maximalIdeal R).map φ ≤ maximalIdeal S :=
  Ideal.map_le_iff_le_comap.2 fun x hx => by
    rw [Ideal.mem_comap, ← residue_eq_zero_iff, hφ, (residue_eq_zero_iff x).2 hx, map_zero]

/-- `ResidueField.map (RingHom.id R)` is propositionally the identity ring homomorphism. -/
instance ResidueField.ringHomId_map :
    RingHomId (ResidueField.map (RingHom.id R)) where
  eq_id := ResidueField.map_id

/-- `ResidueField.mapEquiv (RingEquiv.refl R)` is propositionally the identity ring homomorphism. -/
instance ResidueField.ringHomId_mapEquiv :
    RingHomId (ResidueField.mapEquiv (RingEquiv.refl R) : ResidueField R →+* ResidueField R) where
  eq_id := RingHom.ext fun x ↦ by simp

/-- `ResidueField.mapEquiv (RingEquiv.refl R).symm` is propositionally the identity ring
homomorphism. -/
instance ResidueField.ringHomId_mapEquiv_symm :
    RingHomId (ResidueField.mapEquiv (RingEquiv.refl R).symm :
      ResidueField R →+* ResidueField R) where
  eq_id := RingHom.ext fun x ↦ by simp

/-- `ResidueField.mapEquiv σ` and `ResidueField.mapEquiv σ.symm` form an inverse pair of ring
homomorphisms, allowing semilinear equivalences over `ResidueField.mapEquiv σ`. -/
instance ResidueField.ringHomInvPair_mapEquiv (σ : R ≃+* S) :
    RingHomInvPair (ResidueField.mapEquiv σ : ResidueField R →+* ResidueField S)
      (ResidueField.mapEquiv σ.symm : ResidueField S →+* ResidueField R) := by
  simpa only [ResidueField.mapEquiv.symm] using
    RingHomInvPair.of_ringEquiv (ResidueField.mapEquiv σ)

/-- `ResidueField.mapEquiv σ.symm` and `ResidueField.mapEquiv σ` form the reverse inverse pair
of ring homomorphisms, supplying the inverse residue-field map needed for semilinear
equivalences over `ResidueField.mapEquiv σ.symm`. -/
instance (priority := high) ResidueField.ringHomInvPair_mapEquiv_symm (σ : R ≃+* S) :
    RingHomInvPair (ResidueField.mapEquiv σ.symm : ResidueField S →+* ResidueField R)
      (ResidueField.mapEquiv σ : ResidueField R →+* ResidueField S) :=
  RingHomInvPair.symm (ResidueField.mapEquiv σ : ResidueField R →+* ResidueField S)
    (ResidueField.mapEquiv σ.symm : ResidueField S →+* ResidueField R)

/-- Induced maps on residue fields compose functorially. -/
instance (priority := low) ResidueField.ringHomCompTriple_map
    (f : R →+* S) (g : S →+* T) [IsLocalHom f] [IsLocalHom g] :
    RingHomCompTriple (ResidueField.map f) (ResidueField.map g) (ResidueField.map (g.comp f)) where
  comp_eq := (ResidueField.map_comp f g).symm

/-- Induced equivalences on residue fields compose functorially. -/
instance (priority := low) ResidueField.ringHomCompTriple_mapEquiv
    (σ : R ≃+* S) (τ : S ≃+* T) :
    RingHomCompTriple (ResidueField.mapEquiv σ : ResidueField R →+* ResidueField S)
      (ResidueField.mapEquiv τ : ResidueField S →+* ResidueField T)
      (ResidueField.mapEquiv (σ.trans τ) : ResidueField R →+* ResidueField T) where
  comp_eq := by
    rw [← RingEquiv.toRingHom_trans, ← ResidueField.mapEquiv_trans]

open Polynomial in
/-- Let `φ : A →+* B` be a local homomorphism of local rings with `φ a = u * φ b`. If the residue
of `u` is transcendental over the residue field of `A` (no nonzero polynomial over it vanishes at
the residue of `u` along `ResidueField.map φ`), then `u` is a unit and neither `a` nor `b` is a
unit: otherwise the residue of `u` would be `0` or the quotient of the residues of `a` and `b`. -/
theorem isUnit_and_not_isUnit_of_transcendental (φ : R →+* S) [IsLocalHom φ] {a b : R} {u : S}
    (hab : φ a = u * φ b)
    (hu : ∀ p : (ResidueField R)[X], p.eval₂ (ResidueField.map φ) (residue S u) = 0 → p = 0) :
    IsUnit u ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
  have hu' : IsUnit u := by
    by_contra h
    exact X_ne_zero (hu X (by simp [(residue_eq_zero_iff u).mpr ((mem_maximalIdeal u).mpr h)]))
  -- `a` is a unit exactly when `b` is.
  have hab' : IsUnit a ↔ IsUnit b := by
    constructor
    · intro ha
      have : IsUnit (u * φ b) := hab ▸ ha.map φ
      exact (isUnit_map_iff φ b).mp (isUnit_of_mul_isUnit_right this)
    · intro hb'
      exact (isUnit_map_iff φ a).mp (hab ▸ hu'.mul (hb'.map φ))
  refine ⟨hu', fun ha ↦ ?_, fun hb' ↦ ?_⟩
  all_goals
    have ha : IsUnit a := by tauto
    have hb' : IsUnit b := by tauto
    -- The residue of `u` would be the root `residue a / residue b` of a linear polynomial.
    have hb0 : residue R b ≠ 0 := (residue_ne_zero_iff_isUnit b).mpr hb'
    refine X_sub_C_ne_zero (residue R a * (residue R b)⁻¹) (hu _ ?_)
    have : ResidueField.map φ (residue R b) ≠ 0 := (_root_.map_ne_zero _).mpr hb0
    rw [ResidueField.map_residue] at this
    rw [eval₂_sub, eval₂_X, eval₂_C, map_mul, map_inv₀, ResidueField.map_residue,
      ResidueField.map_residue, hab, map_mul, mul_inv_cancel_right₀ this, sub_self]

end ResidueField

end IsLocalRing
