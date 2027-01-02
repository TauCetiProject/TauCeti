/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Sections of reduction in integrally closed local rings

Let `R` be a local ring that is integrally closed in a field `K`, such as a valuation subring of
`K`, and let `s` be a ring homomorphism section of reduction `R → ResidueField R`, so that the
image of `s` is a *coefficient field* of `R`. Whatever its origin, the image of a coefficient field
in `K` is relatively algebraically closed in `K`
(`TauCeti.isIntegrallyClosedIn_fieldRange_algebraMap_comp`). An element of `K` algebraic over the
coefficient field is integral over `R`, hence lies in `R`; its residue is then a root of the
minimal polynomial transported to the residue field, so that minimal polynomial has a root in the
coefficient field and, being irreducible, has degree one. In particular the coefficient field
contains the constant field of `K`.

Coefficient fields exist for complete local rings containing a field by Cohen's theorem
`TauCeti.exists_residueFieldSection`, and for Henselian local rings of residue characteristic zero
by `TauCeti.exists_residueFieldSection_of_charZero`.

## Main results

* `TauCeti.isIntegrallyClosedIn_fieldRange_algebraMap_comp`: in a local ring integrally closed in a
  field `K`, the image in `K` of any coefficient field is relatively algebraically closed in `K`.
* `TauCeti.algebraicClosure_bot_le_fieldRange_algebraMap_comp`: it contains the constant field of
  `K`.

## References

* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  Ann. of Math. (2) **198** (2023), no. 3, 1203–1227, proof of Proposition 3.2(3), Case 2.
-/

public section

namespace TauCeti

open IsLocalRing Polynomial

variable {R K : Type*} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
  [IsIntegrallyClosedIn R K]

/-- **Coefficient fields are relatively algebraically closed.** Let `R` be a local ring that is
integrally closed in a field `K`, for instance a valuation subring of `K`, and let `s` be a section
of reduction `R → ResidueField R`. Then the image of the coefficient field in `K` is relatively
algebraically closed in `K`: every element of `K` algebraic over it lies in it. -/
theorem isIntegrallyClosedIn_fieldRange_algebraMap_comp {s : ResidueField R →+* R}
    (hs : ∀ a, residue R (s a) = a) :
    IsIntegrallyClosedIn ((algebraMap R K).comp s).fieldRange K := by
  set E := ((algebraMap R K).comp s).fieldRange
  let e : ResidueField R ≃+* E := ((algebraMap R K).comp s).rangeRestrictFieldEquiv
  have he : (algebraMap E K).comp e.toRingHom = (algebraMap R K).comp s :=
    RingHom.ext fun a ↦ RingHom.rangeRestrictFieldEquiv_apply_coe _ a
  have hinj := (isIntegrallyClosedIn_iff.mp ‹IsIntegrallyClosedIn R K›).1
  refine isIntegrallyClosedIn_iff.mpr ⟨Subtype.val_injective, fun {x} hx ↦ ?_⟩
  -- Transport the minimal polynomial of `x` over `E` to the residue field, and lift it to `R`.
  let q : (ResidueField R)[X] := (minpoly E x).map e.symm.toRingHom
  have hq : minpoly E x = q.map e.toRingHom := by
    simp [q, Polynomial.map_map]
  have hQ : aeval x (q.map s) = 0 := by
    rw [aeval_def, eval₂_map, ← he, ← eval₂_map, ← hq, ← aeval_def, minpoly.aeval]
  -- So `x` is integral over `R`, hence comes from some `r ∈ R`.
  obtain ⟨r, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp
    ⟨q.map s, ((minpoly.monic hx).map _).map _, hQ⟩
  -- The residue of `r` is a root of `q`, so the minimal polynomial of `x` has a root in `E`.
  rw [aeval_algebraMap_apply, coe_aeval_eq_eval, ← map_zero (algebraMap R K)] at hQ
  have hroot : (q.map s).eval r = 0 := hinj hQ
  have hres : q.eval (residue R r) = 0 := by
    have h := congrArg (residue R) hroot
    rwa [map_zero, eval_map, hom_eval₂, show (residue R).comp s = RingHom.id _ from RingHom.ext hs,
      eval₂_id] at h
  have hdeg := degree_eq_one_of_irreducible_of_root (minpoly.irreducible hx)
    (x := e.toRingHom (residue R r)) (by rw [IsRoot, hq, eval_map, eval₂_at_apply, hres, map_zero])
  exact minpoly.degree_eq_one_iff.mp hdeg

/-- The image of a coefficient field of a local ring `R` integrally closed in a field `K` contains
the constant field of `K`, the relative algebraic closure of its prime field. -/
theorem algebraicClosure_bot_le_fieldRange_algebraMap_comp {s : ResidueField R →+* R}
    (hs : ∀ a, residue R (s a) = a) :
    (algebraicClosure (⊥ : Subfield K) K).toSubfield ≤ ((algebraMap R K).comp s).fieldRange := by
  set E := ((algebraMap R K).comp s).fieldRange
  have : IsIntegrallyClosedIn E K := isIntegrallyClosedIn_fieldRange_algebraMap_comp hs
  intro x hx
  rw [IntermediateField.mem_toSubfield, mem_algebraicClosure_iff'] at hx
  -- The prime subfield `⊥` of `K` lies in `E`, so `x` is also integral over `E`.
  let : Algebra (⊥ : Subfield K) E := (Subfield.inclusion bot_le).toAlgebra
  have : IsScalarTower (⊥ : Subfield K) E K := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp (hx.tower_top (A := E))
  exact y.property

end TauCeti
