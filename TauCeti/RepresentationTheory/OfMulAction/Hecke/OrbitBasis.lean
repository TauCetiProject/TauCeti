/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.OfMulAction.Hecke.Map

/-!
# Orbit coordinates for permutation Hecke algebras

A permutation Hecke function is constant on each diagonal orbit and is supported on finitely
many such orbits. Thus its orbit values identify its underlying module with the free module on
the diagonal orbit space. The resulting basis consists of orbit indicators. Neither the orbits
nor the underlying permutation set need be finite for this module identification.

When the action has finitely many group orbits and finite point-stabilizer orbits, these
coordinates give an integral basis for the full permutation centralizer and allow coefficient
extension without a flatness assumption.

## References

* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §2.10.
* J. A. Green, *Polynomial Representations of GLₙ*, §2.
* D. Benson and S. Doty, *Schur–Weyl duality over finite fields*, §3, equation (2),
  for the tensor-word centralizer over arbitrary commutative rings.
-/

public section
noncomputable section

open MulAction

namespace TauCeti.PermutationHecke

variable (G S A : Type*) [Group G] [MulAction G S] [Semiring A]

/-- Orbit values identify the permutation Hecke module with the free module on diagonal orbits.
The coefficient at an orbit is the value at any representative of that orbit.
This is the finite-orbit-support counterpart of Mathlib's `Setoid.liftFinsuppEquiv`:
equivalence classes may be infinite because support is measured on the orbit space. -/
def orbitCoeffs : permutationHeckeModule G S A ≃ₗ[A]
    (orbitRel.Quotient G (S × S) →₀ A) where
  toFun h := Finsupp.ofSupportFinite
    (TauCeti.MulAction.orbitRelQuotientLift (h : S × S → A) (mem_iff.mp h.property).1) <| by
    have hf := (mem_iff.mp h.property).2
    rw [← TauCeti.MulAction.orbitRelQuotientLift_comp_mk
      (hf := (mem_iff.mp h.property).1), Function.support_comp_eq_preimage,
      Set.image_preimage_eq _ Quotient.mk_surjective] at hf
    exact hf
  invFun c := ⟨fun p ↦ c ⟦p⟧, mem_iff.mpr ⟨fun g p ↦ by
    simp only [orbitRel.Quotient.quotient_smul_eq], by
    simpa only [← Function.comp_def, Function.support_comp_eq_preimage,
      Set.image_preimage_eq _ Quotient.mk_surjective] using
      (Set.finite_coe_iff.mp c.hasFiniteSupport)⟩⟩
  left_inv h := Subtype.ext (funext fun p ↦ by
    simp only [Finsupp.ofSupportFinite_coe, TauCeti.MulAction.orbitRelQuotientLift_mk])
  right_inv c := Finsupp.ext fun q ↦ Quotient.inductionOn q fun p ↦ by
    simp only [Finsupp.ofSupportFinite_coe, TauCeti.MulAction.orbitRelQuotientLift_mk]
  map_add' _ _ := by
    ext q
    induction q using Quotient.inductionOn with | h p => ?_
    simp [TauCeti.MulAction.orbitRelQuotientLift_mk]
  map_smul' _ _ := by
    ext q
    induction q using Quotient.inductionOn with | h p => ?_
    simp [TauCeti.MulAction.orbitRelQuotientLift_mk]

variable {G S A}

/-- Orbit coordinates can be evaluated at any representative. -/
@[simp]
theorem orbitCoeffs_apply_mk (h : permutationHeckeModule G S A) (p : S × S) :
    orbitCoeffs G S A h ⟦p⟧ = (h : S × S → A) p := by
  dsimp only [orbitCoeffs, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.ofSupportFinite_coe, TauCeti.MulAction.orbitRelQuotientLift_mk]

/-- Recover a Hecke function by reading the coefficient of the orbit of its argument. -/
@[simp]
theorem orbitCoeffs_symm_apply (c : orbitRel.Quotient G (S × S) →₀ A) (p : S × S) :
    ((orbitCoeffs G S A).symm c : S × S → A) p = c ⟦p⟧ := (rfl)

/-- Coefficient change acts pointwise on orbit coordinates. -/
@[simp]
theorem orbitCoeffs_map {B : Type*} [Semiring B] (f : A →+* B)
    (h : permutationHeckeModule G S A) :
    orbitCoeffs G S B (map f h) = (orbitCoeffs G S A h).mapRange f f.map_zero := by
  ext q
  induction q using Quotient.inductionOn with | h p => ?_
  simp

variable (G S A)

/-- The integral orbit-indicator basis of the permutation Hecke module. -/
def orbitBasis : Module.Basis (orbitRel.Quotient G (S × S)) A (permutationHeckeModule G S A) :=
  Module.Basis.ofRepr (orbitCoeffs G S A)

variable {G S A}

/-- The orbit basis has the orbit-value coordinate map. -/
@[simp]
theorem orbitBasis_repr : (orbitBasis G S A).repr = orbitCoeffs G S A := (rfl)

open Classical in
/-- A basis vector is the indicator of its diagonal orbit. -/
@[simp]
theorem orbitBasis_apply (q : orbitRel.Quotient G (S × S)) (p : S × S) :
    (orbitBasis G S A q : S × S → A) p = if ⟦p⟧ = q then 1 else 0 := by
  simp [orbitBasis, Module.Basis.coe_ofRepr, Finsupp.single_apply, eq_comm]

/-- The orbit basis agrees with the bundled diagonal-orbit indicator. -/
theorem orbitBasis_mk (p : S × S) :
    orbitBasis G S A ⟦p⟧ = ⟨Set.indicator (orbit G p) 1, indicator_orbit_mem p⟩ := by
  classical
  refine Subtype.ext (funext fun t ↦ ?_)
  simp [orbitBasis_apply, Set.indicator_apply, ← orbitRel.Quotient.mem_orbit,
    orbitRel.Quotient.orbit_mk]

/-- Changing coefficients sends each orbit indicator to the same orbit indicator. -/
@[simp]
theorem map_orbitBasis {B : Type*} [Semiring B] (f : A →+* B)
    (q : orbitRel.Quotient G (S × S)) :
    map f (orbitBasis G S A q) = orbitBasis G S B q := by
  induction q using Quotient.inductionOn with | h p => ?_
  simpa only [orbitBasis_mk] using map_indicator_orbit f p

end TauCeti.PermutationHecke
