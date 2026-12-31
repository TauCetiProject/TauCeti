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

Coefficient change along any semiring homomorphism preserves the orbit indicators, so its
image spans the target module (`TauCeti.PermutationHecke.span_range_map_eq_top`).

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
    refine (mem_iff.mp h.property).2.subset ?_
    intro q hq
    induction q using Quotient.inductionOn with | h p => ?_
    exact ⟨p, by simpa only [Function.mem_support,
      TauCeti.MulAction.orbitRelQuotientLift_mk] using hq, rfl⟩
  invFun c := ⟨fun p ↦ c ⟦p⟧, mem_iff.mpr ⟨fun g p ↦ by
    simp only [orbitRel.Quotient.quotient_smul_eq], by
    refine c.support.finite_toSet.subset ?_
    rintro q ⟨p, hp, rfl⟩
    exact Finsupp.mem_support_iff.mpr hp⟩⟩
  left_inv h := Subtype.ext (funext fun p ↦ TauCeti.MulAction.orbitRelQuotientLift_mk p)
  right_inv c := Finsupp.ext fun q ↦
    Quotient.inductionOn q fun p ↦ TauCeti.MulAction.orbitRelQuotientLift_mk p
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
    orbitCoeffs G S A h ⟦p⟧ = (h : S × S → A) p :=
  TauCeti.MulAction.orbitRelQuotientLift_mk p

/-- Recover a Hecke function by reading the coefficient of the orbit of its argument. -/
@[simp]
theorem orbitCoeffs_symm_apply (c : orbitRel.Quotient G (S × S) →₀ A) (p : S × S) :
    ((orbitCoeffs G S A).symm c : S × S → A) p = c ⟦p⟧ := (rfl)

variable (G S A)

/-- The integral orbit-indicator basis of the permutation Hecke module. -/
def orbitBasis : Module.Basis (orbitRel.Quotient G (S × S)) A (permutationHeckeModule G S A) :=
  Module.Basis.ofRepr (orbitCoeffs G S A)

variable {G S A}

/-- The coordinate of a Hecke function at an orbit is its value at any point of that orbit. -/
@[simp]
theorem orbitBasis_repr_mk (h : permutationHeckeModule G S A) (p : S × S) :
    (orbitBasis G S A).repr h ⟦p⟧ = (h : S × S → A) p :=
  orbitCoeffs_apply_mk h p

open Classical in
/-- A basis vector is the indicator of its diagonal orbit. -/
@[simp]
theorem orbitBasis_apply (q : orbitRel.Quotient G (S × S)) (p : S × S) :
    (orbitBasis G S A q : S × S → A) p = if ⟦p⟧ = q then 1 else 0 := by
  classical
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

variable (G S) in
/-- For any semiring homomorphism `f : A →+* B`, every element of the permutation Hecke module
over `B` is a `B`-linear combination of images of elements over `A`. -/
theorem span_range_map_eq_top {B : Type*} [Semiring B] (f : A →+* B) :
    Submodule.span B (Set.range (map (G := G) (S := S) f)) = ⊤ :=
  eq_top_iff.mpr <| (orbitBasis G S B).span_eq.ge.trans <| Submodule.span_mono <|
    Set.range_subset_iff.mpr fun q ↦ ⟨orbitBasis G S A q, map_orbitBasis f q⟩

end TauCeti.PermutationHecke
