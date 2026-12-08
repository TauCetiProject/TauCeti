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

These coordinates give an integral basis for permutation centralizers and allow coefficient
extension without a flatness assumption.

## References

* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §2.10.
* J. A. Green, *Polynomial Representations of GLₙ*, §2.
-/

public section
noncomputable section

open MulAction

namespace TauCeti.PermutationHecke

variable (G S A : Type*) [Group G] [MulAction G S] [CommRing A]

/-- Orbit values identify the permutation Hecke module with the free module on diagonal orbits.
The coefficient at an orbit is the value at any representative of that orbit. -/
def orbitCoeffs : permutationHeckeModule G S A ≃ₗ[A]
    (orbitRel.Quotient G (S × S) →₀ A) where
  toFun h := Finsupp.ofSupportFinite (fun q ↦ (h : S × S → A) q.out) <| by
    refine (mem_iff.mp h.property).2.subset ?_
    intro q hq
    exact ⟨q.out, hq, Quotient.out_eq q⟩
  invFun c := ⟨fun p ↦ c ⟦p⟧, mem_iff.mpr ⟨fun g p ↦ congrArg c (Quotient.sound ⟨g, rfl⟩), by
    refine c.support.finite_toSet.subset ?_
    rintro q ⟨p, hp, rfl⟩
    exact Finsupp.mem_support_iff.mpr hp⟩⟩
  left_inv h := by
    refine Subtype.ext (funext fun p ↦ ?_)
    obtain ⟨g, hg⟩ := Quotient.mk_out (s := orbitRel G (S × S)) p
    exact (congrArg (h : S × S → A) hg.symm).trans ((mem_iff.mp h.property).1 g p)
  right_inv c := Finsupp.ext fun q ↦ congrArg c (Quotient.out_eq q)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

variable {G S A}

/-- Orbit coordinates can be evaluated at any representative. -/
@[simp]
theorem orbitCoeffs_apply_mk (h : permutationHeckeModule G S A) (p : S × S) :
    orbitCoeffs G S A h ⟦p⟧ = (h : S × S → A) p := by
  obtain ⟨g, hg⟩ := Quotient.mk_out (s := orbitRel G (S × S)) p
  exact (congrArg (h : S × S → A) hg.symm).trans ((mem_iff.mp h.property).1 g p)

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

/-- Changing coefficients sends each orbit indicator to the same orbit indicator. -/
@[simp]
theorem map_orbitBasis {B : Type*} [CommRing B] (f : A →+* B)
    (q : orbitRel.Quotient G (S × S)) :
    map f (orbitBasis G S A q) = orbitBasis G S B q := by
  classical
  refine Subtype.ext (funext fun p ↦ ?_)
  simp [orbitBasis_apply, apply_ite f]

end TauCeti.PermutationHecke
