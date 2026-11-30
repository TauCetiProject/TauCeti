/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Clifford.ProjectiveExtension
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.PGL.Basic

/-!
# The canonical projective extension to the inertia group

Let `A` be a nonzero finite-dimensional representation of a normal subgroup `N` of `G` whose
equivariant endomorphisms are scalars, and fix a basis of `A`. Every element `g` of the inertia
group of `A` is implemented by a linear automorphism `T` of `A` carrying the action of `n` to the
action of `g n g⁻¹`, and any two such `T` differ by a nonzero scalar. So `g ↦ [T]` is a well
defined homomorphism `TauCeti.inertiaToPGL A hScalar b` from the inertia group to `PGL(ι, k)`.

Its value at `g` is the class of every operator implementing conjugation by `g`, so it is the
unique homomorphism whose values are classes of such operators. On `N` it is the class of the
action of `N`, and it implements the conjugation action of the inertia group on the classes of
the operators of `N`. Uniqueness holds among extensions whose values implement conjugation, not
among all homomorphisms to `PGL` extending the class of `A` on `N`.

## Main definitions

* `TauCeti.inertiaToPGL`: the canonical projective extension of `A` to its inertia group.

## Main results

* `TauCeti.inertiaToPGL_apply_of_intertwines`: its value is the class of any operator
  implementing conjugation.
* `TauCeti.inertiaToPGL_apply_coe`: on `N` it is the class of the action of `N`.
* `TauCeti.inertiaToPGL_mul_mul_inv`: it implements conjugation on the classes of `N`.
* `TauCeti.eq_inertiaToPGL`: uniqueness among extensions whose values implement conjugation.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Lemma 2.2.2 (the canonical projective extension of an irreducible MCG-finite
  representation to the stabilizer of its class).
* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 11.
-/

public section

namespace TauCeti

open CategoryTheory _root_.Representation

open scoped MatrixGroups

universe u v

variable {k : Type u} {G : Type v} [Field k] [Group G]
  {N : Subgroup G} [N.Normal] (A : FDRep k N) [Nontrivial A]
  (hScalar : ∀ f : A ⟶ A, ∃ c : k, c • 𝟙 A = f)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k A)

omit [N.Normal] [Nontrivial A] in
/-- The linear automorphism of `A` by which an element of `N` acts. -/
noncomputable def fdRepAut (n : N) : A ≃ₗ[k] A :=
  LinearMap.GeneralLinearGroup.generalLinearEquiv k A (A.ρ.toHomUnits n)

omit [N.Normal] [Nontrivial A] in
@[simp]
theorem fdRepAut_apply (n : N) (x : A) : fdRepAut A n x = A.ρ n x := by
  simp [fdRepAut]

/-- **The canonical projective extension** of `A` to its inertia group: `g` goes to the class of
an operator implementing conjugation by `g` on the action of `N`. -/
noncomputable def inertiaToPGL : inertia A →* PGL(ι, k) :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_isProjectiveRep_inertia_restrict_eq A hScalar))).1.toPGL b

include hScalar in
/-- Operators implementing the same conjugation have the same class in `PGL`. -/
theorem mk_toGL_eq_of_intertwines {g : G} {T T' : A ≃ₗ[k] A}
    (hT : ∀ n x, T (A.ρ n x) = A.ρ (MulAut.conjNormal g n) (T x))
    (hT' : ∀ n x, T' (A.ρ n x) = A.ρ (MulAut.conjNormal g n) (T' x)) :
    Matrix.ProjGenLinGroup.mk (b.toGL T) = Matrix.ProjGenLinGroup.mk (b.toGL T') := by
  obtain ⟨c, hc⟩ := A.exists_unit_smul_of_intertwines hScalar
    (σ := A.ρ.comp (MulAut.conjNormal g).toMonoidHom) T T' hT hT'
  have hTc : T = LinearEquiv.smulOfUnit c * T' := LinearEquiv.ext fun x ↦ by
    simp [hc, LinearEquiv.smulOfUnit_apply]
  rw [hTc, map_mul, map_mul, Module.Basis.toGL_smulOfUnit, Matrix.ProjGenLinGroup.mk_scalar,
    one_mul]

/-- The value of the canonical projective extension at `g` is the class of any operator
implementing conjugation by `g`. -/
theorem inertiaToPGL_apply_of_intertwines (g : inertia A) (T : A ≃ₗ[k] A)
    (hT : ∀ n x, T (A.ρ n x) = A.ρ (MulAut.conjNormal (g : G) n) (T x)) :
    inertiaToPGL A hScalar b g = Matrix.ProjGenLinGroup.mk (b.toGL T) := by
  have h := Classical.choose_spec (Classical.choose_spec
    (exists_isProjectiveRep_inertia_restrict_eq A hScalar))
  rw [inertiaToPGL, IsProjectiveRep.toPGL_apply]
  exact mk_toGL_eq_of_intertwines A hScalar b (h.2.2 g) hT

/-- On `N` the canonical projective extension is the class of the action of `N`. -/
theorem inertiaToPGL_apply_coe (n : N) :
    inertiaToPGL A hScalar b ⟨n, le_inertia A n.property⟩ =
      Matrix.ProjGenLinGroup.mk (b.toGL (fdRepAut A n)) :=
  inertiaToPGL_apply_of_intertwines A hScalar b _ _ fun m x ↦ by
    simpa using Representation.apply_conjNormal_coe A.ρ n m x

/-- The canonical projective extension implements the conjugation action of the inertia group
on the classes of the operators of `N`. -/
theorem inertiaToPGL_mul_mul_inv (g : inertia A) (n : N) :
    inertiaToPGL A hScalar b g * Matrix.ProjGenLinGroup.mk (b.toGL (fdRepAut A n)) *
        (inertiaToPGL A hScalar b g)⁻¹ =
      Matrix.ProjGenLinGroup.mk (b.toGL (fdRepAut A (MulAut.conjNormal (g : G) n))) := by
  obtain ⟨T, hT⟩ := mem_inertia_iff_exists_linearEquiv.mp g.property
  rw [inertiaToPGL_apply_of_intertwines A hScalar b g T hT, ← map_inv, ← map_mul, ← map_mul,
    ← map_inv, ← map_mul, ← map_mul]
  congr 2
  refine LinearEquiv.ext fun x ↦ ?_
  have := hT n (T.symm x)
  simp only [LinearEquiv.apply_symm_apply] at this
  simp [this]

/-- **Uniqueness of the canonical projective extension**: a homomorphism from the inertia group
to `PGL` whose value at each `g` is the class of an operator implementing conjugation by `g` is
the canonical projective extension. -/
theorem eq_inertiaToPGL (f : inertia A →* PGL(ι, k))
    (hf : ∀ g : inertia A, ∃ T : A ≃ₗ[k] A,
      (∀ n x, T (A.ρ n x) = A.ρ (MulAut.conjNormal (g : G) n) (T x)) ∧
        f g = Matrix.ProjGenLinGroup.mk (b.toGL T)) :
    f = inertiaToPGL A hScalar b := by
  ext g
  obtain ⟨T, hT, hfg⟩ := hf g
  rw [hfg, inertiaToPGL_apply_of_intertwines A hScalar b g T hT]

end TauCeti
