/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.GaloisLattice.SeparableActionField
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Galois invariants of integral Galois lattices

The absolute Galois action on `M : GaloisLatticeCat k` factors surjectively through
`actionQuotient M`, `Gal(actionField M / k)`, and `Gal(separableActionField M / k)`. Hence
`M.obj.ρ.invariants` agrees with the invariants of each finite-group representation, over `ℤ` and
after any commutative scalar extension `A`. Because `actionQuotient M` is finite (hence
`Monoid.FG`), flat scalar extension commutes with taking invariants of `M` even though
`Field.absoluteGaloisGroup k` is profinite. Moreover, `M.obj.ρ.invariants` is finite free over `ℤ`,
saturated in `M.obj`, and a Galois lattice under the trivial action.

## Main declarations

* `invariants_eq_actionQuotient`, `invariants_eq_actionField`, `invariants_eq_separableActionField`
* `baseChange_invariants_eq_actionQuotient`, `invariantsBaseChangeMap_bijective`
* `instModuleFree_invariants`, `instModuleFinite_invariants`, `mem_invariants_of_smul_mem`,
  `galoisLatticeProperty_invariants`

## Provenance

Motivated by Galois-invariant integral submodules and flat base change of Galois invariants in
`src/Lib/GaloisRep/` of `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC). References: J. S. Milne, *Algebraic Groups* (2017), Ch. 12.
-/

public section

open scoped TensorProduct

namespace TauCeti.GaloisLatticeCat

universe u v

variable {k : Type u} [Field k]

attribute [local instance] TauCeti.GaloisLatticeCat.storedModule

/-- The Galois invariants of `M` coincide with those of `actionQuotientRepresentation M`. -/
theorem invariants_eq_actionQuotient (M : GaloisLatticeCat k) :
    M.obj.ρ.invariants = (actionQuotientRepresentation M).invariants := by
  ext x; simp only [Representation.mem_invariants]
  exact ⟨fun h q ↦ QuotientGroup.induction_on q fun σ ↦ by
      rw [actionQuotientRepresentation_mk_apply]; exact h σ,
    fun h σ ↦ by rw [← actionQuotientRepresentation_mk_apply M σ x]; exact h _⟩

/-- The Galois invariants of `M` coincide with those of `actionFieldRepresentation M`. -/
theorem invariants_eq_actionField (M : GaloisLatticeCat k) :
    M.obj.ρ.invariants = (actionFieldRepresentation M).invariants := by
  ext x; simp only [Representation.mem_invariants]
  refine ⟨fun h g ↦ ?_, fun h σ ↦ ?_⟩
  · obtain ⟨σ, rfl⟩ := actionFieldRestriction_surjective M g
    rw [actionFieldRepresentation_restrict_apply]; exact h σ
  · rw [← actionFieldRepresentation_restrict_apply M σ x]; exact h _

/-- The Galois invariants of `M` coincide with those of `separableActionFieldRepresentation M`. -/
theorem invariants_eq_separableActionField (M : GaloisLatticeCat k) :
    M.obj.ρ.invariants = (separableActionFieldRepresentation M).invariants := by
  ext x; simp only [Representation.mem_invariants]
  refine ⟨fun h g ↦ ?_, fun h σ ↦ ?_⟩
  · obtain ⟨σ, rfl⟩ := separableActionFieldRestriction_surjective M g
    rw [separableActionFieldRepresentation_restrict_apply]; exact h σ
  · rw [← separableActionFieldRepresentation_restrict_apply M σ x]; exact h _

/-- After any commutative scalar extension `A`, the Galois invariants of `M` coincide with the
invariants of the scalar-extended finite-quotient representation. -/
theorem baseChange_invariants_eq_actionQuotient (A : Type v) [CommRing A]
    (M : GaloisLatticeCat k) :
    (M.obj.ρ.baseChange A).invariants =
      ((actionQuotientRepresentation M).baseChange A).invariants := by
  have hcomp : ((actionQuotientRepresentation M).baseChange A).comp
      (QuotientGroup.mk' M.obj.ρ.ker) = M.obj.ρ.baseChange A := by
    rw [← Representation.baseChange_comp, actionQuotientRepresentation_comp_mk]
  ext x; simp only [Representation.mem_invariants]
  refine ⟨fun h q ↦ ?_, fun h σ ↦ by rw [← hcomp]; exact h (QuotientGroup.mk' M.obj.ρ.ker σ)⟩
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective M.obj.ρ.ker q
  have hσ := h σ; rw [← hcomp] at hσ; exact hσ

/-- Flat scalar extension commutes with taking Galois invariants of a Galois lattice. -/
theorem invariantsBaseChangeMap_bijective (A : Type v) [CommRing A] [Module.Flat ℤ A]
    (M : GaloisLatticeCat k) :
    Function.Bijective (M.obj.ρ.invariantsBaseChangeMap (A := A)) := by
  refine ⟨M.obj.ρ.invariantsBaseChangeMap_injective, fun y ↦ ?_⟩
  let _ : Fintype (actionQuotient M) := Fintype.ofFinite _
  have _ : Monoid.FG (actionQuotient M) := ⟨⟨Finset.univ, by simp⟩⟩
  have hy' : (y : A ⊗[ℤ] M.obj) ∈ ((actionQuotientRepresentation M).baseChange A).invariants := by
    rw [← baseChange_invariants_eq_actionQuotient A M]; exact y.property
  have hmem : ∀ v, v ∈ M.obj.ρ.invariants ↔ ∀ g, actionQuotientRepresentation M g v = v := by
    rw [invariants_eq_actionQuotient M]
    exact Representation.mem_invariants (actionQuotientRepresentation M)
  obtain ⟨x, hx⟩ :=
    ((actionQuotientRepresentation M).mem_range_lTensor_subtype_iff_fixed_baseChange_of_fg
      M.obj.ρ.invariants hmem).mpr ((Representation.mem_invariants _ _).mp hy')
  exact ⟨x, Subtype.ext ((M.obj.ρ.coe_invariantsBaseChangeMap x).trans hx)⟩

/-- The Galois-invariant submodule of a Galois lattice is finitely generated over `ℤ`. -/
instance instModuleFinite_invariants (M : GaloisLatticeCat k) :
    Module.Finite ℤ M.obj.ρ.invariants := by
  rcases M with ⟨@⟨V, hV, hmod, ρ⟩, hM⟩
  obtain rfl : hmod = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  rw [galoisLatticeProperty_iff] at hM; have _ : Module.Finite ℤ V := hM.left.right
  convert Module.Finite.iff_fg.mpr (IsNoetherian.noetherian ρ.invariants)

/-- The Galois-invariant submodule of a Galois lattice is free over `ℤ`. -/
noncomputable instance instModuleFree_invariants (M : GaloisLatticeCat k) :
    Module.Free ℤ M.obj.ρ.invariants := by
  rcases M with ⟨@⟨V, hV, hmod, ρ⟩, hM⟩
  obtain rfl : hmod = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  rw [galoisLatticeProperty_iff] at hM
  have _ : Module.Free ℤ V := hM.left.left; have _ : Module.Finite ℤ V := hM.left.right
  have _ : Module.Finite ℤ ρ.invariants := by
    convert Module.Finite.iff_fg.mpr (IsNoetherian.noetherian ρ.invariants)
  have _ : Module.IsTorsionFree ℤ ρ.invariants := by
    convert (inferInstance : Module.IsTorsionFree ℤ ρ.invariants)
  exact Module.free_of_finite_type_torsion_free'

/-- The Galois-invariant submodule of a Galois lattice is saturated in `M.obj`. -/
theorem mem_invariants_of_smul_mem (M : GaloisLatticeCat k) {n : ℤ} (hn : n ≠ 0)
    {x : M.obj} (hx : n • x ∈ M.obj.ρ.invariants) : x ∈ M.obj.ρ.invariants := by
  rcases M with ⟨@⟨V, hV, hmod, ρ⟩, hM⟩
  obtain rfl : hmod = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  rw [galoisLatticeProperty_iff] at hM; have _ : Module.Free ℤ V := hM.left.left
  rw [Representation.mem_invariants] at hx ⊢
  exact fun σ ↦ smul_right_injective V hn ((map_zsmul (ρ σ) n x).symm.trans (hx σ))

/-- The Galois-invariant submodule of `M`, with the trivial Galois action, is a Galois lattice. -/
theorem galoisLatticeProperty_invariants (M : GaloisLatticeCat k) :
    galoisLatticeProperty k (Rep.of
      (Representation.trivial ℤ (Field.absoluteGaloisGroup k) M.obj.ρ.invariants)) := by
  rw [galoisLatticeProperty_iff]
  refine ⟨⟨inferInstance, inferInstance⟩, fun x ↦ ?_⟩
  have hset : {σ : Field.absoluteGaloisGroup k | (Rep.of
      (Representation.trivial ℤ (Field.absoluteGaloisGroup k) M.obj.ρ.invariants)).ρ σ x = x} =
      Set.univ := by ext σ; simp
  rw [hset]; exact isOpen_univ

end TauCeti.GaloisLatticeCat
