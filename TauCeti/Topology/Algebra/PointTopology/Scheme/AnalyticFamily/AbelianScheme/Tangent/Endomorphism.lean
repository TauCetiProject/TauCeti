/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Endomorphism
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.TangentSpace
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Tangent.Space

/-!
# Ring actions on the tangent space of a complex abelian scheme

Let `A` be an abelian scheme over `Spec ℂ`. Its endomorphism ring acts on the tangent space `T₀A`
at zero by `ℂ`-linear maps, compatibly with the exponential map `exp : T₀A → A(ℂ)`:
`exp (e v) = e (exp v)`. In particular it preserves the period lattice `ker exp`. The action is
faithful. An action `ρ : O →+* End (CommGrp.mk A.toOver)` of a ring on `A` therefore gives an action
of `O` on `T₀A` and on the period lattice.

## Main definitions

The names are in the namespace `TauCeti.AlgebraicGeometry.AbelianScheme`.

* `tangentEnd`: the ring homomorphism `End (CommGrp.mk A.toOver) →+* Module.End ℂ T₀A`.
* `tangentAction ρ`: the action on `T₀A` of a ring that acts on `A`.

## Main results

* `tangentExp_tangentEnd`: the exponential map intertwines the two actions.
* `tangentEnd_mem_tangentPeriodLattice`: the period lattice is stable.
* `tangentEnd_injective`: the action of the endomorphism ring on `T₀A` is faithful.
-/

public section

open CategoryTheory AlgebraicGeometry Module MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

variable (A : AbelianScheme (Spec (.of ℂ))) [IsCommMonObj A.toOver]

/-- **The action of the endomorphism ring of a complex abelian scheme on its tangent space at
zero**: an endomorphism acts through its tangent map. -/
noncomputable def tangentEnd :
    CategoryTheory.End (CommGrp.mk A.toOver) →+* Module.End ℂ A.toAbelianVariety.TangentSpace :=
  (AbelianVariety.End.tangentSpaceRingHom A.toAbelianVariety).comp A.toAbelianVarietyEnd

/-- An endomorphism acts on the tangent space through its tangent map. -/
theorem tangentEnd_apply (e : CategoryTheory.End (CommGrp.mk A.toOver)) :
    A.tangentEnd e =
      AbelianVariety.tangentSpaceMap
        (toAbelianVarietyHom ((homEquivCommGrp A A).symm e.asHom)) := by
  rw [tangentEnd, RingHom.comp_apply, AbelianVariety.End.tangentSpaceRingHom_apply,
    toHom_toAbelianVarietyEnd]

/-- **The exponential map commutes with endomorphisms**: `exp (e v) = e (exp v)`. -/
@[simp]
theorem tangentExp_tangentEnd (e : CategoryTheory.End (CommGrp.mk A.toOver))
    (v : A.toAbelianVariety.TangentSpace) :
    A.tangentExp (A.tangentEnd e v) =
      .ofMul (map e.asHom.hom.hom.hom.left (Over.w e.asHom.hom.hom.hom)
        (A.tangentExp v).toMul) := by
  rw [tangentEnd_apply, tangentExp_tangentSpaceMap]
  -- The two morphisms over `Spec ℂ` are equal by `toOverHom_homEquivCommGrp_symm_apply`;
  -- compare the points they give.
  exact congrArg Additive.ofMul <| Subtype.ext <| (map_val _ _ _).trans <|
    (congrArg (fun g : A.toOver ⟶ A.toOver ↦ (A.tangentExp v).toMul.val ≫ g.left)
      (toOverHom_homEquivCommGrp_symm_apply e.asHom)).trans (map_val _ _ _).symm

/-- The period lattice is stable under endomorphisms. -/
theorem tangentEnd_mem_tangentPeriodLattice (e : CategoryTheory.End (CommGrp.mk A.toOver))
    {v : A.toAbelianVariety.TangentSpace} (hv : v ∈ A.tangentPeriodLattice) :
    A.tangentEnd e v ∈ A.tangentPeriodLattice := by
  rw [tangentEnd_apply]
  exact tangentSpaceMap_mem_tangentPeriodLattice ((homEquivCommGrp A A).symm e.asHom) hv

/-- **An endomorphism of a complex abelian scheme is determined by its action on the tangent
space.** -/
theorem tangentEnd_injective : Function.Injective A.tangentEnd := fun e e' h ↦
  End.ext <| (homEquivCommGrp A A).symm.injective <| hom_ext_tangentSpaceMap <| by
    rwa [tangentEnd_apply, tangentEnd_apply] at h

variable {A} {O : Type*} [NonAssocSemiring O]

/-- The action on the tangent space at zero of a ring that acts on a complex abelian scheme. -/
noncomputable abbrev tangentAction (ρ : O →+* CategoryTheory.End (CommGrp.mk A.toOver)) :
    O →+* Module.End ℂ A.toAbelianVariety.TangentSpace :=
  A.tangentEnd.comp ρ

/-- The exponential map commutes with a ring action. Not a simp lemma: `simp` proves it from
`tangentExp_tangentEnd`. -/
theorem tangentExp_tangentAction (ρ : O →+* CategoryTheory.End (CommGrp.mk A.toOver)) (a : O)
    (v : A.toAbelianVariety.TangentSpace) :
    A.tangentExp (tangentAction ρ a v) =
      .ofMul (map (ρ a).asHom.hom.hom.hom.left (Over.w (ρ a).asHom.hom.hom.hom)
        (A.tangentExp v).toMul) :=
  A.tangentExp_tangentEnd (ρ a) v

/-- The period lattice is stable under a ring action. -/
theorem tangentAction_mem_tangentPeriodLattice
    (ρ : O →+* CategoryTheory.End (CommGrp.mk A.toOver)) (a : O)
    {v : A.toAbelianVariety.TangentSpace} (hv : v ∈ A.tangentPeriodLattice) :
    tangentAction ρ a v ∈ A.tangentPeriodLattice :=
  A.tangentEnd_mem_tangentPeriodLattice (ρ a) hv

end TauCeti.AlgebraicGeometry.AbelianScheme
