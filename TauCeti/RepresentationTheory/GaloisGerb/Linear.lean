/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import TauCeti.Algebra.Category.EquivariantModuleCat.Abelian
public import TauCeti.RepresentationTheory.GaloisGerb.Category

/-!
# Linear structure on representations of a Galois gerb

The weight-preserving maps form a subspace of the equivariant maps over the base field.
Composition and the forgetful functor respect these operations. For a finite extension,
the underlying linear maps form a finite-dimensional ambient space over the base field.
-/

public section

open CategoryTheory TauCeti

namespace GroupExtension.GerbRep

universe f k x e v

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {rho : Representation ℤ (K ≃ₐ[F] K) X}

omit [DecidableEq X] in
/-- The quotient acts by algebra automorphisms, so its pullback commutes with base scalars. -/
theorem smulCommClass (S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)) :
    letI := MulSemiringAction.compHom K S.rightHom
    SMulCommClass E F K := by
  let := MulSemiringAction.compHom K S.rightHom
  constructor
  intro a c t
  rw [MulAction.compHom_smul_def S.rightHom, MulAction.compHom_smul_def S.rightHom]
  exact smul_comm (S.rightHom a) c t

variable (V W : GerbRep.{f, k, x, e, v} S rho)

/-- The subspace of equivariant maps preserving each weight. -/
@[expose] def homSubmodule :
    letI := MulSemiringAction.compHom K S.rightHom
    letI := smulCommClass S
    Submodule F (V.toEquivariant ⟶ W.toEquivariant) := by
  letI := MulSemiringAction.compHom K S.rightHom
  letI := smulCommClass S
  exact
    { carrier := {g | ∀ i, Set.MapsTo g.hom (V.grading.piece i) (W.grading.piece i)}
      zero_mem' := fun i _ _ ↦ by simp
      add_mem' := fun hg hh i _ hv ↦ by
        rw [EquivariantModuleCat.add_hom, LinearMap.add_apply]
        exact (W.grading.piece i).add_mem (hg i hv) (hh i hv)
      smul_mem' := fun c _ hg i _ hv ↦ by
        rw [EquivariantModuleCat.smul_hom_apply]
        exact (W.grading.piece i).smul_mem _ (hg i hv) }

/-- Membership means that the underlying linear map preserves every weight space. -/
@[simp] theorem mem_homSubmodule (g : V.toEquivariant ⟶ W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    g ∈ homSubmodule V W ↔ ∀ i, Set.MapsTo g.hom (V.grading.piece i) (W.grading.piece i) :=
  Iff.rfl

/-- Identify a bundled morphism with its weight-preserving equivariant map. -/
@[expose] def homEquiv : (V ⟶ W) ≃ homSubmodule V W where
  toFun g := ⟨g.hom, g.mapsTo⟩
  invFun g := ⟨g.val, g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The equivalence retains the underlying equivariant map. -/
@[simp] theorem homEquiv_apply (g : V ⟶ W) : (homEquiv V W g).val = g.hom := (rfl)

/-- Addition of weight-preserving morphisms is inherited from equivariant maps. -/
instance : Preadditive (GerbRep.{f, k, x, e, v} S rho) where
  homGroup V W := (homEquiv V W).addCommGroup
  add_comp _ _ _ g h j := hom_ext (Preadditive.add_comp _ _ _ g.hom h.hom j.hom)
  comp_add _ _ _ g h j := hom_ext (Preadditive.comp_add _ _ _ g.hom h.hom j.hom)

/-- Scalar multiplication on gerb morphisms is linear in both composition slots. -/
instance : Linear F (GerbRep.{f, k, x, e, v} S rho) where
  homModule V W := (homEquiv V W).addEquiv.module F
  smul_comp _ _ _ c g h := by
    let := MulSemiringAction.compHom K S.rightHom
    let := smulCommClass S
    exact hom_ext (Linear.smul_comp _ _ _ c g.hom h.hom)
  comp_smul _ _ _ g c h := by
    let := MulSemiringAction.compHom K S.rightHom
    let := smulCommClass S
    exact hom_ext (Linear.comp_smul _ _ _ g.hom c h.hom)

variable {V W}

/-- Forgetting weights preserves the zero morphism. -/
@[simp] theorem zero_hom : (0 : V ⟶ W).hom = 0 := (rfl)

/-- Forgetting weights preserves addition. -/
@[simp] theorem add_hom (g g' : V ⟶ W) :
    (g + g').hom = g.hom + g'.hom := (rfl)

/-- Forgetting weights preserves multiplication by a base scalar. -/
@[simp] theorem smul_hom (c : F) (g : V ⟶ W) :
    letI := MulSemiringAction.compHom K S.rightHom
    letI := smulCommClass S
    (c • g).hom = c • g.hom := (rfl)

/-- The forgetful functor is additive. -/
instance : (forgetToEquivariant.{f, k, x, e, v} S rho).Additive where
  map_add := add_hom _ _

/-- The forgetful functor is linear over the base field. -/
instance :
    letI := MulSemiringAction.compHom K S.rightHom
    letI := smulCommClass S
    (forgetToEquivariant.{f, k, x, e, v} S rho).Linear F := by
  let := MulSemiringAction.compHom K S.rightHom
  let := smulCommClass S
  exact ⟨fun g c ↦ smul_hom c g⟩

/-- Over a finite extension the morphism spaces are finite-dimensional over the base. -/
instance finite_hom [Module.Finite F K] (V W : GerbRep.{f, k, x, e, v} S rho) :
    Module.Finite F (V ⟶ W) := by
  let := MulSemiringAction.compHom K S.rightHom
  let := smulCommClass S
  let H := V.toEquivariant →ₗ[K] W.toEquivariant
  let := Module.compHom H (algebraMap F K)
  let : IsScalarTower F K H := IsScalarTower.of_compHom F K H
  let : Module.Finite F H := Module.Finite.trans K H
  let j : (V ⟶ W) →ₗ[F] H :=
    { toFun := fun g ↦ g.hom.hom
      map_add' := fun g h ↦ by rw [add_hom, EquivariantModuleCat.add_hom]
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul K c (g.hom.hom : H)]
        apply LinearMap.ext
        intro t
        rw [smul_hom, EquivariantModuleCat.smul_hom_apply, LinearMap.smul_apply] }
  exact Module.Finite.of_injective j fun _ _ h ↦ hom_ext (EquivariantModuleCat.hom_ext h)

end GroupExtension.GerbRep
