/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Basic

/-!
# Morphisms of gerb representations

Morphisms preserve the weights in addition to commuting with the action.
This condition is explicit because band points need not separate weights.
-/

public section

open CategoryTheory TauCeti

namespace GroupExtension.GerbRep

universe f k x e v

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {rho : Representation ℤ (K ≃ₐ[F] K) X}

/-- A morphism of gerb representations is a weight-preserving equivariant map. -/
structure Hom (V W : GerbRep.{f, k, x, e, v} S rho) where
  /-- The underlying morphism of equivariant modules. -/
  hom : V.toEquivariant ⟶ W.toEquivariant
  /-- The morphism preserves each weight space. -/
  mapsTo (i : X) :
    letI := MulSemiringAction.compHom K S.rightHom
    Set.MapsTo hom.hom (V.grading.piece i) (W.grading.piece i)

instance : Category (GerbRep.{f, k, x, e, v} S rho) where
  Hom := Hom
  id V := ⟨𝟙 V.toEquivariant, fun _ ↦ Set.mapsTo_id _⟩
  comp f g := ⟨f.hom ≫ g.hom, fun i ↦ (g.mapsTo i).comp (f.mapsTo i)⟩

variable {V W U : GerbRep.{f, k, x, e, v} S rho}

/-- A morphism preserves weights, so its underlying linear map has degree zero. -/
theorem Hom.isHomogeneous (f : V ⟶ W) :
    letI := MulSemiringAction.compHom K S.rightHom
    LinearMap.IsHomogeneous f.hom.hom V.grading.piece W.grading.piece 0 := by
  let := MulSemiringAction.compHom K S.rightHom
  apply LinearMap.isHomogeneous_def.2
  intro i v hv
  simp only [add_zero]
  exact f.mapsTo i hv

/-- The equivariant map determines the morphism. -/
@[ext]
theorem hom_ext {f g : V ⟶ W} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  dsimp only at h
  obtain rfl := h
  rfl

@[simp]
theorem id_hom (V : GerbRep.{f, k, x, e, v} S rho) :
    (𝟙 V : V ⟶ V).hom = 𝟙 V.toEquivariant := (rfl)

@[simp]
theorem comp_hom (f : V ⟶ W) (g : W ⟶ U) : (f ≫ g).hom = f.hom ≫ g.hom := (rfl)

variable (S rho)

/-- Forget the grading and retain the semilinear action. -/
@[expose] def forgetToEquivariant : GerbRep.{f, k, x, e, v} S rho ⥤ GerbModule S where
  obj V := V.toEquivariant
  map f := f.hom

@[simp]
theorem forgetToEquivariant_obj (V : GerbRep.{f, k, x, e, v} S rho) :
    (forgetToEquivariant S rho).obj V = V.toEquivariant := (rfl)

@[simp]
theorem forgetToEquivariant_map (f : V ⟶ W) :
    (forgetToEquivariant S rho).map f = f.hom := (rfl)

instance : (forgetToEquivariant.{f, k, x, e, v} S rho).Faithful where
  map_injective h := hom_ext h

end GroupExtension.GerbRep
