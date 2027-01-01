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

`gradedIsoOfSymm` lifts an equivariant linear equivalence whose inverse preserves weights.
The two projection lemmas identify its underlying linear maps.
`isIso_of_bijective` shows that a morphism with bijective underlying linear map is an isomorphism.

## References

* `EquivariantModuleCat.isoMk` and `LinearMap.IsHomogeneous.linearEquiv_symm`.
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

/-- Lift an equivariant equivalence whose inverse preserves weights. -/
noncomputable def gradedIsoOfSymm {A B : GerbRep.{f, k, x, e, v} S rho} :
    letI := MulSemiringAction.compHom K S.rightHom
    ∀ u : A.toEquivariant ≃ₗ[K] B.toEquivariant,
      (∀ (g : E) (x : A.toEquivariant), u (g • x) = g • u x) →
      LinearMap.IsHomogeneous u.symm.toLinearMap B.grading.piece A.grading.piece 0 → (A ≅ B) := by
  letI := MulSemiringAction.compHom K S.rightHom
  intro u hu h
  let i := EquivariantModuleCat.isoMk (X := A.toEquivariant) (Y := B.toEquivariant) u hu
  refine ⟨⟨i.hom, ?_⟩, ⟨i.inv, ?_⟩, hom_ext i.hom_inv_id, hom_ext i.inv_hom_id⟩
  · intro n z hz
    dsimp only [i]
    rw [EquivariantModuleCat.isoMk_hom_hom]
    have hm := h.linearEquiv_symm.map_mem hz
    rw [add_zero] at hm
    exact hm
  · intro n z hz
    dsimp only [i]
    rw [EquivariantModuleCat.isoMk_inv_hom]
    have hm := h.map_mem hz
    rw [add_zero] at hm
    exact hm

/-- The forward linear map of the lift of an equivariant linear equivalence
whose inverse preserves weights. -/
@[simp]
theorem gradedIsoOfSymm_hom_hom_hom {A B : GerbRep.{f, k, x, e, v} S rho} :
    letI := MulSemiringAction.compHom K S.rightHom
    ∀ (u : A.toEquivariant ≃ₗ[K] B.toEquivariant)
      (hu : ∀ (g : E) (x : A.toEquivariant), u (g • x) = g • u x)
      (h : LinearMap.IsHomogeneous u.symm.toLinearMap B.grading.piece A.grading.piece 0),
      (gradedIsoOfSymm (A := A) (B := B) u hu h).hom.hom.hom = u.toLinearMap := by
  let := MulSemiringAction.compHom K S.rightHom
  intro u hu h
  dsimp only [gradedIsoOfSymm]
  exact EquivariantModuleCat.isoMk_hom_hom (X := A.toEquivariant) (Y := B.toEquivariant) u hu

/-- The inverse linear map of the lift of an equivariant linear equivalence
whose inverse preserves weights. -/
@[simp]
theorem gradedIsoOfSymm_inv_hom_hom {A B : GerbRep.{f, k, x, e, v} S rho} :
    letI := MulSemiringAction.compHom K S.rightHom
    ∀ (u : A.toEquivariant ≃ₗ[K] B.toEquivariant)
      (hu : ∀ (g : E) (x : A.toEquivariant), u (g • x) = g • u x)
      (h : LinearMap.IsHomogeneous u.symm.toLinearMap B.grading.piece A.grading.piece 0),
      (gradedIsoOfSymm (A := A) (B := B) u hu h).inv.hom.hom = u.symm.toLinearMap := by
  let := MulSemiringAction.compHom K S.rightHom
  intro u hu h
  dsimp only [gradedIsoOfSymm]
  exact EquivariantModuleCat.isoMk_inv_hom (X := A.toEquivariant) (Y := B.toEquivariant) u hu

/-- A bijective morphism of gerb representations is an isomorphism. -/
theorem isIso_of_bijective (c : V ⟶ W) :
    letI := MulSemiringAction.compHom K S.rightHom
    Function.Bijective c.hom.hom → IsIso c := by
  let := MulSemiringAction.compHom K S.rightHom
  intro hc
  let u := LinearEquiv.ofBijective c.hom.hom hc
  let j := gradedIsoOfSymm (A := V) (B := W) u c.hom.comm
    (LinearMap.IsHomogeneous.linearEquiv_symm (e := u) c.isHomogeneous)
  have hj : j.hom = c := by
    apply hom_ext
    apply EquivariantModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    dsimp only [j]
    rw [gradedIsoOfSymm_hom_hom_hom (A := V) (B := W) u c.hom.comm
      (LinearMap.IsHomogeneous.linearEquiv_symm (e := u) c.isHomogeneous)]
    exact LinearEquiv.ofBijective_apply c.hom.hom (hf := hc) x
  rw [← hj]
  infer_instance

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
