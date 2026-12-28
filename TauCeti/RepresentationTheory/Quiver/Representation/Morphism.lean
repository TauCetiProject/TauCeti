/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Representation.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Vertex components of morphisms of quiver representations

The vertex maps of a morphism commute with the arrow maps. Taking components
preserves identities, composition, zero and addition over any ring. Over a
commutative ring it also preserves scalar multiplication.
-/

public section

namespace TauCeti.QuiverRep

open CategoryTheory

universe u v w t

variable {k : Type u} {Q : Type v}

section Ring

variable [Ring k] [Quiver.{w} Q] (M N : QuiverRep.{u, v, w, t} k Q)

/-- Families of linear maps between corresponding vertex spaces. -/
abbrev HomVertex := ∀ i : Q, vertexSpace k Q M i →ₗ[k] vertexSpace k Q N i

/-- The vertex components of a morphism of representations, retyped between vertex spaces. -/
noncomputable def homVertex (f : M ⟶ N) : HomVertex M N :=
  fun i ↦ (f.app ((Paths.of Q).obj i)).hom

/-- At each vertex the component is the linear map of the natural transformation. -/
theorem homVertex_def (f : M ⟶ N) (i : Q) :
    homVertex M N f i = (f.app i).hom := (rfl)

-- Keep the typed vertex family in normal form rather than reverting to path objects.
/-- The vertex family of a morphism evaluates to its components. -/
theorem homVertex_apply (f : M ⟶ N) (i : Q) (x : vertexSpace k Q M i) :
    homVertex M N f i x = (f.app ((Paths.of Q).obj i)).hom x := (rfl)

variable {M N} in
/-- Vertex components of a composite are the composites at each vertex. -/
@[simp]
theorem homVertex_comp {P : QuiverRep.{u, v, w, t} k Q} (f : M ⟶ N) (g : N ⟶ P) (i : Q) :
    homVertex M P (f ≫ g) i = (homVertex N P g i).comp (homVertex M N f i) := (rfl)

/-- The identity morphism has the identity linear map at each vertex. -/
@[simp]
theorem homVertex_id (i : Q) : homVertex M M (𝟙 M) i = LinearMap.id := (rfl)

/-- The zero morphism has the zero linear map at each vertex. -/
@[simp]
theorem homVertex_zero (i : Q) : homVertex M N 0 i = 0 := (rfl)

variable {M N} in
/-- Taking vertex components commutes with addition. -/
@[simp]
theorem homVertex_add (f g : M ⟶ N) (i : Q) :
    homVertex M N (f + g) i = homVertex M N f i + homVertex M N g i := (rfl)

/-- The vertex components of a morphism commute with each arrow action. -/
theorem homVertex_naturality (f : M ⟶ N) (i j : Q) (a : i ⟶ j)
    (x : vertexSpace k Q M i) :
    homVertex M N f j (mapₗ k Q M a.toPath x) =
      mapₗ k Q N a.toPath (homVertex M N f i x) :=
  congrArg (fun p ↦ p x) (f.naturality ((Paths.of Q).map a))

end Ring

variable [CommRing k] [Quiver.{w} Q] {M N : QuiverRep.{u, v, w, t} k Q}

/-- Taking vertex components commutes with scalar multiplication. -/
@[simp]
theorem homVertex_smul (r : k) (f : M ⟶ N) (i : Q) :
    homVertex M N (r • f) i = r • homVertex M N f i := (rfl)

end TauCeti.QuiverRep
