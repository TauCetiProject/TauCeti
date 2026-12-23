/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Retract
public import Mathlib.RepresentationTheory.Rep.Iso

/-!
# Free representations: retracts and group-algebra bases

The canonical morphism `Rep.freeLift id : free k G A ⟶ A`, sending the generator at `a : A` to
`a`, is an epimorphism (`Rep.epi_freeLift_id`). Splitting it gives, for a projective
representation `A`, a retraction of the free representation on the underlying type of `A` onto `A`
(`Rep.retractFree`), whose retraction is `freeLift id` (`Rep.retractFree_r`).

An isomorphism `e : V ≅ free k G α` makes the `k[G]`-module of `V`, its image under
`Rep.toModuleMonoidAlgebra`, free, with basis `Rep.asModuleBasisOfIsoFree e` indexed by `α`: the
basis vector at `a` corresponds to the generator `single a (single 1 1)`, and the coordinates of a
vector are its image under `e` in `α →₀ k[G]`. The `k[G]`-linear map attached to a morphism of
representations then sends a basis vector to the vector whose coordinates are read off in the free
representations (`Rep.asModuleBasisOfIsoFree_repr_toModuleMonoidAlgebra_map`). This is how a complex
of free representations, such as the cellular chains of a regular cover, becomes a based complex
over the group algebra.

The free representation on every type is projective (`Rep.projective_free`). A morphism out of the
left regular representation is determined by the image of `1`
(`Rep.leftRegularHom_hom_single_one`, `Rep.leftRegularHomEquiv_leftRegularHom`), and
`Rep.leftRegularHom_comp` computes a composite with it.
-/

public section

universe u v w

namespace Rep

open CategoryTheory

variable {k : Type u} {G : Type v} [CommRing k] [Monoid G]

/-- The canonical morphism from the free representation on the underlying type of `A` to `A`,
sending the generator at `a` to `a`, is an epimorphism. -/
instance epi_freeLift_id (A : Rep.{max u v} k G) : Epi (freeLift k G A id) :=
  (epi_iff_surjective _).2 fun x ↦ ⟨Finsupp.single x (MonoidAlgebra.single 1 1), by simp⟩

/-- A projective representation is a retract of the free representation on its underlying type,
by splitting the canonical epimorphism `freeLift id`. -/
noncomputable def retractFree (A : Rep.{max u v} k G) [Projective A] :
    Retract A (free k G A) where
  i := Projective.factorThru (𝟙 A) (freeLift k G A id)
  r := freeLift k G A id
  retract := Projective.factorThru_comp _ _

/-- The retraction of `retractFree A` is the canonical morphism `freeLift id`. -/
@[simp]
theorem retractFree_r (A : Rep.{max u v} k G) [Projective A] :
    (retractFree A).r = freeLift k G A id := by
  rw [retractFree]

/-- The free representation on `α` is projective. Mathlib's `Rep.free_projective` has `α` in a
universe that contains the universes of `k` and `G`. -/
instance projective_free (α : Type w) : Projective (free k G α) where
  factors {E X} f p _ := by
    choose s hs using (epi_iff_surjective p).1 inferInstance
    exact ⟨freeLift k G _ fun i ↦ s (f.hom (.single i (.single 1 1))),
      free_ext k G _ _ _ fun i ↦ by simp [hs]⟩

/-- The morphism `k[G] ⟶ A` with `1 ↦ x` sends the basis vector at `1` to `x`. -/
theorem leftRegularHom_hom_single_one {A : Rep.{max u v} k G} (x : A) :
    (leftRegularHom A x).hom (.single 1 1) = x := by
  rw [leftRegularHom_hom_single, one_smul, map_one, one_apply_eq_self]

/-- `Rep.leftRegularHomEquiv` sends the morphism with `1 ↦ x` to `x`. -/
theorem leftRegularHomEquiv_leftRegularHom {A : Rep.{max u v} k G} (x : A) :
    leftRegularHomEquiv A (leftRegularHom A x) = x := by
  have h : leftRegularHomEquiv A (leftRegularHom A x) = (leftRegularHom A x).hom (.single 1 1) := by
    simp [homEquiv]
  rw [h, leftRegularHom_hom_single_one]

/-- The composite of the morphism `k[G] ⟶ A` with `1 ↦ x` and a morphism `f : A ⟶ B` is the morphism
with `1 ↦ f x`. -/
@[simp, reassoc]
theorem leftRegularHom_comp {A B : Rep.{max u v} k G} (x : A) (f : A ⟶ B) :
    leftRegularHom A x ≫ f = leftRegularHom B (f.hom x) := by
  ext g
  simp [hom_comm_apply]

section Basis

open Finsupp

variable {k G : Type u} [CommRing k] [Monoid G] {α β : Type (max v u)}
  {V W : Rep.{max v u} k G}

/-- An isomorphism of a representation `V` with the free representation on `α` gives a basis
indexed by `α` of the `k[G]`-module of `V` (whose underlying module is `V.ρ.asModule`): the basis
vector at `a` corresponds under `e` to the generator `single a (single 1 1)`. -/
noncomputable def asModuleBasisOfIsoFree (e : V ≅ free k G α) :
    Module.Basis α (MonoidAlgebra k G) (toModuleMonoidAlgebra.obj V) :=
  (Representation.freeAsModuleBasis k G α).map
    (toModuleMonoidAlgebra.mapIso e).toLinearEquiv.symm

/-- The basis vector of `Rep.asModuleBasisOfIsoFree e` at `a` is the vector of `V` that `e` sends
to the generator `single a (single 1 1)`. -/
@[simp]
theorem asModuleEquiv_asModuleBasisOfIsoFree (e : V ≅ free k G α) (a : α) :
    V.ρ.asModuleEquiv (asModuleBasisOfIsoFree e a) = e.inv.hom (single a (.single 1 1)) :=
  (rfl)

/-- The coordinates of a vector in the basis `Rep.asModuleBasisOfIsoFree e` are its image under `e`
in `α →₀ k[G]`. -/
@[simp]
theorem asModuleBasisOfIsoFree_repr (e : V ≅ free k G α) (x : toModuleMonoidAlgebra.obj V) :
    (asModuleBasisOfIsoFree e).repr x = e.hom.hom (V.ρ.asModuleEquiv x) :=
  (rfl)

/-- **The coordinates of the image of a basis vector.** For isomorphisms of `V` and `W` with free
representations, the `k[G]`-linear map attached to a morphism `f : V ⟶ W` sends the basis vector
of `Rep.asModuleBasisOfIsoFree eV` at `a` to the vector whose coordinates in
`Rep.asModuleBasisOfIsoFree eW` are the image under `eW` of the image under `f` of the vector
corresponding to the generator at `a`. For a commutative monoid `G`, these are the columns of the
matrix of that map (`LinearMap.toMatrix_apply`). -/
theorem asModuleBasisOfIsoFree_repr_toModuleMonoidAlgebra_map (eV : V ≅ free k G α)
    (eW : W ≅ free k G β) (f : V ⟶ W) (a : α) :
    (asModuleBasisOfIsoFree eW).repr
        ((toModuleMonoidAlgebra.map f).hom (asModuleBasisOfIsoFree eV a)) =
      eW.hom.hom (f.hom (eV.inv.hom (single a (.single 1 1)))) :=
  (rfl)

end Basis

end Rep
