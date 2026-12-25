/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Retract
public import Mathlib.RepresentationTheory.Rep.Iso
public import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.OfMulAction

/-!
# Free representations: retracts and group-algebra bases

The canonical morphism `Rep.freeLift id : free k G A ⟶ A`, sending the generator at `a : A` to
`a`, is an epimorphism (`Rep.epi_freeLift_id`). Splitting it gives, for a projective
representation `A`, a retraction of the free representation on the underlying type of `A` onto `A`
(`Rep.retractFree`), whose retraction is `freeLift id` (`Rep.retractFree_r`).

An equivalence `e` of the free representation on `ι` with a representation `ρ` gives a `k[G]`-basis
`Representation.Equiv.asModuleBasis e` of the module of `ρ`, indexed by `ι`.

In the category `Rep k G`, an isomorphism `e : V ≅ free k G α` makes the `k[G]`-module of `V`, its
image under `Rep.toModuleMonoidAlgebra`, free, with basis `Rep.asModuleBasisOfIsoFree e` indexed by
`α`: the basis vector at `a` corresponds to the generator `single a (single 1 1)`, and the
coordinates of a vector are its image under `e` in `α →₀ k[G]`. The `k[G]`-linear map attached to a
morphism of representations then sends a basis vector to the vector whose coordinates are read off
in the free representations (`Rep.asModuleBasisOfIsoFree_repr_toModuleMonoidAlgebra_map`). This is
how a complex of free representations, such as the cellular chains of a regular cover, becomes a
based complex over the group algebra.

The free representation on every type is projective (`Rep.projective_free`). The coordinates of a
morphism from the left regular representation to a free representation are right multiplications
(`Rep.leftRegularHom_free_hom_apply`).
-/

public section

universe u v w

namespace Representation

variable {k G V ι : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  {ρ : Representation k G V}

/-- The vector of `Representation.freeAsModuleBasis` at `i` is the generator
`single i (single 1 1)` of the free representation. -/
theorem asModuleEquiv_freeAsModuleBasis (i : ι) :
    (free k G ι).asModuleEquiv (freeAsModuleBasis k G ι i) =
      Finsupp.single i (MonoidAlgebra.single 1 1) :=
  -- `freeAsModuleBasis` is the standard basis of `ι →₀ k[G]`, read through `asModuleEquiv`, which
  -- is the identity on the vectors; the unit of `k[G]` is `single 1 1` by definition.
  (rfl)

/-- The coordinates of a vector in `Representation.freeAsModuleBasis` are its components in
`ι →₀ k[G]`. -/
@[simp]
theorem freeAsModuleBasis_repr_apply (x : (free k G ι).asModule) :
    (freeAsModuleBasis k G ι).repr x = (free k G ι).asModuleEquiv x :=
  -- The coordinate map is the inverse of `finsuppLEquivFreeAsModule`, which is defined as the
  -- inverse of `asModuleEquiv`.
  (rfl)

/-- **The module of a representation equivalent to a free one is free.** An equivalence `e` of the
free representation on `ι` with `ρ` gives a `k[G]`-basis of `ρ.asModule` indexed by `ι`, whose
vector at `i` is the image under `e` of the generator `single i (single 1 1)`. -/
noncomputable def Equiv.asModuleBasis (e : (free k G ι).Equiv ρ) :
    Module.Basis ι (MonoidAlgebra k G) ρ.asModule :=
  (freeAsModuleBasis k G ι).map (TauCeti.Representation.asModuleLinearEquivOfEquiv e)

/-- The vector of `Representation.Equiv.asModuleBasis e` at `i` is the image under `e` of the
generator `single i (single 1 1)`. -/
theorem Equiv.asModuleEquiv_asModuleBasis (e : (free k G ι).Equiv ρ) (i : ι) :
    ρ.asModuleEquiv (e.asModuleBasis i) = e (Finsupp.single i (MonoidAlgebra.single 1 1)) := by
  rw [asModuleBasis, Module.Basis.map_apply,
    TauCeti.Representation.asModuleLinearEquivOfEquiv_apply, LinearEquiv.apply_symm_apply,
    asModuleEquiv_freeAsModuleBasis]

/-- The coordinates of a vector in `Representation.Equiv.asModuleBasis e` are the components of its
image under `e.symm`. -/
@[simp]
theorem Equiv.asModuleBasis_repr_apply (e : (free k G ι).Equiv ρ) (x : ρ.asModule) :
    e.asModuleBasis.repr x = e.symm (ρ.asModuleEquiv x) := by
  rw [asModuleBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    TauCeti.Representation.asModuleLinearEquivOfEquiv_symm_apply, freeAsModuleBasis_repr_apply,
    LinearEquiv.apply_symm_apply]

end Representation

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
universe that contains the universe of `k`. -/
instance projective_free (α : Type w) : Projective (free k G α) :=
  equivalenceModuleMonoidAlgebra.toAdjunction.projective_of_map_projective _ <|
    @ModuleCat.projective_of_free _ _
      (ModuleCat.of (MonoidAlgebra k G) (Representation.free k G α).asModule)
      _ (Representation.freeAsModuleBasis k G α)

/-- The coordinates of a morphism from the left regular representation to a free representation are
the right multiplications by the coordinates of the image of `1`. The universe of `k` contains that
of the index type, so that both representations have the same universe. -/
theorem leftRegularHom_free_hom_apply {k : Type (max u w)} {G : Type v} [CommRing k] [Monoid G]
    {α : Type w} (y : free k G α) (x : MonoidAlgebra k G) (i : α) :
    ((leftRegularHom (free k G α) y).hom x : α →₀ MonoidAlgebra k G) i =
      x * (y : α →₀ MonoidAlgebra k G) i := by
  have h := congrArg (Representation.free k G α).asModuleEquiv
    ((Representation.finsuppLEquivFreeAsModule k G α).map_smul x y)
  rw [Representation.asModuleEquiv_map_smul] at h
  rw [leftRegularHom_hom_apply]
  -- `finsuppLEquivFreeAsModule` is the identity on the vectors, by definition.
  exact (DFunLike.congr_fun h i).symm

section Basis

open Finsupp

variable {k G : Type u} [CommRing k] [Monoid G] {α β : Type (max v u)}
  {V W : Rep.{max v u} k G}

/-- An isomorphism of a representation `V` with the free representation on `α` gives a basis
indexed by `α` of the `k[G]`-module of `V` (whose underlying module is `V.ρ.asModule`): the basis
vector at `a` corresponds under `e` to the generator `single a (single 1 1)`. -/
noncomputable def asModuleBasisOfIsoFree (e : V ≅ free k G α) :
    Module.Basis α (MonoidAlgebra k G) (toModuleMonoidAlgebra.obj V) :=
  (Representation.equivOfIso e).symm.asModuleBasis

/-- The basis vector of `Rep.asModuleBasisOfIsoFree e` at `a` is the vector of `V` that `e` sends
to the generator `single a (single 1 1)`. -/
@[simp]
theorem asModuleEquiv_asModuleBasisOfIsoFree (e : V ≅ free k G α) (a : α) :
    V.ρ.asModuleEquiv (asModuleBasisOfIsoFree e a) = e.inv.hom (single a (.single 1 1)) :=
  -- `(equivOfIso e).symm` is `e.inv.hom` on vectors, by definition.
  (Representation.equivOfIso e).symm.asModuleEquiv_asModuleBasis a

/-- The coordinates of a vector in the basis `Rep.asModuleBasisOfIsoFree e` are its image under `e`
in `α →₀ k[G]`. -/
@[simp]
theorem asModuleBasisOfIsoFree_repr (e : V ≅ free k G α) (x : toModuleMonoidAlgebra.obj V) :
    (asModuleBasisOfIsoFree e).repr x = e.hom.hom (V.ρ.asModuleEquiv x) :=
  -- `equivOfIso e` is `e.hom.hom` on vectors, by definition.
  (Representation.equivOfIso e).symm.asModuleBasis_repr_apply x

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
      eW.hom.hom (f.hom (eV.inv.hom (single a (.single 1 1)))) := by
  rw [asModuleBasisOfIsoFree_repr, ← asModuleEquiv_asModuleBasisOfIsoFree]
  -- `toModuleMonoidAlgebra.map f` is `f` on vectors, by definition.
  rfl

end Basis

end Rep
