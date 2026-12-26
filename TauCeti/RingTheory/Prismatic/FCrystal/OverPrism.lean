/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Range
import TauCeti.LinearAlgebra.Span.Range

/-!
# F-crystals over a prism

Let `(A, I)` be a prism with Frobenius `φ`, and let `L = A[1/I]` be the ring of functions on
`Spec A ∖ V(I)` (for an orientation `d` of the prism, `L` is `Localization.Away d`). An
**F-crystal over `(A, I)`** (Bhatt and Scholze, *Prismatic F-crystals*, Definition 4.1) is a
finite projective `A`-module `M` together with an isomorphism of `L`-modules
`φ_M : (φ^* M)[1/I] ≅ M[1/I]`, where `φ^* M = A ⊗_{φ,A} M`. Since
`(φ^* M)[1/I] = L ⊗_{A, φ} M` and `M[1/I] = L ⊗_A M`, this is an `L`-linear isomorphism
`L ⊗_{A,φ} M ≅ L ⊗_A M` (`TauCeti.Prismatic.FCrystal.OverPrism.linearization`). No bound on the
zeros or poles of `φ_M` along `I` is part of the data. These objects form the category
`Vect^φ(A, I)`; over the Breuil–Kisin prism `(W(k)⟦u⟧, (E))` they are the Breuil–Kisin modules.

The definition uses only the endomorphism `φ` of `A` and the `A`-algebra `L`, so it is made for
any commutative ring `A` with an endomorphism `φ` and any coefficient algebra `L`; the F-crystals
over a prism are the case `L = A[1/I]`. For `L = A` the data is an isomorphism
`A ⊗_{A,φ} M ≅ A ⊗_A M ≅ M`, as for the linearized Frobenius modules of
`TauCeti.FrobeniusModuleCat φ`.

Equivalently, `φ_M` is given by its **Frobenius**
(`TauCeti.Prismatic.FCrystal.OverPrism.frobenius`), the map `F : M → L ⊗_A M`,
`m ↦ φ_M (1 ⊗ m)`, which is semilinear along `A → L`, `a ↦ φ a`: `F (a • m) = φ a • F m`. A
semilinear map defines an F-crystal exactly when its linearization `s ⊗ m ↦ s • F m` is an
isomorphism (`TauCeti.Prismatic.FCrystal.OverPrism.ofFrobenius`). The image of the Frobenius
spans `L ⊗_A M`, so the Frobenius is zero only when `L ⊗_A M = 0`
(`TauCeti.Prismatic.FCrystal.OverPrism.frobenius_eq_zero_iff`).

An F-crystal is **effective** (`TauCeti.Prismatic.FCrystal.OverPrism.IsEffective`) when its
Frobenius takes values in the image of `M → L ⊗_A M`, `m ↦ 1 ⊗ m`, that is, when `φ_M` has no
poles along `I`. On the free module `A` of rank one, `a ↦ u • (1 ⊗ φ a)` is the Frobenius of an
F-crystal for every unit `u` of `L` (`TauCeti.Prismatic.FCrystal.OverPrism.rankOne`); for
`u = 1` it is the unit F-crystal `(A, φ)` (`TauCeti.Prismatic.FCrystal.OverPrism.unit`). Over the
Breuil–Kisin prism the units of `W(k)⟦u⟧[1/E]` include `c • E ^ n` for `c ∈ W(k)⟦u⟧ˣ` and
`n ∈ ℤ`, so these are the rank-one Breuil–Kisin modules with Frobenius `c E ^ n φ`. The rank-one
F-crystal is effective exactly when `u` lies in the image of `A`
(`TauCeti.Prismatic.FCrystal.OverPrism.isEffective_rankOne_iff`).

F-crystals form a full subcategory of Mathlib's inserter category `CategoryTheory.Inserter` of
the functors `L ⊗_{A,φ} -` and `L ⊗_A -` from `A`-modules to `L`-modules. So morphisms of
F-crystals are the `A`-linear maps `f : M → N` with `φ_N ∘ (L ⊗ f) = (L ⊗ f) ∘ φ_M`, equivalently
with `(L ⊗ f) ∘ F_M = F_N ∘ f`
(`TauCeti.Prismatic.FCrystal.OverPrism.map_comp_linearization_hom_iff`), and the forgetful functor
to `A`-modules is faithful and reflects isomorphisms.

## Main definitions

* `TauCeti.Prismatic.FCrystal.IsOverPrism φ L`: the objects of the inserter of `L ⊗_{A,φ} -` and
  `L ⊗_A -` that are F-crystals.
* `TauCeti.Prismatic.FCrystal.OverPrism φ L`: the category of F-crystals over `(A, φ)` with
  coefficients in `L`.
* `TauCeti.Prismatic.FCrystal.OverPrism.of`: the F-crystal of a finite projective module with an
  isomorphism `L ⊗_{A,φ} M ≅ L ⊗_A M`.
* `TauCeti.Prismatic.FCrystal.OverPrism.frobenius`: the semilinear Frobenius `M → L ⊗_A M`.
* `TauCeti.Prismatic.FCrystal.OverPrism.ofFrobenius`: the F-crystal of a semilinear map with
  invertible linearization.
* `TauCeti.Prismatic.FCrystal.OverPrism.IsEffective`: the Frobenius has no poles.
* `TauCeti.Prismatic.FCrystal.OverPrism.forget`: the forgetful functor to `A`-modules.
* `TauCeti.Prismatic.FCrystal.OverPrism.rankOne φ L u`: the free F-crystal of rank one with
  Frobenius `a ↦ u • (1 ⊗ φ a)`, and `TauCeti.Prismatic.FCrystal.OverPrism.unit φ L`, the case
  `u = 1`.

## Main results

* `TauCeti.Prismatic.FCrystal.OverPrism.linearization_hom_tmul`: `φ_M (s ⊗ m) = s • F m`.
* `TauCeti.Prismatic.FCrystal.OverPrism.span_range_frobenius`: the image of the Frobenius spans
  `L ⊗_A M`.
* `TauCeti.Prismatic.FCrystal.OverPrism.frobenius_eq_zero_iff`: the Frobenius vanishes only when
  `L ⊗_A M` is zero.
* `TauCeti.Prismatic.FCrystal.OverPrism.map_comp_linearization_hom_iff`: a module map intertwines
  the linearizations exactly when it intertwines the Frobenii, so morphisms and isomorphisms can be
  built from either square (`TauCeti.Prismatic.FCrystal.OverPrism.homMkOfFrobenius`,
  `TauCeti.Prismatic.FCrystal.OverPrism.isoMkOfFrobenius`).
* `TauCeti.Prismatic.FCrystal.OverPrism.isEffective_rankOne_iff`: the rank-one F-crystal with
  Frobenius `a ↦ u • (1 ⊗ φ a)` is effective exactly when `u` comes from `A`; in particular the
  unit F-crystal is effective (`TauCeti.Prismatic.FCrystal.OverPrism.isEffective_unit`).

## References

* B. Bhatt and P. Scholze, *Prismatic F-crystals and crystalline Galois representations*,
  Camb. J. Math. 11 (2023), Definition 4.1 and Example 4.3.
-/

public section

noncomputable section

open CategoryTheory
open scoped ChangeOfRings

universe u

namespace TauCeti.Prismatic.FCrystal

variable {A : Type u} [CommRing A] (φ : A →+* A) (L : Type u) [CommRing L] [Algebra A L]

/-- The property of an object of the inserter of `L ⊗_{A,φ} -` and `L ⊗_A -`, an `A`-module `M`
with an `L`-linear map `L ⊗_{A,φ} M → L ⊗_A M`, of being an F-crystal: `M` is finite projective
and the map is an isomorphism. -/
abbrev IsOverPrism :
    ObjectProperty (Inserter (ModuleCat.extendScalars.{u} ((algebraMap A L).comp φ))
      (ModuleCat.extendScalars.{u} (algebraMap A L))) :=
  fun M ↦ Module.Finite A M.obj ∧ Module.Projective A M.obj ∧ IsIso M.hom

/-- An **F-crystal** over a commutative ring `A` with an endomorphism `φ`, with coefficients in an
`A`-algebra `L`: a finite projective `A`-module `M` with an `L`-linear isomorphism
`L ⊗_{A,φ} M ≅ L ⊗_A M`. For a prism `(A, I)` with Frobenius `φ` and `L = A[1/I]` these are the
F-crystals over the prism (Bhatt and Scholze, *Prismatic F-crystals*, Definition 4.1): the
isomorphism is `(φ^* M)[1/I] ≅ M[1/I]`. They form a full subcategory of the inserter of the
functors `L ⊗_{A,φ} -` and `L ⊗_A -`, whose morphisms are the module maps `f` with
`φ_N ∘ (L ⊗ f) = (L ⊗ f) ∘ φ_M`. -/
abbrev OverPrism :=
  (IsOverPrism φ L).FullSubcategory

namespace OverPrism

variable {φ L}

/-- The underlying `A`-module of an F-crystal. -/
abbrev carrier (M : OverPrism φ L) : ModuleCat.{u} A :=
  M.obj.obj

instance (M : OverPrism φ L) : Module.Finite A M.carrier :=
  M.property.1

instance (M : OverPrism φ L) : Module.Projective A M.carrier :=
  M.property.2.1

instance (M : OverPrism φ L) : IsIso M.obj.hom :=
  M.property.2.2

/-- The linearized Frobenius `L ⊗_{A,φ} M ≅ L ⊗_A M` of an F-crystal. -/
def linearization (M : OverPrism φ L) :
    (ModuleCat.extendScalars ((algebraMap A L).comp φ)).obj M.carrier ≅
      (ModuleCat.extendScalars (algebraMap A L)).obj M.carrier :=
  asIso M.obj.hom

theorem linearization_hom (M : OverPrism φ L) : M.linearization.hom = M.obj.hom := (rfl)

/-- The F-crystal on a finite projective `A`-module `M` with linearized Frobenius
`e : L ⊗_{A,φ} M ≅ L ⊗_A M`. -/
@[expose] def of (M : ModuleCat.{u} A) [Module.Finite A M] [Module.Projective A M]
    (e : (ModuleCat.extendScalars ((algebraMap A L).comp φ)).obj M ≅
      (ModuleCat.extendScalars (algebraMap A L)).obj M) : OverPrism φ L :=
  ⟨⟨e.hom⟩, ‹_›, ‹_›, inferInstance⟩

@[simp] theorem of_carrier (M : ModuleCat.{u} A) [Module.Finite A M] [Module.Projective A M]
    (e : (ModuleCat.extendScalars ((algebraMap A L).comp φ)).obj M ≅
      (ModuleCat.extendScalars (algebraMap A L)).obj M) :
    (of M e).carrier = M := (rfl)

@[simp] theorem of_linearization (M : ModuleCat.{u} A) [Module.Finite A M]
    [Module.Projective A M]
    (e : (ModuleCat.extendScalars ((algebraMap A L).comp φ)).obj M ≅
      (ModuleCat.extendScalars (algebraMap A L)).obj M) :
    (of M e).linearization = e :=
  Iso.ext (rfl)

/-! ### The Frobenius -/

section Frobenius

variable (M : OverPrism φ L)

/-- The **Frobenius** of an F-crystal: the map `M → L ⊗_A M`, `m ↦ φ_M (1 ⊗ m)`, semilinear along
`a ↦ φ a` from `A` to `L`. -/
def frobenius :
    M.carrier →ₛₗ[(algebraMap A L).comp φ] (ModuleCat.extendScalars (algebraMap A L)).obj
      M.carrier :=
  ModuleCat.extendScalarsHomEquivSemilinearMap _ _ _ M.linearization.hom

theorem frobenius_apply (m : M.carrier) :
    M.frobenius m = M.linearization.hom ((1 : L) ⊗ₜ[A,(algebraMap A L).comp φ] m) :=
  ModuleCat.extendScalarsHomEquivSemilinearMap_apply _ _ m

/-- The Frobenius is `φ`-semilinear: `F (a • m) = φ a • F m`. -/
theorem frobenius_smul (a : A) (m : M.carrier) :
    M.frobenius (a • m) = algebraMap A L (φ a) • M.frobenius m :=
  M.frobenius.map_smulₛₗ a m

/-- The linearization is the linearization of the Frobenius. -/
theorem linearization_hom_eq :
    M.linearization.hom =
      (ModuleCat.extendScalarsHomEquivSemilinearMap _ _ _).symm M.frobenius :=
  ((ModuleCat.extendScalarsHomEquivSemilinearMap _ _ _).symm_apply_apply _).symm

/-- The linearization in terms of the Frobenius: `φ_M (s ⊗ m) = s • F m`. -/
@[simp]
theorem linearization_hom_tmul (s : L) (m : M.carrier) :
    M.linearization.hom (s ⊗ₜ[A,(algebraMap A L).comp φ] m) = s • M.frobenius m := by
  rw [linearization_hom_eq]
  exact ModuleCat.extendScalarsHomEquivSemilinearMap_symm_apply_tmul _ M.frobenius s m

/-- The inverse of the linearization sends `F m` to `1 ⊗ m`. -/
@[simp]
theorem linearization_inv_frobenius (m : M.carrier) :
    M.linearization.inv.hom (M.frobenius m) = (1 : L) ⊗ₜ[A,(algebraMap A L).comp φ] m := by
  rw [frobenius_apply]
  exact M.linearization.hom_inv_id_apply _

/-- The image of the Frobenius spans `L ⊗_A M`: the linearization is surjective. -/
theorem span_range_frobenius : Submodule.span L (Set.range M.frobenius) = ⊤ := by
  rw [← ModuleCat.range_extendScalarsHomEquivSemilinearMap_symm, ← linearization_hom_eq,
    LinearMap.range_eq_top]
  exact M.linearization.toLinearEquiv.surjective

/-- The Frobenius of an F-crystal vanishes only when `L ⊗_A M` is zero. -/
theorem frobenius_eq_zero_iff :
    M.frobenius = 0 ↔ Subsingleton ((ModuleCat.extendScalars (algebraMap A L)).obj M.carrier) :=
  M.frobenius.eq_zero_iff_subsingleton_of_span_range_eq_top M.span_range_frobenius

/-- An F-crystal is **effective** when its Frobenius has no poles: it takes values in the image of
`M → L ⊗_A M`, `m ↦ 1 ⊗ m`. -/
def IsEffective : Prop :=
  ∀ m, M.frobenius m ∈ Set.range (ModuleCat.ExtendScalars.oneTmul (algebraMap A L) M.carrier)

theorem isEffective_iff :
    M.IsEffective ↔ ∀ m, ∃ m', (1 : L) ⊗ₜ[A,algebraMap A L] m' = M.frobenius m := by
  simp only [IsEffective, Set.mem_range, ModuleCat.ExtendScalars.oneTmul_apply]
  -- The two sides differ only in how the `A`-module structure of `L` along `algebraMap A L`
  -- is written inside the tensor product, which agree by definition.
  exact Iff.rfl

end Frobenius

section OfFrobenius

variable (M : ModuleCat.{u} A) [Module.Finite A M] [Module.Projective A M]
  (F : M →ₛₗ[(algebraMap A L).comp φ] (ModuleCat.extendScalars (algebraMap A L)).obj M)
  [IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap _ M _).symm F)]

/-- The F-crystal defined by a semilinear map `F : M → L ⊗_A M` whose linearization
`s ⊗ m ↦ s • F m` is an isomorphism. -/
@[expose] def ofFrobenius : OverPrism φ L :=
  of M (asIso ((ModuleCat.extendScalarsHomEquivSemilinearMap _ M _).symm F))

@[simp] theorem ofFrobenius_carrier : (ofFrobenius M F).carrier = M := (rfl)

theorem ofFrobenius_linearization_hom :
    (ofFrobenius M F).linearization.hom =
      (ModuleCat.extendScalarsHomEquivSemilinearMap _ M _).symm F := (rfl)

@[simp] theorem frobenius_ofFrobenius : (ofFrobenius M F).frobenius = F :=
  (ModuleCat.extendScalarsHomEquivSemilinearMap _ M _).apply_symm_apply F

/-- The F-crystal of a semilinear map `F` is effective exactly when `F` takes values in the image
of `m ↦ 1 ⊗ m`. -/
theorem isEffective_ofFrobenius_iff :
    (ofFrobenius M F).IsEffective ↔
      ∀ m, F m ∈ Set.range (ModuleCat.ExtendScalars.oneTmul (algebraMap A L) M) := by
  unfold IsEffective
  rw [frobenius_ofFrobenius]
  -- The carrier of `ofFrobenius M F` is `M` by definition.
  exact Iff.rfl

end OfFrobenius

/-- The linearization of the Frobenius of an F-crystal is an isomorphism. -/
instance (M : OverPrism φ L) :
    IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap _ _ _).symm M.frobenius) := by
  rw [← M.linearization_hom_eq]
  infer_instance

/-- An F-crystal is the F-crystal of its Frobenius. -/
@[simp]
theorem ofFrobenius_frobenius (M : OverPrism φ L) : ofFrobenius M.carrier M.frobenius = M := by
  obtain ⟨⟨h⟩, hM⟩ := M
  refine ObjectProperty.FullSubcategory.ext ?_
  -- Both inserter objects have the same underlying module; their structure maps agree because
  -- linearizing the Frobenius of `h` gives back `h`.
  exact congrArg Inserter.mk
    ((ModuleCat.extendScalarsHomEquivSemilinearMap _ _ _).symm_apply_apply h)

/-! ### Morphisms -/

variable {M N : OverPrism φ L}

/-- The underlying module map of a morphism of F-crystals intertwines the linearized
Frobenii: `φ_N ∘ (L ⊗ f) = (L ⊗ f) ∘ φ_M`. -/
@[reassoc (attr := simp, grind _=_)]
theorem comm (f : M ⟶ N) :
    (ModuleCat.extendScalars ((algebraMap A L).comp φ)).map f.hom.hom ≫ N.linearization.hom =
      M.linearization.hom ≫ (ModuleCat.extendScalars (algebraMap A L)).map f.hom.hom :=
  f.hom.comm

/-- Two morphisms of F-crystals agree when their underlying module maps agree. -/
@[ext]
theorem hom_ext {f g : M ⟶ N} (h : f.hom.hom = g.hom.hom) : f = g :=
  ObjectProperty.hom_ext _ (Inserter.hom_ext h)

/-- A morphism of F-crystals from a module map intertwining the linearized Frobenii. -/
def homMk (f : M.carrier ⟶ N.carrier)
    (h : (ModuleCat.extendScalars ((algebraMap A L).comp φ)).map f ≫ N.linearization.hom =
      M.linearization.hom ≫ (ModuleCat.extendScalars (algebraMap A L)).map f) : M ⟶ N :=
  ObjectProperty.homMk ⟨f, h⟩

@[simp] theorem homMk_hom_hom (f : M.carrier ⟶ N.carrier) (h) : (homMk f h).hom.hom = f :=
  (rfl)

/-- A module map intertwines the linearized Frobenii exactly when it intertwines the Frobenii:
`(L ⊗ f) (F_M m) = F_N (f m)`. -/
theorem map_comp_linearization_hom_iff (f : M.carrier ⟶ N.carrier) :
    (ModuleCat.extendScalars ((algebraMap A L).comp φ)).map f ≫ N.linearization.hom =
        M.linearization.hom ≫ (ModuleCat.extendScalars (algebraMap A L)).map f ↔
      ∀ m, (ModuleCat.extendScalars (algebraMap A L)).map f (M.frobenius m) =
        N.frobenius (f m) := by
  rw [M.linearization_hom_eq, N.linearization_hom_eq]
  exact ModuleCat.extendScalars_map_comp_extendScalarsHomEquivSemilinearMap_symm_eq_iff _ f _
    M.frobenius N.frobenius

/-- A morphism of F-crystals commutes with the Frobenii. -/
@[simp]
theorem map_frobenius (f : M ⟶ N) (m : M.carrier) :
    (ModuleCat.extendScalars (algebraMap A L)).map f.hom.hom (M.frobenius m) =
      N.frobenius (f.hom.hom m) :=
  (map_comp_linearization_hom_iff f.hom.hom).mp (comm f) m

/-- A morphism of F-crystals from a module map intertwining the Frobenii. -/
def homMkOfFrobenius (f : M.carrier ⟶ N.carrier)
    (h : ∀ m, (ModuleCat.extendScalars (algebraMap A L)).map f (M.frobenius m) =
      N.frobenius (f m)) : M ⟶ N :=
  homMk f ((map_comp_linearization_hom_iff f).mpr h)

@[simp] theorem homMkOfFrobenius_hom_hom (f : M.carrier ⟶ N.carrier) (h) :
    (homMkOfFrobenius f h).hom.hom = f := (rfl)

/-- An isomorphism of F-crystals from a module isomorphism intertwining the linearized
Frobenii. -/
def isoMk (e : M.carrier ≅ N.carrier)
    (h : (ModuleCat.extendScalars ((algebraMap A L).comp φ)).map e.hom ≫ N.linearization.hom =
      M.linearization.hom ≫ (ModuleCat.extendScalars (algebraMap A L)).map e.hom) : M ≅ N :=
  (IsOverPrism φ L).isoMk (Inserter.mkIso e h)

@[simp] theorem isoMk_hom_hom_hom (e : M.carrier ≅ N.carrier) (h) :
    (isoMk e h).hom.hom.hom = e.hom :=
  (rfl)

@[simp] theorem isoMk_inv_hom_hom (e : M.carrier ≅ N.carrier) (h) :
    (isoMk e h).inv.hom.hom = e.inv :=
  (rfl)

/-- An isomorphism of F-crystals from a module isomorphism intertwining the Frobenii. -/
def isoMkOfFrobenius (e : M.carrier ≅ N.carrier)
    (h : ∀ m, (ModuleCat.extendScalars (algebraMap A L)).map e.hom (M.frobenius m) =
      N.frobenius (e.hom m)) : M ≅ N :=
  isoMk e ((map_comp_linearization_hom_iff e.hom).mpr h)

@[simp] theorem isoMkOfFrobenius_hom_hom_hom (e : M.carrier ≅ N.carrier) (h) :
    (isoMkOfFrobenius e h).hom.hom.hom = e.hom :=
  (rfl)

@[simp] theorem isoMkOfFrobenius_inv_hom_hom (e : M.carrier ≅ N.carrier) (h) :
    (isoMkOfFrobenius e h).inv.hom.hom = e.inv :=
  (rfl)

variable (φ L) in
/-- The forgetful functor from F-crystals to `A`-modules. -/
-- Exposed so that `(forget φ L).obj M` reduces to `M.carrier` in dependent morphism types.
@[expose] def forget : OverPrism φ L ⥤ ModuleCat.{u} A :=
  (IsOverPrism φ L).ι ⋙ Inserter.proj _ _

@[simp] theorem forget_obj (M : OverPrism φ L) : (forget φ L).obj M = M.carrier := (rfl)

@[simp] theorem forget_map (f : M ⟶ N) : (forget φ L).map f = f.hom.hom := (rfl)

instance : (forget φ L).Faithful :=
  inferInstanceAs ((IsOverPrism φ L).ι ⋙ Inserter.proj _ _).Faithful

/-- A morphism of F-crystals is an isomorphism when its underlying module map is. -/
instance : (forget φ L).ReflectsIsomorphisms :=
  inferInstanceAs ((IsOverPrism φ L).ι ⋙ Inserter.proj _ _).ReflectsIsomorphisms

/-! ### The rank-one F-crystals -/

section RankOne

variable (φ L)

/-- The Frobenius `a ↦ u • (1 ⊗ φ a)` of the free module `A` of rank one, for `u ∈ L`. -/
def rankOneFrobenius (u : L) :
    ModuleCat.of A A →ₛₗ[(algebraMap A L).comp φ]
      (ModuleCat.extendScalars (algebraMap A L)).obj (ModuleCat.of A A) :=
  letI : RingHomCompTriple φ (algebraMap A L) ((algebraMap A L).comp φ) := ⟨rfl⟩
  u • (ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A)).comp
    φ.toSemilinearMap

theorem rankOneFrobenius_apply (u : L) (a : A) :
    rankOneFrobenius φ L u a =
      u • ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A) (φ a) :=
  (rfl)

/-- For a unit `u` of `L`, the linearization `s ⊗ a ↦ s • u • (1 ⊗ φ a)` of `rankOneFrobenius` is
bijective: in the bases `1 ⊗ 1` it is multiplication by `u`. -/
instance isIso_linearization_rankOneFrobenius (u : Lˣ) :
    IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap _ _ _).symm
      (rankOneFrobenius φ L (u : L))) := by
  let b := Module.Basis.singleton Unit A
  let b₁ := ModuleCat.ExtendScalars.basis ((algebraMap A L).comp φ) (M := ModuleCat.of A A) b
  let b₂ := ModuleCat.ExtendScalars.basis (algebraMap A L) (M := ModuleCat.of A A) b
  let e := (b₁.equiv b₂ (Equiv.refl Unit)).trans (LinearEquiv.smulOfUnit u)
  have he : ((ModuleCat.extendScalarsHomEquivSemilinearMap _ _ _).symm
      (rankOneFrobenius φ L (u : L))).hom = e.toLinearMap := b₁.ext fun i ↦ by
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, Module.Basis.equiv_apply]
    simp only [b₁, b₂, b, ModuleCat.ExtendScalars.basis_apply, Module.Basis.singleton_apply,
      Equiv.refl_apply]
    refine (ModuleCat.extendScalarsHomEquivSemilinearMap_symm_apply_oneTmul _ _ _).trans ?_
    rw [rankOneFrobenius_apply, φ.map_one]
    -- `LinearEquiv.smulOfUnit u` is by definition the action `x ↦ u • x` of the unit `u`.
    exact (Units.smul_def u _).symm
  rw [show (ModuleCat.extendScalarsHomEquivSemilinearMap _ _ _).symm
      (rankOneFrobenius φ L (u : L)) = e.toModuleIso.hom from ModuleCat.hom_ext he]
  infer_instance

/-- The **rank-one F-crystal** with Frobenius `a ↦ u • (1 ⊗ φ a)` on the free module `A`, for a
unit `u` of `L`. Over the Breuil–Kisin prism, `u = c • E ^ n` gives the rank-one Breuil–Kisin
module with Frobenius `c E ^ n φ`. -/
@[expose] def rankOne (u : Lˣ) : OverPrism φ L :=
  ofFrobenius (ModuleCat.of A A) (rankOneFrobenius φ L (u : L))

@[simp] theorem rankOne_carrier (u : Lˣ) : (rankOne φ L u).carrier = ModuleCat.of A A := (rfl)

@[simp]
theorem rankOne_frobenius_apply (u : Lˣ) (a : A) :
    (rankOne φ L u).frobenius a =
      (u : L) • ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A) (φ a) :=
  DFunLike.congr_fun (frobenius_ofFrobenius (ModuleCat.of A A) (rankOneFrobenius φ L (u : L))) a

/-- The **unit F-crystal** `(A, φ)`, with Frobenius `a ↦ 1 ⊗ φ a`. -/
abbrev unit : OverPrism φ L :=
  rankOne φ L 1

theorem unit_frobenius_apply (a : A) :
    (unit φ L).frobenius a =
      ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A) (φ a) := by
  rw [rankOne_frobenius_apply, Units.val_one, one_smul]

/-- The rank-one F-crystal with Frobenius `a ↦ u • (1 ⊗ φ a)` is effective exactly when `u` is the
image of an element of `A`. -/
theorem isEffective_rankOne_iff (u : Lˣ) :
    (rankOne φ L u).IsEffective ↔ (u : L) ∈ Set.range (algebraMap A L) := by
  let b := ModuleCat.ExtendScalars.basis (algebraMap A L) (M := ModuleCat.of A A)
    (Module.Basis.singleton Unit A)
  -- Every element `1 ⊗ a` is `algebraMap A L a • (1 ⊗ 1)`, and `1 ⊗ 1` is a basis vector.
  have hb (a : A) : ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A) a =
      algebraMap A L a • b () := by
    rw [ModuleCat.ExtendScalars.basis_apply, Module.Basis.singleton_apply, ← map_smulₛₗ,
      smul_eq_mul, mul_one]
  unfold rankOne
  rw [isEffective_ofFrobenius_iff]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ a ↦ ⟨c * φ a, ?_⟩⟩
  · obtain ⟨c, hc⟩ := h (1 : A)
    refine ⟨c, ?_⟩
    rw [rankOneFrobenius_apply, φ.map_one, hb, hb, (algebraMap A L).map_one, one_smul] at hc
    simpa [Algebra.smul_def] using congrArg (fun x ↦ b.repr x ()) hc
  · rw [rankOneFrobenius_apply, ← hc, ← smul_eq_mul, map_smulₛₗ]

/-- The unit F-crystal is effective. -/
theorem isEffective_unit : (unit φ L).IsEffective :=
  (isEffective_rankOne_iff φ L 1).mpr ⟨1, map_one _⟩

end RankOne

end OverPrism

end TauCeti.Prismatic.FCrystal
