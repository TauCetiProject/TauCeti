/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.RingTheory.QCalculus.Framing.Connection

/-!
# The category of flat `q`-connections

Let `E` be a commutative `D`-algebra with a `q`-framing `F` (`TauCeti.QFraming`), with
automorphisms `γ_s` and `q`-derivatives `∇_s`. This file defines the category
`TauCeti.QConnectionCat F` of modules with a flat `q`-connection (`TauCeti.QConnection`): an
object is an `E`-module `M`, on which `D` acts through `E`, with commuting `D`-linear operators
`∇_s` satisfying `∇_s (f m) = γ_s f ∇_s m + (∇_s f) m`, and a morphism is an `E`-linear map `φ`
with `φ ∘ ∇_s = ∇'_s ∘ φ` for every `s`, a **horizontal** map.

The algebra `E` with its `q`-derivatives is an object, the unit (`TauCeti.QConnectionCat.unit`),
and forgetting the connection is a faithful functor to `E`-modules
(`TauCeti.QConnectionCat.toModuleCat`). A horizontal map also intertwines the shift operators
`Γ_s = id + (q - 1) x_s ∇_s` (`TauCeti.QConnectionCat.hom_shift`); by
`TauCeti.QConnection.map_nabla_iff_map_shift` the converse holds when the `(q - 1) x_s` are regular
on the target.

For `E = S⟦h⟧` with an étale framing over `A⟦h⟧` and `q = 1 + h`, the full subcategory of finite
projective objects is Scholze's category of modules with flat `q`-connection.

## Main definitions

* `TauCeti.QConnectionCat F`: the category of flat `q`-connections over the `q`-framing `F`.
* `TauCeti.QConnectionCat.unit`: the algebra with its `q`-derivatives.
* `TauCeti.QConnectionCat.toModuleCat`: the forgetful functor to `E`-modules.

## References

* P. Scholze, *Canonical q-deformations in arithmetic geometry*, Ann. Fac. Sci. Toulouse Math.
  (6) 26 (2017), no. 5, Definition 7.3 and Remark 7.4.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti

universe v

variable {ι D E : Type*} [CommRing D] [CommRing E] [Algebra D E] {q : D}

variable (F : QFraming ι E q) in
/-- The category of **flat `q`-connections** over a `q`-framing `F` of `E`: an object is an
`E`-module, on which `D` acts through `E`, with a flat `q`-connection, and a morphism is an
`E`-linear map intertwining the operators `∇_s`. -/
structure QConnectionCat where
  /-- The underlying type. -/
  carrier : Type v
  [isAddCommGroup : AddCommGroup carrier]
  [isModuleCoeff : Module D carrier]
  [isModule : Module E carrier]
  [isScalarTower : IsScalarTower D E carrier]
  /-- The flat `q`-connection. -/
  conn : QConnection F carrier

attribute [instance] QConnectionCat.isAddCommGroup QConnectionCat.isModuleCoeff
  QConnectionCat.isModule QConnectionCat.isScalarTower

namespace QConnectionCat

variable {F : QFraming ι E q}

instance : CoeSort (QConnectionCat.{v} F) (Type v) :=
  ⟨carrier⟩

attribute [coe] carrier

variable (F) in
/-- The object of the category of flat `q`-connections given by the flat `q`-connection `C` on the
`E`-module `M`. -/
abbrev of (M : Type v) [AddCommGroup M] [Module D M] [Module E M] [IsScalarTower D E M]
    (C : QConnection F M) : QConnectionCat.{v} F :=
  ⟨M, C⟩

@[simp]
theorem coe_of (M : Type v) [AddCommGroup M] [Module D M] [Module E M] [IsScalarTower D E M]
    (C : QConnection F M) : (of F M C : Type v) = M :=
  rfl

@[simp]
theorem of_conn (M : Type v) [AddCommGroup M] [Module D M] [Module E M] [IsScalarTower D E M]
    (C : QConnection F M) : (of F M C).conn = C :=
  rfl

/-- A morphism of flat `q`-connections: an `E`-linear map intertwining the operators `∇_s`. -/
structure Hom (X Y : QConnectionCat.{v} F) where
  /-- The underlying `E`-linear map. -/
  hom : X →ₗ[E] Y
  /-- The underlying map intertwines the operators `∇_s`. -/
  comm (s : ι) (x : X) : hom (X.conn.nabla s x) = Y.conn.nabla s (hom x)

attribute [simp] Hom.comm

instance : Category (QConnectionCat.{v} F) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ _ ↦ rfl⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun _ _ ↦ by simp⟩

/-- Two morphisms of flat `q`-connections agree when their underlying linear maps agree. -/
@[ext]
theorem hom_ext {X Y : QConnectionCat.{v} F} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; congr

@[simp]
theorem id_hom (X : QConnectionCat.{v} F) : (𝟙 X : X ⟶ X).hom = LinearMap.id :=
  (rfl)

@[simp]
theorem comp_hom {X Y Z : QConnectionCat.{v} F} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom ∘ₗ f.hom :=
  (rfl)

/-- The morphism of flat `q`-connections given by an `E`-linear map intertwining the operators
`∇_s`. -/
abbrev homMk {X Y : QConnectionCat.{v} F} (f : X →ₗ[E] Y)
    (hf : ∀ (s : ι) (x : X), f (X.conn.nabla s x) = Y.conn.nabla s (f x)) : X ⟶ Y :=
  ⟨f, hf⟩

/-- The isomorphism of flat `q`-connections given by an `E`-linear equivalence intertwining the
operators `∇_s`. -/
def isoMk {X Y : QConnectionCat.{v} F} (e : X ≃ₗ[E] Y)
    (he : ∀ (s : ι) (x : X), e (X.conn.nabla s x) = Y.conn.nabla s (e x)) : X ≅ Y where
  hom := homMk e.toLinearMap he
  inv := homMk e.symm.toLinearMap fun s y ↦ e.injective (by simp [he])
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

@[simp]
theorem isoMk_hom_hom {X Y : QConnectionCat.{v} F} (e : X ≃ₗ[E] Y)
    (he : ∀ (s : ι) (x : X), e (X.conn.nabla s x) = Y.conn.nabla s (e x)) :
    (isoMk e he).hom.hom = e.toLinearMap :=
  (rfl)

@[simp]
theorem isoMk_inv_hom {X Y : QConnectionCat.{v} F} (e : X ≃ₗ[E] Y)
    (he : ∀ (s : ι) (x : X), e (X.conn.nabla s x) = Y.conn.nabla s (e x)) :
    (isoMk e he).inv.hom = e.symm.toLinearMap :=
  (rfl)

/-- A morphism of flat `q`-connections intertwines the shift operators
`Γ_s = id + (q - 1) x_s ∇_s`. -/
@[simp]
theorem hom_shift {X Y : QConnectionCat.{v} F} (f : X ⟶ Y) (s : ι) (x : X) :
    f.hom (X.conn.shift s x) = Y.conn.shift s (f.hom x) := by
  rw [QConnection.shift_apply, QConnection.shift_apply, map_add, map_smul, Hom.comm]

variable (F) in
/-- The **unit** flat `q`-connection: the algebra `E` with its `q`-derivatives `∇_s`. -/
abbrev unit : QConnectionCat F :=
  of F E (QConnection.unit F)

variable (F) in
-- Exposed so that the underlying module of an object is its carrier by definition.
/-- The forgetful functor from flat `q`-connections to `E`-modules. -/
@[expose]
def toModuleCat : QConnectionCat.{v} F ⥤ ModuleCat.{v} E where
  obj X := ModuleCat.of E X
  map f := ModuleCat.ofHom f.hom

@[simp]
theorem toModuleCat_obj (X : QConnectionCat.{v} F) : (toModuleCat F).obj X = ModuleCat.of E X :=
  rfl

@[simp]
theorem toModuleCat_map {X Y : QConnectionCat.{v} F} (f : X ⟶ Y) :
    (toModuleCat F).map f = ModuleCat.ofHom f.hom :=
  rfl

instance : (toModuleCat.{v} F).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

end QConnectionCat

end TauCeti
