/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import TauCeti.Topology.Category.CompactlyGenerated.CartesianClosed

/-!
# Smash products and based mapping spaces of pointed compactly generated spaces

A pointed `u`-compactly generated space is an object of `CompactlyGenerated.{u, w}` under the
one-point space (`TauCeti.PointedCompactlyGenerated`). This file builds the two pointed
constructions that the convenient category supports on top of its convenient products `X ⊗ Y` and
internal homs, and relates them by the pointed exponential law.

* **The smash product** `X ∧ Y = (X ⊗ Y) / (X ∨ Y)` (`TauCeti.PointedCompactlyGenerated.smash`)
  is the smash product of the underlying pointed types (`Pointed.smash`), with the quotient
  topology of the convenient product `X ⊗ Y`, so that the projection
  `TauCeti.PointedCompactlyGenerated.smash.π` is a quotient map. A quotient of a compactly
  generated space is again compactly generated, so no compact-generation correction is needed.
  Based maps out of `X ∧ Y` are the morphisms out of `X ⊗ Y` sending the wedge
  `X × {y₀} ∪ {x₀} × Y` to the basepoint (`TauCeti.PointedCompactlyGenerated.smash.lift`,
  `TauCeti.PointedCompactlyGenerated.smash.hom_ext`). It is functorial in both variables and
  symmetric (`TauCeti.PointedCompactlyGenerated.smash.braiding`).
* **The based mapping space** `Map_*(X, Z)` (`TauCeti.PointedCompactlyGenerated.basedMaps`) is the
  set of based maps in the internal hom `(ihom X).obj Z`, with the compactly generated refinement
  `k` of its subspace topology, pointed at the constant map. A morphism into the internal hom
  whose values are based maps factors through it
  (`TauCeti.PointedCompactlyGenerated.basedMaps.lift`), and the inclusion is a monomorphism.
* **The pointed exponential law.** Currying identifies based maps `X ∧ Y → Z` with based maps
  `Y → Map_*(X, Z)`, the transpose of `f` sending `y` to `x ↦ f [x, y]`
  (`TauCeti.PointedCompactlyGenerated.smashHomEquiv`), naturally in `Y` and `Z`: the functor
  `X ∧ -` is left adjoint to `Map_*(X, -)`
  (`TauCeti.PointedCompactlyGenerated.smashLeftAdjunction`). The unit sends `y` to `x ↦ [x, y]`
  and the counit `X ∧ Map_*(X, Z) → Z` is evaluation. Through the symmetry, the same holds in the
  other variable: based maps `Y ∧ X → Z` are based maps `Y → Map_*(X, Z)`, `y ↦ (x ↦ f [y, x])`,
  and `- ∧ X` is left adjoint to `Map_*(X, -)`
  (`TauCeti.PointedCompactlyGenerated.smashRightAdjunction`).

No separation axiom is assumed: the statements hold for every compactly generated space and every
universe `u` of compact Hausdorff test spaces. This is the topological counterpart of the closed
smash product of pointed types (`Pointed.tensorHomEquiv`). With `X` the circle `S¹`, the
adjunction `- ∧ S¹ ⊣ Map_*(S¹, -)` is the suspension–loop adjunction for the reduced suspension
`ΣY = Y ∧ S¹`, with the circle coordinate last, and the based loop space `ΩZ = Map_*(S¹, Z)`.

## References

* N. E. Steenrod, *A convenient category of topological spaces*, Michigan Math. J. 14 (1967),
  133–152.
* N. P. Strickland, *The category of CGWH spaces*, unpublished notes (2009), §5 (smash products
  and based mapping spaces).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Topology

universe u w

namespace TauCeti

/-- Pointed `u`-compactly generated spaces. -/
abbrev PointedCompactlyGenerated := Under (𝟙_ CompactlyGenerated.{u, w})

namespace PointedCompactlyGenerated

open CompactlyGenerated

/-- The basepoint of a pointed compactly generated space. -/
@[expose]
def point (X : PointedCompactlyGenerated.{u, w}) : X.right := X.hom PUnit.unit

/-- The underlying pointed type. -/
abbrev toPointed (X : PointedCompactlyGenerated.{u, w}) : Pointed.{w} := Pointed.of X.point

/-- The pointed compactly generated space `(A, a)`. -/
@[expose]
def of (A : CompactlyGenerated.{u, w}) (a : A) : PointedCompactlyGenerated.{u, w} :=
  Under.mk (InducedCategory.homMk (TopCat.ofHom ⟨fun _ ↦ a, continuous_const⟩))

@[simp]
theorem of_right (A : CompactlyGenerated.{u, w}) (a : A) : (of A a).right = A := rfl

@[simp]
theorem point_of (A : CompactlyGenerated.{u, w}) (a : A) : (of A a).point = a := rfl

variable {X Y Z X' Y' Z' Z'' : PointedCompactlyGenerated.{u, w}}

/-- Based maps preserve the basepoint. -/
@[simp]
theorem right_point (f : X ⟶ Y) : f.right X.point = Y.point :=
  ConcreteCategory.congr_hom (Under.w f) PUnit.unit

/-- A based map is determined by its underlying map. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : ∀ x, f.right x = g.right x) : f = g :=
  Under.UnderMorphism.ext (ConcreteCategory.hom_ext _ _ h)

/-- The based map given by a morphism of compactly generated spaces preserving the basepoint. -/
@[expose]
def homMk (f : X.right ⟶ Y.right) (hf : f X.point = Y.point) : X ⟶ Y :=
  Under.homMk f (ConcreteCategory.hom_ext _ _ fun p ↦ by
    obtain rfl : p = PUnit.unit := Subsingleton.elim _ _
    exact hf)

@[simp]
theorem homMk_right (f : X.right ⟶ Y.right) (hf : f X.point = Y.point) : (homMk f hf).right = f :=
  rfl

/-! ### The smash product -/

section Smash

variable (X Y) in
/-- The quotient topology on the smash product of the underlying pointed types, coinduced from
the convenient product `X ⊗ Y`. -/
@[expose, instance_reducible]
def smashTopology : TopologicalSpace (Pointed.smash X.toPointed Y.toPointed) :=
  TopologicalSpace.coinduced (fun p : ↑(X.right ⊗ Y.right) ↦ Pointed.smash.mk p.1 p.2)
    inferInstance

variable (X Y) in
/-- The smash product `X ∧ Y = (X ⊗ Y) / (X ∨ Y)` of pointed compactly generated spaces: the
quotient of the convenient product collapsing the wedge `X × {y₀} ∪ {x₀} × Y` to the basepoint. -/
@[expose]
def smash : PointedCompactlyGenerated.{u, w} :=
  of (@CompactlyGenerated.of _ (smashTopology X Y)
    (@uCompactlyGeneratedSpace_of_coinduced _ _ _ (smashTopology X Y) _ _
      continuous_coinduced_rng rfl))
    (Pointed.smash X.toPointed Y.toPointed).point

namespace smash

/-- The class of a pair `(x, y)` in the smash product. -/
@[expose]
def mk (x : X.right) (y : Y.right) : (smash X Y).right := Pointed.smash.mk (X := X.toPointed) x y

variable (X Y) in
/-- The quotient map from the convenient product onto the smash product. -/
@[expose]
def π : X.right ⊗ Y.right ⟶ (smash X Y).right :=
  InducedCategory.homMk (TopCat.ofHom
    (X := (X.right ⊗ Y.right).toTop) (Y := (smash X Y).right.toTop)
    { toFun := fun p ↦ mk p.1 p.2
      continuous_toFun := continuous_coinduced_rng })

@[simp]
theorem π_apply (p : ↑(X.right ⊗ Y.right)) : π X Y p = mk p.1 p.2 := rfl

variable (X Y) in
/-- The smash product carries the quotient topology of the convenient product. -/
theorem isQuotientMap_π : IsQuotientMap (π X Y) where
  surjective a := Pointed.smash.ind (fun x y ↦ ⟨(x, y), rfl⟩) a
  eq_coinduced := rfl

/-- Induction on the smash product: it suffices to treat the classes of pairs. -/
@[elab_as_elim]
theorem ind {motive : (smash X Y).right → Prop} (h : ∀ x y, motive (mk x y))
    (a : (smash X Y).right) : motive a :=
  Pointed.smash.ind (X := X.toPointed) (Y := Y.toPointed) h a

theorem point_eq : (smash X Y).point = mk X.point Y.point :=
  Pointed.smash.point_def (X := X.toPointed) (Y := Y.toPointed)

/-- Two pairs have the same class exactly when they are equal or both lie in the wedge. -/
theorem mk_eq_mk_iff {x x' : X.right} {y y' : Y.right} :
    mk x y = mk x' y' ↔
      x = x' ∧ y = y' ∨ (x = X.point ∨ y = Y.point) ∧ (x' = X.point ∨ y' = Y.point) :=
  Pointed.smash.mk_eq_mk_iff (X := X.toPointed) (Y := Y.toPointed)

/-- A pair represents the basepoint exactly when it lies in the wedge. -/
@[simp]
theorem mk_eq_point_iff {x : X.right} {y : Y.right} :
    mk x y = (smash X Y).point ↔ x = X.point ∨ y = Y.point :=
  Pointed.smash.mk_eq_point_iff (X := X.toPointed) (Y := Y.toPointed)

@[simp]
theorem mk_point_left (y : Y.right) : mk X.point y = (smash X Y).point :=
  mk_eq_point_iff.2 (.inl rfl)

@[simp]
theorem mk_point_right (x : X.right) : mk x Y.point = (smash X Y).point :=
  mk_eq_point_iff.2 (.inr rfl)

/-- The based map out of the smash product induced by a morphism out of the convenient product
sending the wedge to the basepoint. -/
@[expose]
def lift (f : X.right ⊗ Y.right ⟶ Z.right) (hl : ∀ y, f (X.point, y) = Z.point)
    (hr : ∀ x, f (x, Y.point) = Z.point) : smash X Y ⟶ Z :=
  homMk (InducedCategory.homMk (TopCat.ofHom
    (X := (smash X Y).right.toTop) (Y := Z.right.toTop)
    { toFun := (Pointed.smash.lift (X := X.toPointed) (Y := Y.toPointed) (Z := Z.toPointed)
        (fun x y ↦ f (x, y)) hl hr).toFun
      continuous_toFun := continuous_coinduced_dom.2 <| f.hom.hom.continuous.congr fun p ↦
        (Pointed.smash.lift_mk (X := X.toPointed) (Y := Y.toPointed) (Z := Z.toPointed)
          (fun x y ↦ f (x, y)) hl hr p.1 p.2).symm }))
    ((Pointed.smash.lift (X := X.toPointed) (Y := Y.toPointed) (Z := Z.toPointed)
        (fun x y ↦ f (x, y)) hl hr).map_point)

@[simp]
theorem lift_mk (f : X.right ⊗ Y.right ⟶ Z.right) (hl : ∀ y, f (X.point, y) = Z.point)
    (hr : ∀ x, f (x, Y.point) = Z.point) (x : X.right) (y : Y.right) :
    (lift f hl hr).right (mk x y) = f (x, y) :=
  Pointed.smash.lift_mk (X := X.toPointed) (Y := Y.toPointed) (Z := Z.toPointed)
    (fun x y ↦ f (x, y)) hl hr x y

@[simp]
theorem π_comp_lift_right (f : X.right ⊗ Y.right ⟶ Z.right) (hl : ∀ y, f (X.point, y) = Z.point)
    (hr : ∀ x, f (x, Y.point) = Z.point) : π X Y ≫ (lift f hl hr).right = f :=
  ConcreteCategory.hom_ext _ _ fun p ↦ lift_mk f hl hr p.1 p.2

/-- Based maps out of the smash product are determined by their values on pairs. -/
@[ext]
theorem hom_ext {f g : smash X Y ⟶ Z} (h : ∀ x y, f.right (mk x y) = g.right (mk x y)) :
    f = g :=
  PointedCompactlyGenerated.hom_ext (ind h)

/-- The smash product of two based maps. -/
@[expose]
def map (f : X ⟶ X') (g : Y ⟶ Y') : smash X Y ⟶ smash X' Y' :=
  lift ((f.right ⊗ₘ g.right) ≫ π X' Y')
    (fun y ↦ (ConcreteCategory.comp_apply (f.right ⊗ₘ g.right) _ (X.point, y)).trans
      (mk_eq_point_iff.2 (.inl (right_point f))))
    (fun x ↦ (ConcreteCategory.comp_apply (f.right ⊗ₘ g.right) _ (x, Y.point)).trans
      (mk_eq_point_iff.2 (.inr (right_point g))))

@[simp]
theorem map_mk (f : X ⟶ X') (g : Y ⟶ Y') (x : X.right) (y : Y.right) :
    (map f g).right (mk x y) = mk (f.right x) (g.right y) :=
  lift_mk _ _ _ x y

@[simp]
theorem π_comp_map_right (f : X ⟶ X') (g : Y ⟶ Y') :
    π X Y ≫ (map f g).right = (f.right ⊗ₘ g.right) ≫ π X' Y' :=
  π_comp_lift_right _ _ _

@[simp]
theorem map_id : map (𝟙 X) (𝟙 Y) = 𝟙 (smash X Y) := by
  ext; simp

@[simp]
theorem map_comp {X'' Y'' : PointedCompactlyGenerated.{u, w}} (f : X ⟶ X') (f' : X' ⟶ X'')
    (g : Y ⟶ Y') (g' : Y' ⟶ Y'') : map (f ≫ f') (g ≫ g') = map f g ≫ map f' g' := by
  ext; simp

variable (X Y) in
/-- The symmetry `X ∧ Y ≅ Y ∧ X`, `[x, y] ↦ [y, x]`. -/
@[expose]
def braiding : smash X Y ≅ smash Y X where
  hom := lift ((β_ X.right Y.right).hom ≫ π Y X)
    (fun y ↦ (ConcreteCategory.comp_apply (β_ X.right Y.right).hom _ (X.point, y)).trans
      (mk_point_right y))
    (fun x ↦ (ConcreteCategory.comp_apply (β_ X.right Y.right).hom _ (x, Y.point)).trans
      (mk_point_left x))
  inv := lift ((β_ Y.right X.right).hom ≫ π X Y)
    (fun x ↦ (ConcreteCategory.comp_apply (β_ Y.right X.right).hom _ (Y.point, x)).trans
      (mk_point_right x))
    (fun y ↦ (ConcreteCategory.comp_apply (β_ Y.right X.right).hom _ (y, X.point)).trans
      (mk_point_left y))
  hom_inv_id := hom_ext fun x y ↦ by
    rw [Under.comp_right, ConcreteCategory.comp_apply, lift_mk]
    exact lift_mk _ _ _ y x
  inv_hom_id := hom_ext fun y x ↦ by
    rw [Under.comp_right, ConcreteCategory.comp_apply, lift_mk]
    exact lift_mk _ _ _ x y

@[simp]
theorem braiding_hom_right_mk (x : X.right) (y : Y.right) :
    (braiding X Y).hom.right (mk x y) = mk y x :=
  lift_mk _ _ _ x y

@[simp]
theorem braiding_inv_right_mk (x : X.right) (y : Y.right) :
    (braiding X Y).inv.right (mk y x) = mk x y :=
  lift_mk _ _ _ y x

end smash

variable (X) in
/-- The functor `Y ↦ X ∧ Y`. -/
@[expose, simps]
def smashLeft : PointedCompactlyGenerated.{u, w} ⥤ PointedCompactlyGenerated.{u, w} where
  obj Y := smash X Y
  map g := smash.map (𝟙 X) g
  map_id _ := smash.map_id
  map_comp g g' := by rw [← smash.map_comp, Category.comp_id]

variable (X) in
/-- The functor `Y ↦ Y ∧ X`. -/
@[expose, simps]
def smashRight : PointedCompactlyGenerated.{u, w} ⥤ PointedCompactlyGenerated.{u, w} where
  obj Y := smash Y X
  map g := smash.map g (𝟙 X)
  map_id _ := smash.map_id
  map_comp g g' := by rw [← smash.map_comp, Category.comp_id]

end Smash

/-! ### Based mapping spaces -/

section BasedMaps

variable (X Z) in
/-- The based maps `X → Z` as a subset of the internal hom `(ihom X).obj Z`. -/
@[expose]
def basedMapsSet : Set ↑((ihom X.right).obj Z.right) := {f | f X.point = Z.point}

@[simp]
theorem mem_basedMapsSet {f : ↑((ihom X.right).obj Z.right)} :
    f ∈ basedMapsSet X Z ↔ f X.point = Z.point := Iff.rfl

variable (X Z) in
/-- The based mapping space `Map_*(X, Z)`: the based maps `X → Z`, with the compactly generated
refinement `k` of the subspace topology from the internal hom `(ihom X).obj Z`, pointed at the
constant map. -/
@[expose]
def basedMaps : PointedCompactlyGenerated.{u, w} :=
  of (TopCat.toCompactlyGenerated.{u, w}.obj (TopCat.of (basedMapsSet X Z)))
    ⟨MonoidalClosed.curry (snd X.right (𝟙_ _) ≫ Z.hom) PUnit.unit, by
      rw [mem_basedMapsSet, curry_apply]; rfl⟩

namespace basedMaps

instance : FunLike (basedMaps X Z).right X.right Z.right where
  coe f := (f : basedMapsSet X Z).val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- Based maps in `Map_*(X, Z)` are determined by their values. -/
@[ext]
theorem ext {f g : (basedMaps X Z).right} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

@[simp]
theorem apply_point (f : (basedMaps X Z).right) : f X.point = Z.point :=
  (f : basedMapsSet X Z).property

@[simp]
theorem point_apply (x : X.right) : (basedMaps X Z).point x = Z.point :=
  (curry_apply (snd X.right (𝟙_ _) ≫ Z.hom) PUnit.unit x).trans rfl

variable (X Z) in
/-- The inclusion of `Map_*(X, Z)` into the internal hom `(ihom X).obj Z`. -/
@[expose]
def incl : (basedMaps X Z).right ⟶ (ihom X.right).obj Z.right :=
  InducedCategory.homMk (adj.{u, w}.counit.app (TopCat.of (basedMapsSet X Z)) ≫
    TopCat.ofHom (Y := ((ihom X.right).obj Z.right).toTop) ⟨Subtype.val, continuous_subtypeVal⟩)

@[simp]
theorem incl_apply (f : (basedMaps X Z).right) (x : X.right) : incl X Z f x = f x := rfl

theorem incl_injective : Function.Injective (incl X Z) :=
  fun _ _ h ↦ ext fun x ↦ congrArg (fun f : ↑((ihom X.right).obj Z.right) ↦ f x) h

instance : Mono (incl X Z) :=
  ConcreteCategory.mono_of_injective _ incl_injective

/-- A morphism into the internal hom whose values are based maps factors through `Map_*(X, Z)`. -/
@[expose]
def lift {A : CompactlyGenerated.{u, w}} (g : A ⟶ (ihom X.right).obj Z.right)
    (hg : ∀ a, g a X.point = Z.point) : A ⟶ (basedMaps X Z).right :=
  adj.{u, w}.homEquiv A (TopCat.of (basedMapsSet X Z))
    (TopCat.ofHom ⟨fun a ↦ ⟨g a, hg a⟩, g.hom.hom.continuous.subtype_mk _⟩)

@[simp]
theorem lift_apply {A : CompactlyGenerated.{u, w}} (g : A ⟶ (ihom X.right).obj Z.right)
    (hg : ∀ a, g a X.point = Z.point) (a : A) (x : X.right) : lift g hg a x = g a x := rfl

@[simp]
theorem lift_comp_incl {A : CompactlyGenerated.{u, w}} (g : A ⟶ (ihom X.right).obj Z.right)
    (hg : ∀ a, g a X.point = Z.point) : lift g hg ≫ incl X Z = g := rfl

/-- Postcomposition with a based map `Z ⟶ Z'`, as a based map `Map_*(X, Z) ⟶ Map_*(X, Z')`. -/
@[expose]
def map (h : Z ⟶ Z') : basedMaps X Z ⟶ basedMaps X Z' :=
  homMk (lift (incl X Z ≫ (ihom X.right).map h.right) fun f ↦ by
      rw [ConcreteCategory.comp_apply, ihom_map_apply, incl_apply, apply_point, right_point])
    (by ext x; simp)

@[simp]
theorem map_right_apply (h : Z ⟶ Z') (f : (basedMaps X Z).right) (x : X.right) :
    (map h).right f x = h.right (f x) := rfl

@[simp]
theorem map_id : map (𝟙 Z) = 𝟙 (basedMaps X Z) := by
  ext f x; simp

@[simp]
theorem map_comp (h : Z ⟶ Z') (h' : Z' ⟶ Z'') : map (X := X) (h ≫ h') = map h ≫ map h' := by
  ext f x; simp

end basedMaps

variable (X) in
/-- The functor `Z ↦ Map_*(X, Z)`, acting by postcomposition. -/
@[expose, simps]
def basedMapsFunctor : PointedCompactlyGenerated.{u, w} ⥤ PointedCompactlyGenerated.{u, w} where
  obj Z := basedMaps X Z
  map h := basedMaps.map h

end BasedMaps

/-! ### The pointed exponential law -/

section Adjunction

private theorem curry_π_comp_apply (f : smash X Y ⟶ Z) (y : Y.right) (x : X.right) :
    MonoidalClosed.curry (smash.π X Y ≫ f.right) y x = f.right (smash.mk x y) :=
  (curry_apply _ y x).trans (ConcreteCategory.comp_apply _ _ _)

private theorem uncurry_comp_incl_apply (g : Y ⟶ basedMaps X Z) (x : X.right) (y : Y.right) :
    MonoidalClosed.uncurry (g.right ≫ basedMaps.incl X Z) (x, y) = g.right y x :=
  (uncurry_apply _ (x, y)).trans
    (congrArg (fun h : ↑((ihom X.right).obj Z.right) ↦ h x) (ConcreteCategory.comp_apply _ _ y))

variable (X Y Z) in
/-- The pointed exponential law on based maps: a based map `f : X ∧ Y → Z` corresponds to the
based map `Y → Map_*(X, Z)` sending `y` to `x ↦ f [x, y]`. -/
def smashHomEquiv : (smash X Y ⟶ Z) ≃ (Y ⟶ basedMaps X Z) where
  toFun f := homMk (basedMaps.lift (MonoidalClosed.curry (smash.π X Y ≫ f.right)) fun y ↦
      (curry_π_comp_apply f y X.point).trans
        ((congrArg f.right (smash.mk_point_left y)).trans (right_point f)))
    (basedMaps.ext fun x ↦ (curry_π_comp_apply f Y.point x).trans <|
      ((congrArg f.right (smash.mk_point_right x)).trans (right_point f)).trans
        (basedMaps.point_apply x).symm)
  invFun g := smash.lift (MonoidalClosed.uncurry (g.right ≫ basedMaps.incl X Z))
    (fun y ↦ (uncurry_comp_incl_apply g X.point y).trans (basedMaps.apply_point _))
    (fun x ↦ (uncurry_comp_incl_apply g x Y.point).trans <|
      (congrArg (fun h : (basedMaps X Z).right ↦ h x) (right_point g)).trans
        (basedMaps.point_apply x))
  left_inv f := smash.hom_ext fun x y ↦ (smash.lift_mk _ _ _ x y).trans <|
    (uncurry_comp_incl_apply _ x y).trans (curry_π_comp_apply f y x)
  right_inv g := PointedCompactlyGenerated.hom_ext fun y ↦ basedMaps.ext fun x ↦
    (curry_π_comp_apply _ y x).trans <| (smash.lift_mk _ _ _ x y).trans
      (uncurry_comp_incl_apply g x y)

@[simp]
theorem smashHomEquiv_apply_right_apply (f : smash X Y ⟶ Z) (y : Y.right) (x : X.right) :
    (smashHomEquiv X Y Z f).right y x = f.right (smash.mk x y) :=
  curry_π_comp_apply f y x

@[simp]
theorem smashHomEquiv_symm_apply_right_mk (g : Y ⟶ basedMaps X Z) (x : X.right) (y : Y.right) :
    ((smashHomEquiv X Y Z).symm g).right (smash.mk x y) = g.right y x :=
  (smash.lift_mk _ _ _ x y).trans (uncurry_comp_incl_apply g x y)

variable (X) in
/-- The pointed exponential law: `X ∧ -` is left adjoint to `Map_*(X, -)` on pointed compactly
generated spaces. -/
def smashLeftAdjunction : smashLeft X ⊣ basedMapsFunctor X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := smashHomEquiv X
      homEquiv_naturality_left_symm {_ Y Z} f g := smash.hom_ext fun x y ↦
        (smashHomEquiv_symm_apply_right_mk (f ≫ g) x y).trans <|
          ((congrArg ((smashHomEquiv X Y Z).symm g).right (smash.map_mk (𝟙 X) f x y)).trans
            (smashHomEquiv_symm_apply_right_mk g x (f.right y))).symm
      homEquiv_naturality_right f g :=
        PointedCompactlyGenerated.hom_ext fun y ↦ basedMaps.ext fun x ↦
          (smashHomEquiv_apply_right_apply (f ≫ g) y x).trans <|
            congrArg g.right (smashHomEquiv_apply_right_apply f y x).symm }

theorem smashLeftAdjunction_homEquiv (Y Z : PointedCompactlyGenerated.{u, w}) :
    (smashLeftAdjunction X).homEquiv Y Z = smashHomEquiv X Y Z :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) _) _

/-- The unit `Y ⟶ Map_*(X, X ∧ Y)` of the pointed exponential law is the transpose of the identity
of `X ∧ Y`, so by `smashHomEquiv_apply_right_apply` it sends `y` to the based map `x ↦ [x, y]`. -/
@[simp]
theorem smashLeftAdjunction_unit_app (Y : PointedCompactlyGenerated.{u, w}) :
    (smashLeftAdjunction X).unit.app Y = smashHomEquiv X Y (smash X Y) (𝟙 (smash X Y)) := by
  rw [← Adjunction.homEquiv_id, smashLeftAdjunction_homEquiv]
  -- `(smashLeft X).obj Y` is `smash X Y` by definition (`smashLeft_obj`), but the identity
  -- morphism's type depends on it, so the two sides agree only up to unfolding.
  rfl

/-- The counit `X ∧ Map_*(X, Z) ⟶ Z` of the pointed exponential law is evaluation.

This is not a simp lemma: its left-hand side mentions the composite functor in the type of the
counit, which simp unfolds. -/
theorem smashLeftAdjunction_counit_app_right_mk (Z : PointedCompactlyGenerated.{u, w})
    (x : X.right) (f : (basedMaps X Z).right) :
    ((smashLeftAdjunction X).counit.app Z).right (smash.mk x f) = f x := by
  rw [← Adjunction.homEquiv_symm_id, smashLeftAdjunction_homEquiv]
  exact smashHomEquiv_symm_apply_right_mk (𝟙 (basedMaps X Z)) x f

variable (X Y Z) in
/-- The pointed exponential law in the second variable: a based map `f : Y ∧ X → Z` corresponds to
the based map `Y → Map_*(X, Z)` sending `y` to `x ↦ f [y, x]`. -/
def smashRightHomEquiv : (smash Y X ⟶ Z) ≃ (Y ⟶ basedMaps X Z) :=
  (Iso.homCongr (smash.braiding Y X) (Iso.refl Z)).trans (smashHomEquiv X Y Z)

@[simp]
theorem smashRightHomEquiv_apply_right_apply (f : smash Y X ⟶ Z) (y : Y.right) (x : X.right) :
    (smashRightHomEquiv X Y Z f).right y x = f.right (smash.mk y x) := by
  rw [smashRightHomEquiv, Equiv.trans_apply, smashHomEquiv_apply_right_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id, Under.comp_right, ConcreteCategory.comp_apply,
    smash.braiding_inv_right_mk]

@[simp]
theorem smashRightHomEquiv_symm_apply_right_mk (g : Y ⟶ basedMaps X Z) (y : Y.right)
    (x : X.right) : ((smashRightHomEquiv X Y Z).symm g).right (smash.mk y x) = g.right y x := by
  rw [smashRightHomEquiv, Equiv.symm_trans_apply, Iso.homCongr_symm, Iso.homCongr_apply,
    Iso.symm_inv, Iso.refl_symm, Iso.refl_hom, Category.comp_id, Under.comp_right,
    ConcreteCategory.comp_apply, smash.braiding_hom_right_mk, smashHomEquiv_symm_apply_right_mk]

variable (X) in
/-- The pointed exponential law in the second variable: `- ∧ X` is left adjoint to `Map_*(X, -)`
on pointed compactly generated spaces. -/
def smashRightAdjunction : smashRight X ⊣ basedMapsFunctor X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := smashRightHomEquiv X
      homEquiv_naturality_left_symm {_ Y Z} f g := smash.hom_ext fun y x ↦
        (smashRightHomEquiv_symm_apply_right_mk (f ≫ g) y x).trans <|
          ((congrArg ((smashRightHomEquiv X Y Z).symm g).right (smash.map_mk f (𝟙 X) y x)).trans
            (smashRightHomEquiv_symm_apply_right_mk g (f.right y) x)).symm
      homEquiv_naturality_right f g :=
        PointedCompactlyGenerated.hom_ext fun y ↦ basedMaps.ext fun x ↦
          (smashRightHomEquiv_apply_right_apply (f ≫ g) y x).trans <|
            congrArg g.right (smashRightHomEquiv_apply_right_apply f y x).symm }

theorem smashRightAdjunction_homEquiv (Y Z : PointedCompactlyGenerated.{u, w}) :
    (smashRightAdjunction X).homEquiv Y Z = smashRightHomEquiv X Y Z :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) _) _

instance : (smashLeft X).IsLeftAdjoint := (smashLeftAdjunction X).isLeftAdjoint

instance : (smashRight X).IsLeftAdjoint := (smashRightAdjunction X).isLeftAdjoint

instance : (basedMapsFunctor X).IsRightAdjoint := (smashLeftAdjunction X).isRightAdjoint

end Adjunction

end PointedCompactlyGenerated

end TauCeti
