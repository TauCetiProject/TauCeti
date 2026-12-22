/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Topology.Sheaves.Stalks

/-!
# Sheaves of values at points

Let `p : ι → X` be a family of points of a topological space `X` and `T i` a module attached to
each of them. The **sheaf of values at the points** (`TauCeti.Topology.pointValuesPresheaf`) has as
sections over an open set `U` the families `(t i)` with `t i ∈ T i`, indexed by the `i` with
`p i ∈ U`; restriction forgets the points that leave the open set. It is the product of the
skyscraper sheaves with stalk `T i` at `p i`, and it is a sheaf
(`TauCeti.Topology.isSheaf_pointValuesPresheaf`).

A morphism `g : G ⟶ pointValuesPresheaf p T` out of a sheaf `G` imposes, at each point `p i`, a
linear condition on the sections of `G` near `p i`; its kernel is the subsheaf of sections
satisfying all the conditions at the points they cover. The prototype is the normalization
sequence `0 ⟶ 𝒢_C ⟶ ν_* 𝒢 ⟶ ∏_nodes T_node` of a nodal curve `C` with normalization `ν`, whose
kernel `𝒢_C` is the sheaf on `C` of the sections of `ν_* 𝒢` whose values on the two branches of
every node agree. On a Riemann surface, the kernel of evaluation at finitely many points is the
sheaf of functions vanishing there.

## Main definitions

* `TauCeti.Topology.pointValuesPresheaf`: the sheaf of values at a family of points.
* `TauCeti.Topology.pointValuesPresheaf.lift`: the morphism into it given by value maps on the
  stalks at the points.
* `TauCeti.Topology.pointValuesPresheaf.homEquiv`: the universal property, every morphism into it
  is `pointValuesPresheaf.lift` of a unique family of value maps.

## Main results

* `TauCeti.Topology.isSheaf_pointValuesPresheaf`: it is a sheaf.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, Proc. Sympos. Pure
  Math. 62 (1997), Part 2, 45–96, proof of Lemma 10, for the normalization sequence of a nodal
  curve.
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §§12–16.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TauCeti.Topology

variable {X : TopCat.{u}} {R : Type u} [Ring R] {ι : Type u} (p : ι → X)
  (T : ι → ModuleCat.{u} R)

/-- The **sheaf of values at the points** `p i`: its sections over `U` are the families `(t i)`,
`t i ∈ T i`, indexed by the `i` with `p i ∈ U`, and restriction to a smaller open set forgets the
points outside it. These are the sections of the product of the skyscraper sheaves with stalk
`T i` at `p i`, written as families of values rather than as a categorical product of
`skyscraperPresheaf`, so that a morphism into it is given by the values it assigns. -/
@[expose] def pointValuesPresheaf : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R where
  obj U := ModuleCat.of R ((i : {i // p i ∈ U.unop}) → T i)
  map h := ModuleCat.ofHom
    { toFun := fun t i ↦ t ⟨i, h.unop.le i.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

variable {p T}

/-- The sections of the sheaf of values at the points over `U` are the families of values at the
points of `U`. -/
theorem pointValuesPresheaf_obj (U : (Opens X)ᵒᵖ) :
    (pointValuesPresheaf p T).obj U = ModuleCat.of R ((i : {i // p i ∈ U.unop}) → T i) :=
  (rfl)

/-- Restriction of values at the points forgets the points outside the smaller open set. -/
@[simp]
theorem pointValuesPresheaf_map_apply {U V : (Opens X)ᵒᵖ} (h : U ⟶ V)
    (t : (pointValuesPresheaf p T).obj U) (i : {i // p i ∈ V.unop}) :
    ((pointValuesPresheaf p T).map h t : (i : {i // p i ∈ V.unop}) → T i) i =
      (t : (i : {i // p i ∈ U.unop}) → T i) ⟨i, h.unop.le i.property⟩ :=
  (rfl)

/-- The zero section has value zero at every point. -/
@[simp]
theorem pointValuesPresheaf_zero_apply {U : (Opens X)ᵒᵖ} (i : {i // p i ∈ U.unop}) :
    ((0 : (pointValuesPresheaf p T).obj U) : (i : {i // p i ∈ U.unop}) → T i) i = 0 :=
  (rfl)

/-- The value of a sum of sections at a point is the sum of the values. -/
@[simp]
theorem pointValuesPresheaf_add_apply {U : (Opens X)ᵒᵖ} (t t' : (pointValuesPresheaf p T).obj U)
    (i : {i // p i ∈ U.unop}) :
    ((t + t' : (pointValuesPresheaf p T).obj U) : (i : {i // p i ∈ U.unop}) → T i) i =
      (t : (i : {i // p i ∈ U.unop}) → T i) i + (t' : (i : {i // p i ∈ U.unop}) → T i) i :=
  (rfl)

/-- The value of a difference of sections at a point is the difference of the values. -/
@[simp]
theorem pointValuesPresheaf_sub_apply {U : (Opens X)ᵒᵖ} (t t' : (pointValuesPresheaf p T).obj U)
    (i : {i // p i ∈ U.unop}) :
    ((t - t' : (pointValuesPresheaf p T).obj U) : (i : {i // p i ∈ U.unop}) → T i) i =
      (t : (i : {i // p i ∈ U.unop}) → T i) i - (t' : (i : {i // p i ∈ U.unop}) → T i) i :=
  (rfl)

/-- The value of the negative of a section at a point is the negative of its value. -/
@[simp]
theorem pointValuesPresheaf_neg_apply {U : (Opens X)ᵒᵖ} (t : (pointValuesPresheaf p T).obj U)
    (i : {i // p i ∈ U.unop}) :
    ((-t : (pointValuesPresheaf p T).obj U) : (i : {i // p i ∈ U.unop}) → T i) i =
      -(t : (i : {i // p i ∈ U.unop}) → T i) i :=
  (rfl)

/-- The value of a scalar multiple of a section at a point is the scalar multiple of its
value. -/
@[simp]
theorem pointValuesPresheaf_smul_apply {U : (Opens X)ᵒᵖ} (r : R)
    (t : (pointValuesPresheaf p T).obj U) (i : {i // p i ∈ U.unop}) :
    ((r • t : (pointValuesPresheaf p T).obj U) : (i : {i // p i ∈ U.unop}) → T i) i =
      r • (t : (i : {i // p i ∈ U.unop}) → T i) i :=
  (rfl)

/-- Two sections of the sheaf of values at the points are equal when their values agree. -/
@[ext]
theorem pointValuesPresheaf_ext {U : (Opens X)ᵒᵖ} {t t' : (pointValuesPresheaf p T).obj U}
    (h : ∀ i, (t : (i : {i // p i ∈ U.unop}) → T i) i = (t' : (i : {i // p i ∈ U.unop}) → T i) i) :
    t = t' :=
  funext h

/-- **The universal property of the sheaf of values at the points.** A family of value maps
`φ i : G_{p i} ⟶ T i` on the stalks of a presheaf `G` gives the morphism
`G ⟶ pointValuesPresheaf p T` sending a section over `U` to the values of its germs at the points
`p i ∈ U`. Every morphism arises this way from a unique family
(`pointValuesPresheaf.homEquiv`). -/
def pointValuesPresheaf.lift (G : _root_.TopCat.Presheaf (ModuleCat.{u} R) X)
    (φ : ∀ i, G.stalk (p i) ⟶ T i) : G ⟶ pointValuesPresheaf p T where
  app U := ConcreteCategory.ofHom (C := ModuleCat.{u} R) (X := G.obj U)
    (Y := (pointValuesPresheaf p T).obj U) <|
    LinearMap.pi fun i ↦ (φ i).hom ∘ₗ (G.germ U.unop (p i) i.property).hom
  naturality U V h := ModuleCat.hom_ext <| LinearMap.ext fun s ↦
    pointValuesPresheaf_ext fun i ↦ by
      -- restricting a section does not change its germs at the points that remain
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, pointValuesPresheaf_map_apply]
      exact congrArg (φ i).hom (G.germ_res_apply h.unop (p i) i.property s)

/-- The value at a point of the image of a section under `pointValuesPresheaf.lift` is the value
map applied to its germ. -/
@[simp]
theorem pointValuesPresheaf.lift_app_apply (G : _root_.TopCat.Presheaf (ModuleCat.{u} R) X)
    (φ : ∀ i, G.stalk (p i) ⟶ T i) {U : (Opens X)ᵒᵖ} (s : G.obj U) (i : {i // p i ∈ U.unop}) :
    ((pointValuesPresheaf.lift G φ).app U s : (i : {i // p i ∈ U.unop}) → T i) i =
      φ i (G.germ U.unop (p i) i.property s) :=
  (rfl)

/-- Two morphisms into the sheaf of values at the points are equal when they assign the same values
to every section. -/
theorem pointValuesPresheaf.hom_ext {G : _root_.TopCat.Presheaf (ModuleCat.{u} R) X}
    {g g' : G ⟶ pointValuesPresheaf p T}
    (h : ∀ (U : (Opens X)ᵒᵖ) (s : G.obj U) (i : {i // p i ∈ U.unop}),
      (g.app U s : (i : {i // p i ∈ U.unop}) → T i) i =
        (g'.app U s : (i : {i // p i ∈ U.unop}) → T i) i) :
    g = g' :=
  NatTrans.ext <| funext fun U ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦
    pointValuesPresheaf_ext (h U s)

/-- Composing with a morphism of presheaves turns the value maps of `pointValuesPresheaf.lift`
into their composites with the induced maps on stalks. -/
@[simp]
theorem pointValuesPresheaf.comp_lift {G G' : _root_.TopCat.Presheaf (ModuleCat.{u} R) X}
    (a : G ⟶ G') (φ : ∀ i, G'.stalk (p i) ⟶ T i) :
    a ≫ pointValuesPresheaf.lift G' φ =
      pointValuesPresheaf.lift G fun i ↦ (TopCat.Presheaf.stalkFunctor _ (p i)).map a ≫ φ i :=
  pointValuesPresheaf.hom_ext fun U s i ↦ (congrArg (φ i)
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U.unop (p i) i.property a s)).symm

/-- The cocone on the sections of `G` near `p i` reading off the value at `p i` of their images
under `g`; it descends to the value map `G_{p i} ⟶ T i` of `g`. -/
private def valueCocone {G : _root_.TopCat.Presheaf (ModuleCat.{u} R) X}
    (g : G ⟶ pointValuesPresheaf p T) (i : ι) : Cocone ((OpenNhds.inclusion (p i)).op ⋙ G) where
  pt := T i
  ι :=
    { app U := g.app ((OpenNhds.inclusion (p i)).op.obj U) ≫ ModuleCat.ofHom
        (LinearMap.proj (R := R)
          (φ := fun a : {a // p a ∈ (OpenNhds.inclusion (p i)).obj U.unop} ↦ T a)
          ⟨i, U.unop.property⟩)
      naturality U V h := by
        -- restricting a section does not change its image's value at `p i`
        ext s
        exact congrArg
          (fun t : (pointValuesPresheaf p T).obj ((OpenNhds.inclusion (p i)).op.obj V) ↦
            (t : (a : {a // p a ∈ (OpenNhds.inclusion (p i)).obj V.unop}) → T a)
              ⟨i, V.unop.property⟩)
          (ConcreteCategory.congr_hom (g.naturality ((OpenNhds.inclusion (p i)).op.map h)) s) }

/-- The value map `G_{p i} ⟶ T i` of a morphism into the sheaf of values at the points. -/
private def valueMap {G : _root_.TopCat.Presheaf (ModuleCat.{u} R) X}
    (g : G ⟶ pointValuesPresheaf p T) (i : ι) : G.stalk (p i) ⟶ T i :=
  colimit.desc _ (valueCocone g i)

/-- The value map of `g` at `p i` sends the germ of a section to the value at `p i` of its
image. -/
private theorem germ_valueMap {G : _root_.TopCat.Presheaf (ModuleCat.{u} R) X}
    (g : G ⟶ pointValuesPresheaf p T) (i : ι) {U : Opens X} (hU : p i ∈ U) (s : G.obj (op U)) :
    valueMap g i (G.germ U (p i) hU s) =
      (g.app (op U) s : (a : {a // p a ∈ U}) → T a) ⟨i, hU⟩ :=
  ConcreteCategory.congr_hom (colimit.ι_desc (valueCocone g i) (op ⟨U, hU⟩)) s

/-- **The universal property of the sheaf of values at the points**, as a bijection: morphisms
`G ⟶ pointValuesPresheaf p T` correspond to families of value maps `G_{p i} ⟶ T i` on the stalks
at the points. The value map at `p i` of a morphism reads off the value at `p i` of the image of a
section, and the inverse is `pointValuesPresheaf.lift`. -/
def pointValuesPresheaf.homEquiv (G : _root_.TopCat.Presheaf (ModuleCat.{u} R) X) :
    (G ⟶ pointValuesPresheaf p T) ≃ ∀ i, G.stalk (p i) ⟶ T i where
  toFun := valueMap
  invFun := pointValuesPresheaf.lift G
  left_inv g := pointValuesPresheaf.hom_ext fun _ s i ↦ germ_valueMap g i i.property s
  right_inv _ := funext fun i ↦ G.stalk_hom_ext fun _ _ ↦
    colimit.ι_desc (valueCocone _ i) _

/-- The inverse of `pointValuesPresheaf.homEquiv` is `pointValuesPresheaf.lift`. -/
@[simp]
theorem pointValuesPresheaf.homEquiv_symm_apply (G : _root_.TopCat.Presheaf (ModuleCat.{u} R) X)
    (φ : ∀ i, G.stalk (p i) ⟶ T i) :
    (pointValuesPresheaf.homEquiv G).symm φ = pointValuesPresheaf.lift G φ :=
  (rfl)

/-- The value map at `p i` of a morphism into the sheaf of values at the points sends the germ of
a section to the value at `p i` of its image. -/
@[simp]
theorem pointValuesPresheaf.homEquiv_apply_germ {G : _root_.TopCat.Presheaf (ModuleCat.{u} R) X}
    (g : G ⟶ pointValuesPresheaf p T) (i : ι) {U : Opens X} (hU : p i ∈ U) (s : G.obj (op U)) :
    pointValuesPresheaf.homEquiv G g i (G.germ U (p i) hU s) =
      (g.app (op U) s : (a : {a // p a ∈ U}) → T a) ⟨i, hU⟩ :=
  germ_valueMap g i hU s

variable (p T)

/-- **The sheaf of values at the points is a sheaf.** A compatible family of sections over the
members of a family of opens glues: the value at a point `p i` of the union is read off any member
containing `p i`, and compatibility on the pairwise intersections makes it independent of the
member. -/
theorem isSheaf_pointValuesPresheaf : TopCat.Presheaf.IsSheaf (pointValuesPresheaf p T) := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 fun κ U sf hsf ↦ ?_
  -- the value of `sf j` at a point does not depend on the member `U j` containing it
  have hval : ∀ (i : ι) (j k : κ) (hj : p i ∈ U j) (hk : p i ∈ U k),
      (sf j : (a : {a // p a ∈ U j}) → T a) ⟨i, hj⟩ =
        (sf k : (a : {a // p a ∈ U k}) → T a) ⟨i, hk⟩ := fun i j k hj hk ↦ by
    have := congrArg (fun t : (pointValuesPresheaf p T).obj (op (U j ⊓ U k)) ↦
      (t : (a : {a // p a ∈ U j ⊓ U k}) → T a) ⟨i, hj, hk⟩) (hsf j k)
    rwa [pointValuesPresheaf_map_apply, pointValuesPresheaf_map_apply] at this
  have hmem (i : {i // p i ∈ iSup U}) : ∃ j, p i ∈ U j := Opens.mem_iSup.1 i.property
  -- the glued section reads the value at `p i` off any member containing it
  let s : (pointValuesPresheaf p T).obj (op (iSup U)) := (fun i ↦
    (sf (hmem i).choose : (a : {a // p a ∈ U (hmem i).choose}) → T a) ⟨i, (hmem i).choose_spec⟩ :
      (i : {i // p i ∈ iSup U}) → T i)
  refine ⟨s, fun j ↦ pointValuesPresheaf_ext fun i ↦ ?_, fun s' hs' ↦
    pointValuesPresheaf_ext fun i ↦ ?_⟩
  · rw [pointValuesPresheaf_map_apply]
    exact hval i _ _ _ _
  · have := congrArg (fun t : (pointValuesPresheaf p T).obj (op (U (hmem i).choose)) ↦
      (t : (a : {a // p a ∈ U (hmem i).choose}) → T a) ⟨i, (hmem i).choose_spec⟩)
      (hs' (hmem i).choose)
    rwa [pointValuesPresheaf_map_apply] at this

end TauCeti.Topology
