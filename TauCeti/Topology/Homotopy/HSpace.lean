/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Homotopy.HSpaces

/-!
# H-maps

A continuous map `f : X → Y` between H-spaces is an **H-map** (`ContinuousMap.IsHMap`) when it
respects the multiplications up to homotopy: the maps `(x, x') ↦ f (x ⋀ x')` and
`(x, x') ↦ f x ⋀ f x'` from `X × X` to `Y` are homotopic. H-maps are the maps for which
constructions that only see an H-space up to homotopy, such as the product on its homology, are
functorial.

Identities and composites of H-maps are H-maps, and a map homotopic to an H-map is an H-map. A
continuous homomorphism of topological monoids is an H-map. For a product of H-spaces, the two
projections (`ContinuousMap.isHMap_fst`, `ContinuousMap.isHMap_snd`) and the two inclusions of the
factors at the unit (`ContinuousMap.isHMap_prodMk_e`, `ContinuousMap.isHMap_e_prodMk`) are H-maps,
and so are the pairing and the product of two H-maps (`ContinuousMap.IsHMap.prodMk`,
`ContinuousMap.IsHMap.prodMap`).

For constructions on the category `TopCat`, `TauCeti.HSpace.hmulHom` is the multiplication of an
H-space `X` as a morphism `X ⊗ X ⟶ X` of the cartesian monoidal structure, and
`TauCeti.HSpace.homotopic_hmulHom` is the homotopy of an H-map in terms of it. The homotopies that
make the unit of `X` a two-sided unit are `TauCeti.HSpace.homotopic_lift_id_const_hmulHom` and
`TauCeti.HSpace.homotopic_lift_const_id_hmulHom`. In a product `X × Y` of H-spaces the map
`(x, y) ↦ (x, e) ⋀ (e, y)` is homotopic to the identity
(`TauCeti.HSpace.homotopic_tensorHom_hmulHom_prod`).

No condition is imposed on the units: an H-map need not send the unit to the unit.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.C.
-/

public section

open scoped HSpaces

namespace ContinuousMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [HSpace X] [HSpace Y] [HSpace Z]

/-- A continuous map `f` between H-spaces is an **H-map** if `(x, x') ↦ f (x ⋀ x')` and
`(x, x') ↦ f x ⋀ f x'` are homotopic. -/
def IsHMap (f : C(X, Y)) : Prop :=
  (f.comp HSpace.hmul).Homotopic (HSpace.hmul.comp (f.prodMap f))

/-- The defining homotopy of an H-map. -/
theorem isHMap_iff {f : C(X, Y)} :
    f.IsHMap ↔ (f.comp HSpace.hmul).Homotopic (HSpace.hmul.comp (f.prodMap f)) :=
  Iff.rfl

/-- A map that strictly respects the multiplications is an H-map. -/
theorem IsHMap.of_map_hmul {f : C(X, Y)} (hf : ∀ x x' : X, f (x ⋀ x') = f x ⋀ f x') :
    f.IsHMap :=
  isHMap_iff.2 <| (ContinuousMap.ext fun x ↦ hf x.1 x.2 :
    f.comp HSpace.hmul = HSpace.hmul.comp (f.prodMap f)) ▸ .refl _

variable (X) in
/-- The identity is an H-map. -/
@[simp]
theorem isHMap_id : (ContinuousMap.id X).IsHMap :=
  .of_map_hmul fun _ _ ↦ rfl

/-- Composites of H-maps are H-maps. -/
theorem IsHMap.comp {g : C(Y, Z)} {f : C(X, Y)} (hg : g.IsHMap) (hf : f.IsHMap) :
    (g.comp f).IsHMap :=
  -- composition of continuous maps is associative, and `(g ∘ f) × (g ∘ f) = (g × g) ∘ (f × f)`, by
  -- definition
  (Homotopic.comp (.refl g) hf).trans (Homotopic.comp hg (.refl (f.prodMap f)))

/-- A map homotopic to an H-map is an H-map. -/
theorem IsHMap.of_homotopic {f g : C(X, Y)} (hf : f.IsHMap) (h : f.Homotopic g) : g.IsHMap :=
  ((Homotopic.comp h.symm (.refl _)).trans hf).trans (Homotopic.comp (.refl _) (h.prodMap h))

variable (X Y) in
/-- The first projection of a product of H-spaces is an H-map. -/
@[simp]
theorem isHMap_fst : (ContinuousMap.fst : C(X × Y, X)).IsHMap :=
  .of_map_hmul fun _ _ ↦ rfl

variable (X Y) in
/-- The second projection of a product of H-spaces is an H-map. -/
@[simp]
theorem isHMap_snd : (ContinuousMap.snd : C(X × Y, Y)).IsHMap :=
  .of_map_hmul fun _ _ ↦ rfl

variable (X Y) in
/-- The inclusion `x ↦ (x, e)` of the first factor of a product of H-spaces is an H-map. -/
theorem isHMap_prodMk_e :
    ((ContinuousMap.id X).prodMk (ContinuousMap.const X (HSpace.e : Y))).IsHMap :=
  .of_map_hmul fun _ _ ↦ Prod.ext rfl HSpace.hmul_e_e.symm

variable (X Y) in
/-- The inclusion `y ↦ (e, y)` of the second factor of a product of H-spaces is an H-map. -/
theorem isHMap_e_prodMk :
    ((ContinuousMap.const Y (HSpace.e : X)).prodMk (ContinuousMap.id Y)).IsHMap :=
  .of_map_hmul fun _ _ ↦ Prod.ext HSpace.hmul_e_e.symm rfl

/-- The pairing `z ↦ (f z, g z)` of two H-maps is an H-map. -/
theorem IsHMap.prodMk {f : C(Z, X)} {g : C(Z, Y)} (hf : f.IsHMap) (hg : g.IsHMap) :
    (f.prodMk g).IsHMap :=
  -- the multiplication of `X × Y` is by definition componentwise, so both composites in the
  -- statement are by definition pairings of the composites for `f` and `g`
  isHMap_iff.2 ((isHMap_iff.1 hf).prodMk (isHMap_iff.1 hg))

/-- The product `(x, y) ↦ (f x, g y)` of two H-maps is an H-map. -/
theorem IsHMap.prodMap {W : Type*} [TopologicalSpace W] [HSpace W] {f : C(X, Z)} {g : C(Y, W)}
    (hf : f.IsHMap) (hg : g.IsHMap) : (f.prodMap g).IsHMap :=
  -- `f × g` is by definition the pairing of `f ∘ fst` and `g ∘ snd`
  (hf.comp (isHMap_fst X Y)).prodMk (hg.comp (isHMap_snd X Y))

end ContinuousMap

/-- A continuous homomorphism of topological monoids is an H-map, for the H-space structures given
by the multiplications. For topological groups these are the instances
`IsTopologicalGroup.hSpace`. -/
@[to_additive /-- A continuous homomorphism of additive topological monoids is an H-map, for the
H-space structures given by the additions. For additive topological groups these are the instances
`IsTopologicalAddGroup.hSpace`. -/]
theorem ContinuousMonoidHom.isHMap {M N : Type*} [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    [Monoid N] [TopologicalSpace N] [ContinuousMul N] (φ : M →ₜ* N) :
    letI := IsTopologicalGroup.toHSpace M
    letI := IsTopologicalGroup.toHSpace N
    φ.toContinuousMap.IsHMap :=
  letI := IsTopologicalGroup.toHSpace M
  letI := IsTopologicalGroup.toHSpace N
  -- Mathlib defines the multiplications of these H-spaces as `(x, y) ↦ x * y`
  .of_map_hmul (map_mul φ)

namespace TauCeti.HSpace

open CategoryTheory MonoidalCategory

universe w

/-- The multiplication of an H-space as a morphism `X ⊗ X ⟶ X` for the cartesian monoidal structure
of `TopCat`. -/
def hmulHom (X : Type w) [TopologicalSpace X] [HSpace X] :
    TopCat.of X ⊗ TopCat.of X ⟶ TopCat.of X :=
  TopCat.ofHom HSpace.hmul

@[simp]
lemma hmulHom_apply {X : Type w} [TopologicalSpace X] [HSpace X] (x : X × X) :
    hmulHom X x = HSpace.hmul x :=
  (rfl)

/-- The two maps `X × X → Y` that an H-map `f : X → Y` relates by a homotopy, written as composites
with the multiplications `TauCeti.HSpace.hmulHom`. -/
theorem homotopic_hmulHom {X Y : Type w} [TopologicalSpace X] [HSpace X] [TopologicalSpace Y]
    [HSpace Y] {f : C(X, Y)} (hf : f.IsHMap) :
    (hmulHom X ≫ TopCat.ofHom f).hom.Homotopic
      ((TopCat.ofHom f ⊗ₘ TopCat.ofHom f) ≫ hmulHom Y).hom := by
  have hX : (hmulHom X ≫ TopCat.ofHom f).hom = f.comp HSpace.hmul :=
    ContinuousMap.ext fun x ↦ congrArg f (hmulHom_apply x)
  have hY : ((TopCat.ofHom f ⊗ₘ TopCat.ofHom f) ≫ hmulHom Y).hom =
      HSpace.hmul.comp (f.prodMap f) :=
    ContinuousMap.ext fun x ↦ (congrArg (hmulHom Y) (TopCat.tensor_apply _ _ x)).trans
      (hmulHom_apply (f x.1, f x.2))
  rw [hX, hY]
  exact ContinuousMap.isHMap_iff.1 hf

variable (X : Type w) [TopologicalSpace X] [HSpace X]

/-- Multiplication by the unit on the right, `x ↦ x ⋀ e`, is homotopic to the identity. -/
theorem homotopic_lift_id_const_hmulHom :
    (CartesianMonoidalCategory.lift (𝟙 (TopCat.of X)) (TopCat.ofHom (.const X HSpace.e)) ≫
      hmulHom X).hom.Homotopic (.id X) := by
  have h : (CartesianMonoidalCategory.lift (𝟙 (TopCat.of X)) (TopCat.ofHom (.const X HSpace.e)) ≫
      hmulHom X).hom = HSpace.hmul.comp ((ContinuousMap.id X).prodMk (.const X HSpace.e)) :=
    ContinuousMap.ext fun x ↦ hmulHom_apply (x, HSpace.e)
  exact h ▸ ⟨HSpace.hmulE.toHomotopy⟩

/-- Multiplication by the unit on the left, `x ↦ e ⋀ x`, is homotopic to the identity. -/
theorem homotopic_lift_const_id_hmulHom :
    (CartesianMonoidalCategory.lift (TopCat.ofHom (.const X HSpace.e)) (𝟙 (TopCat.of X)) ≫
      hmulHom X).hom.Homotopic (.id X) := by
  have h : (CartesianMonoidalCategory.lift (TopCat.ofHom (.const X HSpace.e)) (𝟙 (TopCat.of X)) ≫
      hmulHom X).hom = HSpace.hmul.comp ((ContinuousMap.const X HSpace.e).prodMk (.id X)) :=
    ContinuousMap.ext fun x ↦ hmulHom_apply (HSpace.e, x)
  exact h ▸ ⟨HSpace.eHmul.toHomotopy⟩

/-- In the product `X × Y` of two H-spaces, the map `(x, y) ↦ (x, e) ⋀ (e, y)` is homotopic to the
identity: it is the product of the multiplications by the units of `X` and `Y`. -/
theorem homotopic_tensorHom_hmulHom_prod (Y : Type w) [TopologicalSpace Y] [HSpace Y] :
    ((TopCat.ofHom ((ContinuousMap.id X).prodMk (.const X (HSpace.e : Y))) ⊗ₘ
      TopCat.ofHom ((ContinuousMap.const Y (HSpace.e : X)).prodMk (.id Y))) ≫
        hmulHom (X × Y)).hom.Homotopic (.id (X × Y)) := by
  have h : ((TopCat.ofHom ((ContinuousMap.id X).prodMk (.const X (HSpace.e : Y))) ⊗ₘ
      TopCat.ofHom ((ContinuousMap.const Y (HSpace.e : X)).prodMk (.id Y))) ≫
        hmulHom (X × Y)).hom =
      (HSpace.hmul.comp ((ContinuousMap.id X).prodMk (.const X HSpace.e))).prodMap
        (HSpace.hmul.comp ((ContinuousMap.const Y HSpace.e).prodMk (.id Y))) :=
    -- the multiplication of `X × Y` is by definition componentwise
    ContinuousMap.ext fun x ↦ (congrArg (hmulHom (X × Y)) (TopCat.tensor_apply _ _ x)).trans
      (hmulHom_apply ((x.1, HSpace.e), (HSpace.e, x.2)))
  exact h ▸ ContinuousMap.Homotopic.prodMap ⟨HSpace.hmulE.toHomotopy⟩ ⟨HSpace.eHmul.toHomotopy⟩

end TauCeti.HSpace
