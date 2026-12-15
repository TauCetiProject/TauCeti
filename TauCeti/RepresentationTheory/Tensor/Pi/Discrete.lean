/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic

/-!
# Tensor products of finite families of discrete representations

The tensor product `⨂[R] i, A i` of a finite family of discrete `G`-modules with continuous
`G`-action, with `G` acting in every factor (`Representation.piTensorProduct`), is again such a
module once it is given the discrete topology. Continuity holds on a pure tensor because it
involves finitely many continuous orbit maps, and sums of pure tensors exhaust the tensor
product. The topology is the discrete one by fiat, not a topology inferred from the algebraic
tensor product. Finiteness of the index type is what makes the action continuous.

The construction is functorial in the family: a family of morphisms acts factorwise. Composing
with `TauCeti.toSmoothDiscrete` gives smooth discrete coefficients for continuous cohomology. This
is the object on which the restriction of a tensor-induced discrete module to a subgroup splits
over double cosets.

The continuity argument is the unbundled
`Representation.isLocallyConstant_piTensorProduct_apply`: if every factor is a discrete module
with continuous orbit maps, the orbit maps of the tensor product are locally constant. It also
applies to tensor powers carried by a type synonym rather than a bundled `DiscreteRep`.

## Main definitions

* `TauCeti.DiscreteRep.piTensorProduct`: the tensor product of a finite family of discrete
  representations.
* `TauCeti.DiscreteRep.piTensorProductFunctor`: the same construction as a functor on families.
* `TauCeti.DiscreteRep.piTensorProductReindex`: reindexing the factors along an equivalence, as an
  intertwining map. The two index types may live in different universes, as when a family indexed
  by double cosets is enumerated by a finite type.

## Main results

* `Representation.isLocallyConstant_piTensorProduct_apply`: the orbit maps of a finite tensor
  product of discrete modules with continuous orbit maps are locally constant.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v w x

namespace Representation

variable {R : Type*} [CommSemiring R] {G : Type*} [Monoid G] [TopologicalSpace G]
  {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ i, TopologicalSpace (M i)] [∀ i, DiscreteTopology (M i)]

/-- **A finite tensor product of discrete modules with continuous orbit maps has locally constant
orbit maps.** If `G` acts on every factor `M i` of a finite family of discrete modules with
continuous orbit maps `g ↦ ρ i g m`, then for every `z ∈ ⨂[R] i, M i` the orbit map
`g ↦ Representation.piTensorProduct ρ g z` is locally constant: on a pure tensor it factors
through the continuous map `g ↦ (ρ i g (m i))ᵢ` into the discrete space `∀ i, M i`, and sums
of pure tensors exhaust the tensor product. The conclusion needs no topology on the tensor
product, so it applies to any topology put on it, in particular the discrete one. -/
theorem isLocallyConstant_piTensorProduct_apply (ρ : ∀ i, Representation R G (M i))
    (hρ : ∀ i (m : M i), Continuous fun g : G ↦ ρ i g m) (z : ⨂[R] i, M i) :
    IsLocallyConstant fun g : G ↦ piTensorProduct ρ g z := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    have hc : IsLocallyConstant fun g : G ↦ fun i ↦ ρ i g (m i) :=
      (IsLocallyConstant.iff_continuous _).2 (continuous_pi fun i ↦ hρ i (m i))
    simp only [map_smul, piTensorProduct_apply_tprod]
    exact hc.comp fun m ↦ r • PiTensorProduct.tprod R m
  | add z z' hz hz' =>
    simp only [map_add]
    exact hz.add hz'

end Representation

namespace TauCeti.DiscreteRep

variable {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {G : Type v} [Monoid G] [TopologicalSpace G] {ι : Type x} [Finite ι]

/-- The tensor product of a finite family of discrete continuous representations. The underlying
tensor product has the discrete topology and `G` acts in every factor.

The body is exposed so that the carrier and its module and action instances can be used in
formulas on pure tensors. -/
@[expose] noncomputable def piTensorProduct (A : ι → DiscreteRep.{u, v, w} R G) :
    DiscreteRep.{u, v, max u w x} R G := by
  letI : TopologicalSpace (⨂[R] i, (A i).V) := ⊥
  letI : DiscreteTopology (⨂[R] i, (A i).V) := ⟨rfl⟩
  let ρ := Representation.piTensorProduct fun i ↦ (A i).ρ
  letI : DistribMulAction G (⨂[R] i, (A i).V) := .compHom _ ρ
  letI : SMulCommClass G R (⨂[R] i, (A i).V) := ⟨fun g r z ↦ (ρ g).map_smul r z⟩
  letI : ContinuousSMul R (⨂[R] i, (A i).V) := ⟨continuous_of_discreteTopology⟩
  letI : ContinuousSMul G (⨂[R] i, (A i).V) := by
    refine ⟨continuous_prod_of_discrete_right.mpr fun z ↦ ?_⟩
    -- The orbit map of the `compHom` action is the orbit map of `ρ`.
    change Continuous fun g : G ↦ ρ g z
    exact (Representation.isLocallyConstant_piTensorProduct_apply (fun i ↦ (A i).ρ)
      (fun i m ↦ continuous_id.smul continuous_const) z).continuous
  exact { V := ⨂[R] i, (A i).V }

/-- The underlying module of the tensor product is the tensor product of the underlying
modules. -/
@[simp] theorem piTensorProduct_V (A : ι → DiscreteRep.{u, v, w} R G) :
    (piTensorProduct A).V = ⨂[R] i, (A i).V := (rfl)

/-- The tensor product of discrete representations carries the factorwise representation: `g`
acts by the tensor product of its actions on the factors. -/
theorem piTensorProduct_ρ_apply (A : ι → DiscreteRep.{u, v, w} R G) (g : G)
    (z : ⨂[R] i, (A i).V) :
    (piTensorProduct A).ρ g z = PiTensorProduct.map (fun i ↦ (A i).ρ g) z :=
  LinearMap.congr_fun (Representation.piTensorProduct_apply _ g) z

/-- On a pure tensor, every factor is acted on in its own discrete representation. -/
@[simp] theorem piTensorProduct_ρ_apply_tprod (A : ι → DiscreteRep.{u, v, w} R G) (g : G)
    (m : ∀ i, (A i).V) :
    (piTensorProduct A).ρ g (PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R fun i ↦ g • m i :=
  Representation.piTensorProduct_apply_tprod _ g m

variable (R G ι) in
/-- The tensor product of finite families of discrete continuous representations, as a functor
on families. A family of morphisms acts factorwise. The object map is exposed so the morphism
formula can be stated without transports between the functor's objects and the named tensor
products. -/
@[expose] noncomputable def piTensorProductFunctor :
    (ι → DiscreteRep.{u, v, w} R G) ⥤ DiscreteRep.{u, v, max u w x} R G where
  obj A := piTensorProduct A
  -- The action of `piTensorProduct A` is definitionally the factorwise representation, so the
  -- tensor product of the intertwining maps is a morphism of the named objects.
  map f := Representation.IntertwiningMap.piTensorProduct f
  map_id _ := Representation.IntertwiningMap.piTensorProduct_id
  map_comp f g := Representation.IntertwiningMap.piTensorProduct_comp g f

/-- The tensor product functor has the named tensor-product object map. -/
@[simp] theorem piTensorProductFunctor_obj (A : ι → DiscreteRep.{u, v, w} R G) :
    (piTensorProductFunctor R G ι).obj A = piTensorProduct A := (rfl)

/-- The tensor product functor applies a family of morphisms factorwise. -/
@[simp] theorem piTensorProductFunctor_map {A B : ι → DiscreteRep.{u, v, w} R G}
    (f : A ⟶ B) :
    (piTensorProductFunctor R G ι).map f = Representation.IntertwiningMap.piTensorProduct f :=
  (rfl)

/-- The tensor product functor applies the underlying linear maps of a family of morphisms in
the corresponding tensor factors. -/
theorem piTensorProductFunctor_map_toLinearMap {A B : ι → DiscreteRep.{u, v, w} R G}
    (f : A ⟶ B) :
    ((piTensorProductFunctor R G ι).map f).toLinearMap =
      PiTensorProduct.map fun i ↦ (f i).toLinearMap :=
  Representation.IntertwiningMap.piTensorProduct_toLinearMap f

/-- Reindexing the tensor factors along an equivalence `e : ι ≃ κ` intertwines the tensor product
of a family of discrete representations with that of the reindexed family. It is stated as an
intertwining map, not as a morphism of `DiscreteRep`, because the index types may live in different
universes. -/
noncomputable def piTensorProductReindex {κ : Type*} [Finite κ] (A : ι → DiscreteRep.{u, v, w} R G)
    (e : ι ≃ κ) :
    (piTensorProduct A).ρ.IntertwiningMap (piTensorProduct fun k ↦ A (e.symm k)).ρ where
  toLinearMap := (PiTensorProduct.reindex R (fun i ↦ (A i).V) e).toLinearMap
  isIntertwining' g := LinearMap.ext fun z ↦
    (congrArg (PiTensorProduct.reindex R _ e) (piTensorProduct_ρ_apply A g z)).trans <|
      (PiTensorProduct.map_reindex _ e z).symm.trans (piTensorProduct_ρ_apply _ g _).symm

/-- The reindexing intertwining map is `PiTensorProduct.reindex`. -/
@[simp] theorem piTensorProductReindex_toLinearMap {κ : Type*} [Finite κ]
    (A : ι → DiscreteRep.{u, v, w} R G) (e : ι ≃ κ) :
    (piTensorProductReindex A e).toLinearMap =
      (PiTensorProduct.reindex R (fun i ↦ (A i).V) e).toLinearMap :=
  (rfl)

end TauCeti.DiscreteRep
