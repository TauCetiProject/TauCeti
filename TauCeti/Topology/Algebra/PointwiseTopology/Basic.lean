/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.Topology.Algebra.Group.ConjAct
import Mathlib.GroupTheory.Congruence.Basic
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# The topology of pointwise convergence on monoid homomorphisms

For monoids `M` and `N` with `N` topological, the set `M →* N` of monoid homomorphisms carries the
topology of pointwise convergence, induced from the product topology on `M → N`. For a finitely
generated group `Γ` and a topological group `H`, the space `Γ →* H` with this topology is the
space of representations of `Γ` in `H` on which `H` acts by conjugation, and whose quotient by that
action is the starting point of character varieties.

The topology is a scoped instance, `TauCeti.PointwiseTopology.topology`, available after
`open scoped TauCeti.PointwiseTopology`. The same topology on additive homomorphisms `M →+ N` is
the scoped instance `TauCeti.PointwiseTopology.addTopology`, with the additive forms
`TauCeti.PointwiseTopology.isEmbedding_coeFn_addMonoidHom`,
`TauCeti.PointwiseTopology.continuous_eval_addMonoidHom`,
`TauCeti.PointwiseTopology.continuous_iff_addMonoidHom` and
`TauCeti.PointwiseTopology.isClosedEmbedding_coeFn_addMonoidHom` of the basic results below.

A generating family `s : S → Γ` of a group identifies `Γ →* H` with a subspace of `H^S` by
evaluation (`TauCeti.PointwiseTopology.isEmbedding_eval_generators`), a closed subspace when `H` is
Hausdorff (`TauCeti.PointwiseTopology.isClosedEmbedding_eval_generators`). In particular a
homomorphism-valued map is continuous as soon as its values at the generators are
(`TauCeti.PointwiseTopology.continuous_iff_of_closure_eq_top`). For a free group the evaluation at
a basis is a homeomorphism (`FreeGroupBasis.liftHomeomorph`), and likewise for a free monoid
(`FreeMonoid.liftHomeomorph`). These results come from the
behaviour of precomposition: precomposition with a surjective homomorphism is an embedding, closed
when the source monoids are groups and the target is T1
(`MonoidHom.isClosedEmbedding_precomp_of_surjective`), or when the target is Hausdorff
(`MonoidHom.isClosedEmbedding_precomp_of_surjective_of_t2Space`). These precomposition
lemmas, and the layout of the induced topology with its `T2Space` and `CompactSpace` instances,
adapt `CommRingCat.HomTopology.isEmbedding_precomp_of_surjective` and
`CommRingCat.HomTopology.isClosedEmbedding_precomp_of_surjective` in
`Mathlib/Algebra/Category/Ring/Topology.lean` (Andrew Yang and Christian Merten) from ring
homomorphisms to monoid homomorphisms.

The conjugation action of `H` on `M →* H` is jointly continuous
(`TauCeti.PointwiseTopology.continuous_conjAct_smul`), and proper when `H` is compact and Hausdorff
(`TauCeti.PointwiseTopology.instProperSMulConjAct`). Automorphisms of `M` act by homeomorphisms.

## Main definitions

* `TauCeti.PointwiseTopology.topology`: the topology of pointwise convergence on `M →* N`, and
  `TauCeti.PointwiseTopology.addTopology` on `M →+ N`.
* `MulEquiv.monoidHomCongrLeftHomeomorph`: precomposition with an isomorphism, as a
  homeomorphism.
* `ContinuousMulEquiv.monoidHomCongrRightHomeomorph`: postcomposition with an isomorphism of
  topological monoids, as a homeomorphism.
* `FreeGroupBasis.liftHomeomorph`: for a free group with basis indexed by `ι`, the homeomorphism
  `(ι → H) ≃ₜ (G →* H)`.
* `FreeMonoid.liftHomeomorph`: the homeomorphism `(α → N) ≃ₜ (FreeMonoid α →* N)`.

## Main results

* `TauCeti.PointwiseTopology.isClosedEmbedding_coeFn`: for Hausdorff `N`, the homomorphisms form a
  closed subspace of `M → N`.
* `MonoidHom.isEmbedding_precomp_of_surjective`,
  `MonoidHom.isClosedEmbedding_precomp_of_surjective` and
  `MonoidHom.isClosedEmbedding_precomp_of_surjective_of_t2Space`: precomposition with a surjection.
* `TauCeti.PointwiseTopology.isEmbedding_eval_generators` and
  `TauCeti.PointwiseTopology.isClosedEmbedding_eval_generators`: evaluation at a generating family
  of a group; `TauCeti.PointwiseTopology.isEmbedding_eval_monoid_generators` and
  `TauCeti.PointwiseTopology.isClosedEmbedding_eval_monoid_generators` are the forms for monoids.
* `TauCeti.PointwiseTopology.instLocallyCompactSpace` and
  `TauCeti.PointwiseTopology.instDiscreteTopology`: for a finitely generated monoid `M`, the space
  `M →* N` is locally compact when `N` is locally compact and Hausdorff, and discrete when `N` is.
* `TauCeti.PointwiseTopology.continuous_conjAct_smul`: continuity of conjugation.
* `TauCeti.PointwiseTopology.instProperSMulConjAct`: conjugation by a compact Hausdorff group is a
  proper action.
* `TauCeti.PointwiseTopology.instT2SpaceConjugacyClass`: for a compact Hausdorff group `H`, the
  space `(M →* H) / H` of conjugacy classes of homomorphisms is Hausdorff.

## References

* A. S. Sikora, *Character varieties*, Trans. Amer. Math. Soc. 364 (2012), 5173–5208, §5
  (the space `Hom(Γ, G)` and its embedding in `G^m` given by `m` generators of `Γ`).
-/

public section

open Topology

namespace TauCeti.PointwiseTopology

section MulOneClass

variable {M N : Type*} [MulOneClass M] [MulOneClass N] [TopologicalSpace N]

/-- The topology of pointwise convergence on the monoid homomorphisms `M →* N`: the coarsest
topology for which every evaluation `ρ ↦ ρ x` is continuous, induced from the product topology on
`M → N`. It is a scoped instance in the namespace `TauCeti.PointwiseTopology`. -/
@[expose, implicit_reducible, to_additive addTopology
/-- The topology of pointwise convergence on the additive homomorphisms `M →+ N`: the coarsest
topology for which every evaluation `ρ ↦ ρ x` is continuous, induced from the product topology on
`M → N`. It is a scoped instance in the namespace `TauCeti.PointwiseTopology`. -/]
def topology : TopologicalSpace (M →* N) :=
  .induced (fun ρ ↦ ⇑ρ) Pi.topologicalSpace

attribute [implicit_reducible] addTopology
attribute [scoped instance] topology addTopology

/-- The topology of pointwise convergence is the topology induced from the product topology. -/
@[to_additive addTopology_eq_induced]
theorem topology_eq_induced :
    (topology : TopologicalSpace (M →* N)) = .induced (fun ρ ↦ ⇑ρ) Pi.topologicalSpace :=
  (rfl)

/-- Forgetting that a homomorphism is multiplicative embeds `M →* N` in `M → N`. -/
@[to_additive isEmbedding_coeFn_addMonoidHom
/-- Forgetting that a homomorphism is additive embeds `M →+ N` in `M → N`. -/]
theorem isEmbedding_coeFn : IsEmbedding fun ρ : M →* N ↦ (ρ : M → N) :=
  ⟨⟨topology_eq_induced⟩, DFunLike.coe_injective⟩

/-- Evaluation at an element is continuous. -/
@[to_additive (attr := continuity, fun_prop) continuous_eval_addMonoidHom]
theorem continuous_eval (x : M) : Continuous fun ρ : M →* N ↦ ρ x :=
  (continuous_apply x).comp isEmbedding_coeFn.continuous

/-- A map into `M →* N` is continuous exactly when its composite with every evaluation is. -/
@[to_additive continuous_iff_addMonoidHom
/-- A map into `M →+ N` is continuous exactly when its composite with every evaluation is. -/]
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → M →* N} :
    Continuous f ↔ ∀ x, Continuous fun y ↦ f y x :=
  isEmbedding_coeFn.isInducing.continuous_iff.trans continuous_pi_iff

@[to_additive instT2SpaceAddMonoidHom]
instance instT2Space [T2Space N] : T2Space (M →* N) :=
  isEmbedding_coeFn.t2Space

/-- For a Hausdorff target with continuous multiplication, the homomorphisms form a closed
subspace of `M → N`. -/
@[to_additive isClosedEmbedding_coeFn_addMonoidHom
/-- For a Hausdorff target with continuous addition, the homomorphisms form a closed subspace of
`M → N`. -/]
theorem isClosedEmbedding_coeFn [ContinuousMul N] [T2Space N] :
    IsClosedEmbedding fun ρ : M →* N ↦ (ρ : M → N) :=
  ⟨isEmbedding_coeFn, MonoidHom.isClosed_range_coe M N⟩

@[to_additive instCompactSpaceAddMonoidHom]
instance instCompactSpace [ContinuousMul N] [T2Space N] [CompactSpace N] :
    CompactSpace (M →* N) :=
  isClosedEmbedding_coeFn.compactSpace

end MulOneClass

end TauCeti.PointwiseTopology

open scoped TauCeti.PointwiseTopology

/-- A word in a free group depends continuously on the values assigned to the generators. -/
@[continuity, fun_prop]
theorem FreeGroup.continuous_lift_apply {α H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (w : FreeGroup α) : Continuous fun f : α → H ↦ FreeGroup.lift f w := by
  induction w with
  | one => simpa using continuous_const
  | of x => simpa using continuous_apply x
  | inv_of x hx => simpa using hx.inv
  | mul x y hx hy =>
    simp only [_root_.map_mul]
    exact hx.mul hy

/-- A word in a free monoid depends continuously on the values assigned to the generators. -/
@[continuity, fun_prop]
theorem FreeMonoid.continuous_lift_apply {α N : Type*} [Monoid N] [TopologicalSpace N]
    [ContinuousMul N] (w : FreeMonoid α) : Continuous fun f : α → N ↦ FreeMonoid.lift f w := by
  simp only [FreeMonoid.lift_apply]
  fun_prop

namespace MonoidHom

variable {M M' N P : Type*} [MulOneClass M] [MulOneClass M'] [MulOneClass N] [MulOneClass P]
  [TopologicalSpace N] [TopologicalSpace P]

/-- Postcomposition with a continuous homomorphism is continuous. -/
@[continuity, fun_prop]
theorem continuous_postcomp (β : N →* P) (hβ : Continuous β) :
    Continuous fun ρ : M →* N ↦ β.comp ρ :=
  TauCeti.PointwiseTopology.continuous_iff.2 fun x ↦
    hβ.comp (TauCeti.PointwiseTopology.continuous_eval x)

/-- Precomposition with a homomorphism is continuous. -/
@[continuity, fun_prop]
theorem continuous_precomp (α : M' →* M) : Continuous fun ρ : M →* N ↦ ρ.comp α :=
  TauCeti.PointwiseTopology.continuous_iff.2 fun x ↦ TauCeti.PointwiseTopology.continuous_eval (α x)

/-- Precomposition with a surjective homomorphism is an embedding: a homomorphism `ρ` is
determined by `ρ ∘ α`, and each value of `ρ` is a value of `ρ ∘ α`. -/
theorem isEmbedding_precomp_of_surjective {α : M' →* M} (hα : Function.Surjective α) :
    IsEmbedding fun ρ : M →* N ↦ ρ.comp α := by
  refine ⟨.of_comp (continuous_precomp α)
    ((continuous_pi fun x ↦ continuous_apply (Function.surjInv hα x)).comp
      TauCeti.PointwiseTopology.isEmbedding_coeFn.continuous) ?_, fun _ _ h ↦ (cancel_right hα).1 h⟩
  convert TauCeti.PointwiseTopology.isEmbedding_coeFn.isInducing using 1
  ext ρ x
  simp [Function.surjInv_eq hα x]

/-- For groups `Γ`, `Γ'` and a T1 target monoid, precomposition with a surjective
homomorphism `α : Γ' →* Γ` is a closed embedding: its image consists of the homomorphisms that are
trivial on the kernel of `α`. -/
theorem isClosedEmbedding_precomp_of_surjective {Γ Γ' N : Type*} [Group Γ] [Group Γ'] [Monoid N]
    [TopologicalSpace N] [T1Space N] {α : Γ' →* Γ} (hα : Function.Surjective α) :
    IsClosedEmbedding fun ρ : Γ →* N ↦ ρ.comp α := by
  refine ⟨isEmbedding_precomp_of_surjective hα, ?_⟩
  have hrange : Set.range (fun ρ : Γ →* N ↦ ρ.comp α) = ⋂ w ∈ α.ker, {ρ' | ρ' w = 1} := by
    ext ρ'
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨ρ, rfl⟩ w hw
      simp [(mem_ker).1 hw]
    -- The values of `ρ'` are units, and `ρ'` factors through `α` as a homomorphism to `Nˣ`.
    · let ψ := α.liftOfSurjective hα ⟨ρ'.toHomUnits, fun w hw ↦ mem_ker.2 (Units.ext (h w hw))⟩
      exact ⟨(Units.coeHom N).comp ψ, ext fun w ↦ by simp [ψ]⟩
  rw [hrange]
  exact isClosed_biInter fun w _ ↦
    isClosed_singleton.preimage (TauCeti.PointwiseTopology.continuous_eval w)

/-- For a Hausdorff target, precomposition with a surjective homomorphism `α : M' →* M` of monoids
is a closed embedding: its image consists of the homomorphisms that identify any two elements
identified by `α`. For groups and a T1 target, see
`MonoidHom.isClosedEmbedding_precomp_of_surjective`. -/
theorem isClosedEmbedding_precomp_of_surjective_of_t2Space [T2Space N] {α : M' →* M}
    (hα : Function.Surjective α) : IsClosedEmbedding fun ρ : M →* N ↦ ρ.comp α := by
  refine ⟨isEmbedding_precomp_of_surjective hα, ?_⟩
  have hrange : Set.range (fun ρ : M →* N ↦ ρ.comp α) =
      ⋂ (v : M') (w : M') (_ : α v = α w), {ρ' | ρ' v = ρ' w} := by
    ext ρ'
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨ρ, rfl⟩ v w hvw
      simp only [comp_apply, hvw]
    -- The homomorphism `ρ'` factors through the quotient of `M'` by the kernel of `α`.
    · let e := Con.quotientKerEquivOfSurjective α hα
      have hker : Con.ker α ≤ Con.ker ρ' :=
        Con.le_def.2 fun hvw ↦ (Con.ker_rel _).2 (h _ _ ((Con.ker_rel _).1 hvw))
      refine ⟨(Con.lift _ _ hker).comp e.symm.toMonoidHom, ext fun w ↦ ?_⟩
      have hw : e.symm (α w) = (w : (Con.ker α).Quotient) :=
        e.symm_apply_eq.2 (by simp [e, Con.quotientKerEquivOfSurjective])
      simp [hw]
  rw [hrange]
  exact isClosed_iInter fun v ↦ isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦
    isClosed_eq (TauCeti.PointwiseTopology.continuous_eval v)
      (TauCeti.PointwiseTopology.continuous_eval w)

end MonoidHom

namespace MulEquiv

variable {M M' N : Type*} [MulOneClass M] [MulOneClass M'] [Monoid N] [TopologicalSpace N]

/-- Precomposition with the inverse of an isomorphism `e : M ≃* M'` is a homeomorphism
`(M →* N) ≃ₜ (M' →* N)` for the topologies of pointwise convergence. -/
def monoidHomCongrLeftHomeomorph (e : M ≃* M') : (M →* N) ≃ₜ (M' →* N) where
  toEquiv := e.monoidHomCongrLeftEquiv
  continuous_toFun := MonoidHom.continuous_precomp e.symm.toMonoidHom
  continuous_invFun := MonoidHom.continuous_precomp e.toMonoidHom

@[simp]
theorem monoidHomCongrLeftHomeomorph_apply (e : M ≃* M') (ρ : M →* N) :
    e.monoidHomCongrLeftHomeomorph ρ = ρ.comp e.symm.toMonoidHom :=
  (rfl)

@[simp]
theorem monoidHomCongrLeftHomeomorph_symm_apply (e : M ≃* M') (ρ : M' →* N) :
    e.monoidHomCongrLeftHomeomorph.symm ρ = ρ.comp e.toMonoidHom :=
  (rfl)

end MulEquiv

namespace ContinuousMulEquiv

variable {M N P : Type*} [MulOneClass M] [Monoid N] [Monoid P] [TopologicalSpace N]
  [TopologicalSpace P]

/-- Postcomposition with an isomorphism `e : N ≃ₜ* P` of topological monoids is a homeomorphism
`(M →* N) ≃ₜ (M →* P)` for the topologies of pointwise convergence. -/
def monoidHomCongrRightHomeomorph (e : N ≃ₜ* P) : (M →* N) ≃ₜ (M →* P) where
  toEquiv := e.toMulEquiv.monoidHomCongrRightEquiv
  continuous_toFun := MonoidHom.continuous_postcomp e.toMulEquiv.toMonoidHom e.continuous
  continuous_invFun :=
    MonoidHom.continuous_postcomp e.toMulEquiv.symm.toMonoidHom e.symm.continuous

@[simp]
theorem monoidHomCongrRightHomeomorph_apply_apply (e : N ≃ₜ* P) (ρ : M →* N) (x : M) :
    e.monoidHomCongrRightHomeomorph ρ x = e (ρ x) :=
  (rfl)

@[simp]
theorem monoidHomCongrRightHomeomorph_symm_apply_apply (e : N ≃ₜ* P) (ρ : M →* P) (x : M) :
    e.monoidHomCongrRightHomeomorph.symm ρ x = e.symm (ρ x) :=
  (rfl)

end ContinuousMulEquiv

namespace FreeGroupBasis

variable {ι G H : Type*} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- For a free group `G` with basis `b` indexed by `ι`, the bijection `b.lift` between families
`ι → H` and homomorphisms `G →* H` is a homeomorphism for the product topology and the topology of
pointwise convergence. -/
def liftHomeomorph (b : FreeGroupBasis ι G) : (ι → H) ≃ₜ (G →* H) where
  toEquiv := b.lift
  continuous_toFun := TauCeti.PointwiseTopology.continuous_iff.2 fun x ↦ by
    simpa using FreeGroup.continuous_lift_apply (b.repr x)
  continuous_invFun := continuous_pi fun i ↦ TauCeti.PointwiseTopology.continuous_eval (b i)

@[simp]
theorem liftHomeomorph_apply (b : FreeGroupBasis ι G) (f : ι → H) :
    b.liftHomeomorph f = b.lift f :=
  (rfl)

@[simp]
theorem liftHomeomorph_symm_apply (b : FreeGroupBasis ι G) (ρ : G →* H) (i : ι) :
    b.liftHomeomorph.symm ρ i = ρ (b i) :=
  (rfl)

end FreeGroupBasis

namespace FreeMonoid

variable {α N : Type*} [Monoid N] [TopologicalSpace N] [ContinuousMul N]

/-- The bijection `FreeMonoid.lift` between families `α → N` and homomorphisms
`FreeMonoid α →* N` is a homeomorphism for the product topology and the topology of pointwise
convergence. -/
def liftHomeomorph : (α → N) ≃ₜ (FreeMonoid α →* N) where
  toEquiv := lift
  continuous_toFun := TauCeti.PointwiseTopology.continuous_iff.2 continuous_lift_apply
  continuous_invFun := continuous_pi fun a ↦ TauCeti.PointwiseTopology.continuous_eval (of a)

@[simp]
theorem liftHomeomorph_apply (f : α → N) : liftHomeomorph f = lift f :=
  (rfl)

@[simp]
theorem liftHomeomorph_symm_apply (ρ : FreeMonoid α →* N) (a : α) :
    liftHomeomorph.symm ρ a = ρ (of a) :=
  (rfl)

end FreeMonoid

namespace TauCeti.PointwiseTopology

section Generators

variable {Γ H S : Type*} [Group Γ] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {s : S → Γ}

/-- **Evaluation at generators is an embedding.** For a family `s : S → Γ` generating the group
`Γ`, the map `ρ ↦ ρ ∘ s` embeds `Γ →* H` in the product `S → H`. -/
theorem isEmbedding_eval_generators (hs : Subgroup.closure (Set.range s) = ⊤) :
    IsEmbedding fun ρ : Γ →* H ↦ ρ ∘ s := by
  have hsurj := FreeGroup.lift_surjective_iff_closure_range_eq_top.2 hs
  convert (FreeGroupBasis.ofFreeGroup S).liftHomeomorph.symm.isEmbedding.comp
    (MonoidHom.isEmbedding_precomp_of_surjective (N := H) hsurj) using 1
  ext ρ i
  simp [FreeGroupBasis.ofFreeGroup_apply]

/-- **Evaluation at generators is a closed embedding.** For a family `s : S → Γ` generating the
group `Γ` and a Hausdorff topological group `H`, the map `ρ ↦ ρ ∘ s` identifies `Γ →* H` with a
closed subspace of `S → H`. -/
theorem isClosedEmbedding_eval_generators [T2Space H] (hs : Subgroup.closure (Set.range s) = ⊤) :
    IsClosedEmbedding fun ρ : Γ →* H ↦ ρ ∘ s := by
  have hsurj := FreeGroup.lift_surjective_iff_closure_range_eq_top.2 hs
  convert (FreeGroupBasis.ofFreeGroup S).liftHomeomorph.symm.isClosedEmbedding.comp
    (MonoidHom.isClosedEmbedding_precomp_of_surjective (N := H) hsurj) using 1
  ext ρ i
  simp [FreeGroupBasis.ofFreeGroup_apply]

/-- A map into `Γ →* H` is continuous exactly when its values at a generating family of `Γ` depend
continuously on the argument. -/
theorem continuous_iff_of_closure_eq_top (hs : Subgroup.closure (Set.range s) = ⊤)
    {X : Type*} [TopologicalSpace X] {f : X → Γ →* H} :
    Continuous f ↔ ∀ i, Continuous fun y ↦ f y (s i) :=
  (isEmbedding_eval_generators hs).isInducing.continuous_iff.trans continuous_pi_iff

end Generators

section MonoidGenerators

variable {M N S : Type*} [Monoid M] [Monoid N] [TopologicalSpace N] [ContinuousMul N] {s : S → M}

/-- **Evaluation at monoid generators is an embedding.** For a family `s : S → M` generating the
monoid `M`, the map `ρ ↦ ρ ∘ s` embeds `M →* N` in the product `S → N`. For a family that generates
a group only as a group, see `TauCeti.PointwiseTopology.isEmbedding_eval_generators`. -/
theorem isEmbedding_eval_monoid_generators (hs : Submonoid.closure (Set.range s) = ⊤) :
    IsEmbedding fun ρ : M →* N ↦ ρ ∘ s := by
  have hsurj : Function.Surjective (FreeMonoid.lift s) := by
    rw [← MonoidHom.mrange_eq_top, FreeMonoid.mrange_lift, hs]
  exact FreeMonoid.liftHomeomorph.symm.isEmbedding.comp
    (MonoidHom.isEmbedding_precomp_of_surjective (N := N) hsurj)

/-- **Evaluation at monoid generators is a closed embedding.** For a family `s : S → M` generating
the monoid `M` and a Hausdorff topological monoid `N`, the map `ρ ↦ ρ ∘ s` identifies `M →* N` with
a closed subspace of `S → N`: the families that satisfy every relation between words in `s`. For a
family that generates a group only as a group, see
`TauCeti.PointwiseTopology.isClosedEmbedding_eval_generators`. -/
theorem isClosedEmbedding_eval_monoid_generators [T2Space N]
    (hs : Submonoid.closure (Set.range s) = ⊤) :
    IsClosedEmbedding fun ρ : M →* N ↦ ρ ∘ s := by
  have hsurj : Function.Surjective (FreeMonoid.lift s) := by
    rw [← MonoidHom.mrange_eq_top, FreeMonoid.mrange_lift, hs]
  exact FreeMonoid.liftHomeomorph.symm.isClosedEmbedding.comp
    (MonoidHom.isClosedEmbedding_precomp_of_surjective_of_t2Space (N := N) hsurj)

/-- **Homomorphisms of a finitely generated monoid into a locally compact monoid form a locally
compact space.** For a finite generating set `S` of `M` and a locally compact Hausdorff topological
monoid `N`, the space `M →* N` is a closed subspace of the locally compact space `N^S`. In
particular this applies to a finitely generated group and a locally compact Hausdorff group. -/
instance instLocallyCompactSpace [Monoid.FG M] [T2Space N] [LocallyCompactSpace N] :
    LocallyCompactSpace (M →* N) := by
  obtain ⟨S, hS, hfin⟩ := Monoid.fg_iff.1 ‹Monoid.FG M›
  have := hfin.to_subtype
  exact (isClosedEmbedding_eval_monoid_generators (N := N) (s := ((↑) : S → M))
    (by rwa [Subtype.range_coe])).locallyCompactSpace

omit [ContinuousMul N] in
/-- **Homomorphisms of a finitely generated monoid into a discrete monoid form a discrete space.**
For a finite generating set `S` of `M`, the space `M →* N` is a subspace of the discrete space
`N^S`. -/
instance instDiscreteTopology [Monoid.FG M] [DiscreteTopology N] : DiscreteTopology (M →* N) := by
  obtain ⟨S, hS, hfin⟩ := Monoid.fg_iff.1 ‹Monoid.FG M›
  have := hfin.to_subtype
  exact (isEmbedding_eval_monoid_generators (N := N) (s := ((↑) : S → M))
    (by rwa [Subtype.range_coe])).discreteTopology

end MonoidGenerators

section Conjugation

variable {M H : Type*} [Monoid M] [Group H] [TopologicalSpace H]

/-- **Conjugation is jointly continuous**: the map `(h, ρ) ↦ h ρ h⁻¹` from `H × (M →* H)` to
`M →* H` is continuous. -/
@[continuity, fun_prop]
theorem continuous_conjAct_smul [IsTopologicalGroup H] :
    Continuous fun p : H × (M →* H) ↦ ConjAct.toConjAct p.1 • p.2 :=
  continuous_iff.2 fun x ↦ by
    simp only [MonoidHom.conjAct_smul_def, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      Function.comp_apply, MulAut.conj_apply, ConjAct.ofConjAct_toConjAct]
    exact (continuous_fst.mul ((continuous_eval x).comp continuous_snd)).mul continuous_fst.inv

/-- The conjugation action of a topological group `H` on `M →* H` is jointly continuous. -/
instance instContinuousSMulConjAct [IsTopologicalGroup H] :
    ContinuousSMul (ConjAct H) (M →* H) :=
  -- `ConjAct H` has the topology of `H`, and `ConjAct.toConjAct` is the identity.
  ⟨continuous_conjAct_smul⟩

/-- **Conjugation by a compact Hausdorff group is a proper action** on `M →* H`. -/
instance instProperSMulConjAct [IsTopologicalGroup H] [CompactSpace H] [T2Space H] :
    ProperSMul (ConjAct H) (M →* H) :=
  properSMul_of_compactSpace _ _

/-- Conjugation by a fixed element of `H` is continuous on `M →* H`. -/
instance instContinuousConstSMulConjAct [ContinuousMul H] :
    ContinuousConstSMul (ConjAct H) (M →* H) where
  continuous_const_smul k :=
    MonoidHom.continuous_postcomp (MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom
      ((continuous_mul_const _).comp (continuous_const_mul _))

/-- The map sending a homomorphism to its conjugacy class is continuous. -/
@[continuity, fun_prop]
theorem continuous_conjugacyClass :
    Continuous (MonoidHom.conjugacyClass : (M →* H) → MonoidHom.ConjugacyClass M H) :=
  continuous_quotient_mk'.congr MonoidHom.quotient_mk_eq_conjugacyClass

/-- **Conjugacy classes of homomorphisms into a compact group form a Hausdorff space**, since the
conjugation action of a compact group is proper. -/
instance instT2SpaceConjugacyClass [IsTopologicalGroup H] [CompactSpace H] [T2Space H] :
    T2Space (MonoidHom.ConjugacyClass M H) :=
  -- `MonoidHom.ConjugacyClass M H` is by definition the quotient by the `ConjAct H` orbits.
  inferInstanceAs (T2Space (Quotient (MulAction.orbitRel (ConjAct H) (M →* H))))

/-- The based action `φ • ρ = ρ ∘ φ⁻¹` of an automorphism of `M` is continuous on `M →* N`. -/
instance instContinuousConstSMulMulAut {N : Type*} [Monoid N] [TopologicalSpace N] :
    ContinuousConstSMul (MulAut M) (M →* N) where
  continuous_const_smul φ := MonoidHom.continuous_precomp φ.symm.toMonoidHom

end Conjugation

end TauCeti.PointwiseTopology
