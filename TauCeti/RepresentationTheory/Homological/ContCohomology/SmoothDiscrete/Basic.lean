/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Continuous.TopRep
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Instances.ZMod

/-!
# Smooth discrete topological representations

An object `X : TopRep R G` carries one continuous operator `X.ρ g` per group element, and nothing
in that data forces the assignment `g ↦ X.ρ g` to be continuous in the group variable. So an
object whose underlying module happens to be discrete can still have non-open point stabilizers,
and there is no dictionary between all of `TopRep R G` and the discrete `G`-modules of Mathlib's
unbundled classes.

This file cuts out the subcategory where such a dictionary does exist. `TauCeti.IsSmoothDiscrete`
says that the underlying module is discrete and that every set `{g | X.ρ g x = x}` is open, which
for a discrete module over a topological *group* is exactly continuity of the action;
`TauCeti.ofDiscreteModule` turns a discrete `G`-module into an object of `TopRep R G`; and on the
discrete `G`-modules whose `G`-action is continuous — not on all of them — the two translations are
shown to be mutually inverse, both on objects and on morphisms.

The construction `TauCeti.ofDiscreteModule` itself is available for every discrete `G`-module
with continuous scalar action `ContinuousSMul R M` (automatic when `R` is discrete, as for the
coefficients `ℤ`), since a discrete module makes each operator continuous whatever the action does
in the group variable. It is only its *smoothness* that needs `ContinuousSMul G M`, and that
hypothesis cannot
be dropped: `TauCeti.not_isSmoothDiscrete_ofDiscreteModule_units_zmod` exhibits a discrete module
with a discontinuous action whose object is discrete but not smooth. So the source side of the
dictionary is the discrete `G`-modules with continuous `G`-action, and the image of the
unrestricted construction is larger than the smooth discrete subcategory.

The general smoothness facts for trivial topological representations also live here, since they
provide the basic examples of smooth discrete objects used by coefficient constructions.

## Main definitions

* `TauCeti.ofDiscreteModule`: a discrete `G`-module as an object of `TopRep R G`.
* `TauCeti.IsSmoothDiscrete`: the objects of `TopRep R G` whose underlying module is discrete and
  whose point stabilizers are open.
* `TopRep.distribMulAction`: the `G`-action on the underlying module of an object of
  `TopRep R G`, read off from its operators.
* `TauCeti.ofDiscreteModuleMap`: a `G`-equivariant `R`-linear map of discrete modules as a
  morphism of `TopRep R G`.
* `TauCeti.ofDiscreteModuleSMulMap`: multiplication by a scalar `r`, as an endomorphism of
  `ofDiscreteModule ℤ G M`.
* `TauCeti.ofDiscreteModuleIso`: a `G`-equivariant `R`-linear equivalence of discrete modules as an
  isomorphism of `TopRep R G`.
* `TauCeti.ofDiscreteModulePair`: a compatible pair `(φ : H →* G, f : M →ₗ[R] N)` as the morphism
  `TopRep.res φ (ofDiscreteModule R G M) ⟶ ofDiscreteModule R H N` that
  `ContinuousCohomology.resMap` consumes.
* `TauCeti.SmoothDiscreteTopRep`, `TauCeti.smoothDiscreteι`: the smooth discrete objects as a full
  subcategory of `TopRep R G`, and its inclusion functor.
* `TauCeti.DiscreteRep`: the discrete `G`-modules with continuous `G`-action as a category, the
  source side of the dictionary in bundled form; its morphisms are Mathlib's
  `Representation.IntertwiningMap`s, and `TauCeti.DiscreteRep.of` bundles an unbundled discrete
  module.
* `TauCeti.toSmoothDiscrete`, `TauCeti.ofSmoothDiscrete`: the two translations as functors;
  `TauCeti.SmoothDiscreteTopRep.of` bundles an unbundled discrete module directly into
  `SmoothDiscreteTopRep`.
* `TauCeti.smoothDiscreteResFunctor`: restriction to a subgroup as a functor between the smooth
  discrete subcategories; `TauCeti.smoothDiscreteResTopRep` is its object map as a transparent
  abbreviation.

## Main results

* `TauCeti.isSmoothDiscrete_iff_continuousSMul`: for a topological group, smoothness of a discrete
  object is continuity of the action map `G × X.V → X.V`.
* `TauCeti.continuous_ofDiscreteModule_ρ`: the action map of `ofDiscreteModule R G M` is jointly
  continuous when the action of `G` on `M` is.
* `TauCeti.IsSmoothDiscrete.continuous_conj`: between smooth discrete objects, the conjugates
  `(v, x) ↦ x • φ (x⁻¹ • v)` of every linear map are jointly continuous.
* `TauCeti.isSmoothDiscrete_iff_discreteTopology_and_isContinuous`: the predicate is Mathlib's
  `Action.IsContinuous` together with discreteness, read on `Action (TopModuleCat R) G` through
  `TopRep.toActionTopModFunc`, so the subcategory below is Mathlib's `DiscreteContAction` carried
  across `TopRep.TopRepEquivActionTop` rather than a second notion.
* `TauCeti.ofDiscreteModule_isSmoothDiscrete`: a discrete `G`-module with continuous `G`-action
  lands in the subcategory.
* `TauCeti.ofDiscreteModule_eq_self`: conversely, a discrete object *is* the image of its own
  underlying module.
* `TauCeti.ofDiscreteModuleHomAddEquiv`: morphisms between objects in the image are exactly the
  `G`-equivariant `R`-linear maps.
* `TauCeti.ofDiscreteModuleMap_toDistribMulActionHom`: `ofDiscreteModuleSMulMap` is the image of
  Mathlib's equivariant map `SMulCommClass.toDistribMulActionHom`.
* `TauCeti.ofDiscreteModulePair_eq_of_hom_apply`: the compatible pair is the only morphism with its
  underlying map, which is how statements phrased with it are specialised;
  `TauCeti.ofDiscreteModulePair_heq_of_hom_apply` is its heterogeneous form, for group
  homomorphisms that agree only propositionally.
* `TauCeti.res_ofDiscreteModule`: the dictionary commutes with restriction to a subgroup, on the
  nose.
* `TauCeti.isSmoothDiscrete_of_ρ_apply_eq_self`: a discrete object with trivial action is smooth
  discrete.
* `TauCeti.IsSmoothDiscrete.res`: smoothness is inherited by restriction along a continuous
  homomorphism.
* `TauCeti.isSmoothDiscrete_trivial`: a trivial representation on a discrete module is smooth
  discrete.
* `TauCeti.discreteRepEquivSmoothTopRep`: for a topological group `G`, the two translations are an
  equivalence of categories between `TauCeti.DiscreteRep R G` and
  `TauCeti.SmoothDiscreteTopRep R G`.
* `TauCeti.not_isSmoothDiscrete_ofDiscreteModule_units_zmod`: a discrete object that is not
  smooth, so the subcategory is proper and the continuity hypothesis above is needed.

## Implementation notes

* The coefficient ring is an arbitrary topological ring `R`, and the group is only a `Monoid`
  wherever the proofs allow. The equivalence of categories is stated for a topological group:
  over a topological monoid, open point stabilizers need not make the action continuous.
* `TauCeti.ofDiscreteModule` takes `R` and `G` explicitly, since neither is determined by the
  module `M` alone.
* `TauCeti.DiscreteRep` carries a field `continuousSMulRing` for `ContinuousSMul R V`, without
  which the underlying module is not an object of `TopModuleCat R` and `TauCeti.ofDiscreteModule`
  does not apply.
* Morphisms of `TauCeti.DiscreteRep` are Mathlib's `Representation.IntertwiningMap`s rather than a
  new structure, continuity being automatic on discrete modules.

The carrier `TopRep` and its functoriality are Mathlib's, and are consumed rather than restated.
-/

public section

/-! ### The action on the underlying module

`TopRep` is Mathlib's type, so its namespace is Mathlib's: the derived action and its companions
sit in the root `TopRep` namespace, not under `TauCeti`, which is what makes `X.distribMulAction`
elaborate as dot notation. -/

namespace TopRep

section Monoid

variable {R : Type*} [Ring R] [TopologicalSpace R] {G : Type*} [Monoid G]

/-- The `G`-action on the underlying module of an object of `TopRep R G`, read off from its
operators. This is the object half of the translation back to Mathlib's unbundled classes. It is
not a global instance; files that need it declare it a `local instance`, as this one does below.
Its behaviour is `TopRep.distribMulAction_smul`; the body is `@[expose]`d only because the round
trip of the dictionary below (`TauCeti.discreteRepEquivSmoothTopRep`) returns an object carrying
this very instance, and identifying it with the one it started from is a definitional step. -/
@[expose, instance_reducible] def distribMulAction (X : TopRep R G) : DistribMulAction G X.V :=
  .compHom X.V X.ρ.toRepresentation

attribute [local instance] distribMulAction

/-- In the derived action, `g • x` is `ρ(g) x`. -/
@[simp] lemma distribMulAction_smul (X : TopRep R G) (g : G) (x : X.V) :
    g • x = X.ρ g x := (rfl)

/-- The derived `G`-action commutes with the scalars, because every operator is `R`-linear. -/
lemma smulCommClass (X : TopRep R G) : SMulCommClass G R X.V :=
  ⟨fun g r x ↦ map_smul (X.ρ g) r x⟩

/-- Each operator of an object of `TopRep R G` is continuous, so the derived action
`TopRep.distribMulAction` has continuous scalars. Like that action it is not a global instance;
files that use it declare it a `local instance`. -/
lemma continuousConstSMul (X : TopRep R G) : ContinuousConstSMul G X.V :=
  ⟨fun g ↦ (X.ρ g).continuous⟩

open CategoryTheory in
/-- The action that Mathlib's `Action.IsContinuous` reads on `TopRep.toActionTopModFunc.obj X` is
the derived action `TopRep.distribMulAction` on `X.V`. Both the underlying space and the action
compute away: `TopRep.toActionTopModFunc.obj X` has carrier `TopModuleCat.of R X.V`, forgotten to
`X.V`, and its operator at `g` is `X.ρ g` transported along `TopModuleCat.endRingEquiv` and back,
so `g • x` unfolds to `X.ρ g x`. This is the identification the two smoothness criteria below are
bridged by. -/
lemma toActionTopModFunc_smul (X : TopRep R G) (g : G)
    (x : (forget₂ (Action (TopModuleCat R) G) TopCat).obj (toActionTopModFunc.obj X)) :
    g • x = X.ρ g x := (rfl)

end Monoid

section ActionTop

variable {R : Type*} [Ring R] [TopologicalSpace R] {G : Type*} [Monoid G] [TopologicalSpace G]

attribute [local instance] distribMulAction

open CategoryTheory in
/-- Mathlib's continuity condition on the object of `Action (TopModuleCat R) G` named by
`TopRep.toActionTopModFunc` is continuity of the derived action on `X.V`. Both sides are
`ContinuousSMul G` of the same action on the same space, by `TopRep.toActionTopModFunc_smul`;
`Action.IsContinuous` is by definition the left-hand `ContinuousSMul`. -/
lemma isContinuous_toActionTopModFunc_iff (X : TopRep R G) :
    (toActionTopModFunc.obj X).IsContinuous ↔ ContinuousSMul G X.V := Iff.rfl

end ActionTop

section Group

variable {R : Type*} [Ring R] [TopologicalSpace R] {G : Type*} [Group G]

attribute [local instance] distribMulAction

/-- The point stabilizers of the derived action, as sets, are the sets `{g | X.ρ g x = x}` that
`TauCeti.IsSmoothDiscrete` is phrased with. This is the bridge between Mathlib's
`MulAction.stabilizer`, in which `continuousSMul_iff_stabilizer_isOpen` is stated, and that
phrasing. -/
lemma coe_stabilizer (X : TopRep R G) (x : X.V) :
    (MulAction.stabilizer G x : Set G) = {g : G | X.ρ g x = x} := (rfl)

end Group

end TopRep

namespace TauCeti

open CategoryTheory

universe u v w

/-! ### Discrete modules as topological representations -/

section OfDiscreteModule

variable (R : Type u) [Ring R] [TopologicalSpace R] (G : Type v) [Monoid G]
  (M : Type w) [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]

/-- A discrete `G`-module, in Mathlib's unbundled classes, as an object of `TopRep R G`. Every
operator is continuous because the module is discrete, which is all this construction needs
beyond the continuity of the scalar action `ContinuousSMul R M` (automatic when `R` is discrete);
continuity in the group variable is a separate hypothesis `ContinuousSMul G M`, carried by
`TauCeti.ofDiscreteModule_isSmoothDiscrete`. So the result is a discrete object of `TopRep R G`
for any discrete module with `ContinuousSMul R M`, and a *smooth* discrete one as soon as that
hypothesis is available; `TauCeti.not_isSmoothDiscrete_ofDiscreteModule_units_zmod` is a module
where it is not.

This is the continuous counterpart of `Rep.ofDistribMulAction`. The body is `@[expose]`d because a
consumer must see that the underlying module of the result is `M` itself before it can state
anything about the elements of that module. -/
@[expose] def ofDiscreteModule : TopRep R G :=
  .of (ContRepresentation.ofMonoidHom
    { toFun g := ⟨Representation.ofDistribMulAction R G M g, continuous_of_discreteTopology⟩
      map_one' := by ext m; exact one_smul G m
      map_mul' g h := by ext m; exact mul_smul g h m })

/-- The underlying module of `ofDiscreteModule R G M` is `M`. -/
@[simp] lemma ofDiscreteModule_V : (ofDiscreteModule R G M).V = M := (rfl)

/-- The underlying topological module of `TauCeti.ofDiscreteModule` is discrete. This is
`TauCeti.ofDiscreteModule_V` read as an instance: the equality holds by definition but not at
reducible transparency, so instance search cannot find the discreteness of `M` through the
projection on its own. -/
instance : DiscreteTopology (ofDiscreteModule R G M).V := inferInstanceAs (DiscreteTopology M)

/-- The underlying module of `ofDiscreteModule R G M` inherits a `Monoid` structure on `M` at
instance transparency. -/
instance instMonoidOfDiscreteModuleV [Monoid M] : Monoid (ofDiscreteModule R G M).V :=
  inferInstanceAs (Monoid M)

/-- The underlying module of `ofDiscreteModule R G M` inherits a `CommMonoid` structure on `M` at
instance transparency. -/
instance instCommMonoidOfDiscreteModuleV [CommMonoid M] :
    CommMonoid (ofDiscreteModule R G M).V :=
  inferInstanceAs (CommMonoid M)

variable {R G M}

/-- In `ofDiscreteModule R G M`, the operator of `g` is the given action `m ↦ g • m`. -/
@[simp] lemma ofDiscreteModule_ρ_apply_apply (g : G) (m : M) :
    (ofDiscreteModule R G M).ρ g m = g • m := (rfl)

variable (G M) in
/-- The action map `G × M → M` of a discrete module with continuous action is jointly continuous:
by `TauCeti.ofDiscreteModule_ρ_apply_apply` it is the scalar action `(g, m) ↦ g • m`. This is the
continuity hypothesis that `TopRep.continuousInhomogeneousCochains` asks of its coefficients. -/
theorem continuous_ofDiscreteModule_ρ [TopologicalSpace G] [ContinuousSMul G M] :
    Continuous fun p : G × (ofDiscreteModule R G M).V ↦ (ofDiscreteModule R G M).ρ p.1 p.2 :=
  (continuous_smul (M := G) (X := M)).congr fun p ↦ (ofDiscreteModule_ρ_apply_apply p.1 p.2).symm

end OfDiscreteModule

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-! ### Smooth discrete objects -/

section IsSmoothDiscrete

variable (R : Type u) [Ring R] [TopologicalSpace R]
  {G : Type v} [Monoid G] [TopologicalSpace G]

/-- An object of `TopRep R G` is **smooth discrete** when its underlying module is discrete and
every point stabilizer `{g | X.ρ g x = x}` is open. For a discrete module over a topological group
the second condition is exactly continuity of the action in the group variable
(`TauCeti.isSmoothDiscrete_iff_continuousSMul`), which the data of `TopRep` does not supply. -/
structure IsSmoothDiscrete (X : TopRep R G) : Prop where
  /-- the underlying module is discrete -/
  discreteTopology : DiscreteTopology X.V
  /-- every point stabilizer is open -/
  stabilizer_isOpen (x : X.V) : IsOpen {g : G | X.ρ g x = x}

/-- A discrete topological representation on which every operator fixes every point is smooth
discrete. -/
lemma isSmoothDiscrete_of_ρ_apply_eq_self (X : TopRep R G) [DiscreteTopology X.V]
    (htriv : ∀ (g : G) (x : X.V), X.ρ g x = x) : IsSmoothDiscrete R X := by
  exact ⟨inferInstance, fun x ↦ by simpa only [htriv, Set.ofPred_true] using isOpen_univ⟩

/-- A trivial representation on a discrete module is smooth discrete: every point stabilizer is
the whole monoid. -/
lemma isSmoothDiscrete_trivial (M : Type w) [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul R M] :
    IsSmoothDiscrete R (TopRep.of (ContRepresentation.trivial R G M)) :=
  isSmoothDiscrete_of_ρ_apply_eq_self R _ fun g x ↦ ContRepresentation.trivial_apply g x

variable {R}

/-- Smoothness is inherited by restriction along a continuous homomorphism: the stabilizers of
the restricted object are the preimages under `φ` of the stabilizers of `X`. The restriction is
written `TopRep.of (X.ρ.restrict φ)` rather than `TopRep.res φ X` only so that `G` may be a
monoid: Mathlib declares `TopRep.res` under a `[Group G]` section variable. Nothing is lost,
because `TopRep.res` is a reducible abbreviation for exactly this object, so for a group `G` this
lemma proves the goal `IsSmoothDiscrete R (TopRep.res φ X)` verbatim. -/
lemma IsSmoothDiscrete.res {H : Type*} [Monoid H] [TopologicalSpace H] {φ : H →* G}
    (hφ : Continuous φ) {X : TopRep R G} (hX : IsSmoothDiscrete R X) :
    IsSmoothDiscrete R (TopRep.of (X.ρ.restrict φ)) := by
  -- The stabilizer of `x` for `X.ρ.restrict φ` is the preimage under `φ` of the stabilizer of `x`
  -- for `X.ρ`, by definition of `restrict`, so the openness term typechecks as is.
  exact ⟨hX.discreteTopology, fun x ↦ (hX.stabilizer_isOpen x).preimage hφ⟩

/-- Smoothness passes to the source of an injective morphism: a continuous injection into a
discrete space has discrete source, and by equivariance the stabilizer of `x` is the stabilizer
of `f x`. -/
lemma IsSmoothDiscrete.of_injective {X Y : TopRep R G} (f : X ⟶ Y)
    (hf : Function.Injective f.hom) (hY : IsSmoothDiscrete R Y) : IsSmoothDiscrete R X := by
  have := hY.discreteTopology
  refine ⟨.of_continuous_injective f.hom.continuous hf, fun x ↦ ?_⟩
  have hstab : {g : G | X.ρ g x = x} = {g : G | Y.ρ g (f.hom x) = f.hom x} := by
    ext g
    simp only [Set.mem_ofPred_eq, ← f.hom.isIntertwining g x, hf.eq_iff]
  rw [hstab]
  exact hY.stabilizer_isOpen _

/-- Smooth discreteness is preserved by isomorphisms of topological representations. -/
instance : ObjectProperty.IsClosedUnderIsomorphisms
    (fun X : TopRep.{w} R G => IsSmoothDiscrete R X) where
  of_iso e hX := by
    refine IsSmoothDiscrete.of_injective e.inv ?_ hX
    intro x y h
    have hh := congrArg (fun z => e.hom.hom z) h
    simpa using hh

omit [TopologicalSpace G] in
/-- A discrete object is the image of its own underlying module under the dictionary; openness of
the stabilizers plays no part, and a smooth discrete object supplies the discreteness through
`TauCeti.IsSmoothDiscrete.discreteTopology`. Read on a *smooth* discrete `X`, whose underlying
module then has a continuous action by `TauCeti.IsSmoothDiscrete.continuousSMul`, this and
`TauCeti.ofDiscreteModule_isSmoothDiscrete` are the object half of the equivalence between the
discrete `G`-modules with continuous `G`-action and the smooth discrete objects of `TopRep R G`.
Read on an arbitrary discrete `X` it says less: the image of `TauCeti.ofDiscreteModule` over all
discrete modules is every discrete object, smooth or not
(`TauCeti.not_isSmoothDiscrete_ofDiscreteModule_units_zmod`). -/
@[simp] lemma ofDiscreteModule_eq_self (X : TopRep R G) [DiscreteTopology X.V] :
    ofDiscreteModule R G X.V = X :=
  -- `X` is `TopRep.of X.ρ` by structure eta, and the operators of `ofDiscreteModule` unfold to
  -- `X.ρ`, so the two sides agree by `rfl`.
  (rfl)

variable (R G)

/-- The dictionary lands in the smooth discrete subcategory: the point stabilizer of `m` is the
preimage of the open set `{m}` under the continuous map `g ↦ g • m`. -/
lemma ofDiscreteModule_isSmoothDiscrete (M : Type w) [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [SMulCommClass G R M]
    [ContinuousSMul R M] [ContinuousSMul G M] :
    IsSmoothDiscrete R (ofDiscreteModule R G M) := by
  -- The stabilizer of `m` unfolds to `(fun g ↦ g • m) ⁻¹' {m}` by
  -- `ofDiscreteModule_ρ_apply_apply`, so the preimage of the open singleton is the goal.
  exact ⟨‹DiscreteTopology M›, fun (m : M) ↦
    (isOpen_discrete {m}).preimage (f := fun g : G ↦ g • m) (by fun_prop)⟩

end IsSmoothDiscrete

section SmoothOverGroup

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For a discrete object of `TopRep R G`, smoothness is continuity of the action map
`G × X.V → X.V`. -/
lemma isSmoothDiscrete_iff_continuousSMul (X : TopRep R G) [DiscreteTopology X.V] :
    IsSmoothDiscrete R X ↔ ContinuousSMul G X.V := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  simp only [X.coe_stabilizer]
  exact ⟨fun h x ↦ h.stabilizer_isOpen x, fun h ↦ ⟨‹_›, h⟩⟩

/-- The derived action on a smooth discrete object is continuous, so the underlying module of such
an object is a discrete `G`-module in the unbundled classes. -/
lemma IsSmoothDiscrete.continuousSMul {X : TopRep R G} (hX : IsSmoothDiscrete R X) :
    ContinuousSMul G X.V :=
  haveI := hX.discreteTopology
  (isSmoothDiscrete_iff_continuousSMul X).1 hX

/-- The action map `(g, v) ↦ g • v` of a smooth discrete representation is jointly continuous. -/
lemma IsSmoothDiscrete.continuous_ρ {X : TopRep R G} (hX : IsSmoothDiscrete R X) :
    Continuous fun gv : G × X.V ↦ X.ρ gv.1 gv.2 := by
  let := TopRep.distribMulAction X
  have := hX.continuousSMul
  exact continuous_smul

/-- Between **smooth discrete** representations, every linear map has jointly continuous
conjugates `(v, x) ↦ x • φ (x⁻¹ • v)`, so continuity conditions on conjugated linear maps, such as
those of `TopRep.ResolutionContraction`, hold automatically on complexes of smooth discrete
representations. -/
theorem IsSmoothDiscrete.continuous_conj {Y Z : TopRep R G} (hY : IsSmoothDiscrete R Y)
    (hZ : IsSmoothDiscrete R Z) (φ : Y.V →ₗ[R] Z.V) :
    Continuous fun p : Y.V × G ↦ Z.ρ p.2 (φ (Y.ρ p.2⁻¹ p.1)) := by
  have := hY.discreteTopology
  have := hY.continuousSMul
  have := hZ.continuousSMul
  simp only [← TopRep.distribMulAction_smul]
  fun_prop

omit [IsTopologicalGroup G] in
/-- Smoothness passes to the target of a surjective morphism with discrete target: the stabilizer
of `f x` is a subgroup containing the open stabilizer of `x`, hence open since `G` has separately
continuous multiplication. That continuity cannot be dropped: for `G` cyclic of order four with
only `{1}` open among its proper nonempty subsets, `ℤ[i]` with a generator acting by `i` is smooth
discrete, but in its quotient `ℤ[i]/2` the stabilizer of `1` is `{1, g²}`, which is not open.
Discreteness of the target is a hypothesis because the topology of `Y` is part of its data. Of the
source only the openness of its point stabilizers is used, not its discreteness, so a smooth
discrete source supplies `hX` as `TauCeti.IsSmoothDiscrete.stabilizer_isOpen`. -/
lemma IsSmoothDiscrete.of_surjective [SeparatelyContinuousMul G] {X Y : TopRep R G}
    [DiscreteTopology Y.V] (f : X ⟶ Y) (hf : Function.Surjective f.hom)
    (hX : ∀ x : X.V, IsOpen {g : G | X.ρ g x = x}) : IsSmoothDiscrete R Y := by
  refine ⟨‹_›, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  rw [← TopRep.coe_stabilizer]
  apply Subgroup.isOpen_mono (H₁ := MulAction.stabilizer G x)
  · intro g hg
    simp only [MulAction.mem_stabilizer_iff, TopRep.distribMulAction_smul] at hg ⊢
    rw [← f.hom.isIntertwining, hg]
  · simpa only [TopRep.coe_stabilizer] using hX x

/-- Smoothness is Mathlib's continuity condition on the corresponding object of
`Action (TopModuleCat R) G`, transported along `TopRep.toActionTopModFunc`: the two conditions of
`TauCeti.IsSmoothDiscrete` are exactly `ContAction.IsDiscrete` and `Action.IsContinuous` there. So
the smooth discrete objects of `TopRep R G` are the objects `TopRep.TopRepEquivActionTop` carries
into `DiscreteContAction (TopModuleCat R) G`, and this file introduces no second notion. The
predicate is nonetheless stated on `TopRep R G` directly, because that is the carrier
`continuousCohomology` is defined on. -/
lemma isSmoothDiscrete_iff_discreteTopology_and_isContinuous (X : TopRep.{w} R G) :
    IsSmoothDiscrete R X ↔
      DiscreteTopology X.V ∧ (TopRep.toActionTopModFunc.obj X).IsContinuous := by
  -- `TopRep.isContinuous_toActionTopModFunc_iff` is where the two carriers and the two `SMul`
  -- instances are identified; here the only content left is `isSmoothDiscrete_iff_continuousSMul`.
  simp only [X.isContinuous_toActionTopModFunc_iff]
  refine ⟨fun h ↦ ⟨h.discreteTopology, ?_⟩, fun hX ↦ ?_⟩
  · have := h.discreteTopology
    exact (isSmoothDiscrete_iff_continuousSMul X).1 h
  · have := hX.1
    exact (isSmoothDiscrete_iff_continuousSMul X).2 hX.2

end SmoothOverGroup

/-! ### The dictionary on objects and morphisms -/

section Dictionary

variable (R : Type u) [Ring R] [TopologicalSpace R] (G : Type v) [Monoid G]
  (M : Type w) [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]

variable (N : Type w) [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction G N] [SMulCommClass G R N] [ContinuousSMul R N]

variable {R G M N}

/-- A `G`-equivariant `R`-linear map of discrete modules as a morphism of `TopRep R G`.
Continuity is automatic, the source being discrete. The body is `@[expose]`d because the exposed
equivalence of categories below, `TauCeti.discreteRepEquivSmoothTopRep`, is built from this
constructor, and its definitional checks unfold it. -/
@[expose] def ofDiscreteModuleMap (f : M →ₗ[R] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    ofDiscreteModule R G M ⟶ ofDiscreteModule R G N :=
  TopRep.ofHom
    { toContinuousLinearMap := ⟨f, continuous_of_discreteTopology⟩
      isIntertwining' g := by ext m; exact hf g m }

/-- `ofDiscreteModuleMap f hf` acts on underlying modules as `f`. -/
@[simp] lemma ofDiscreteModuleMap_hom_apply (f : M →ₗ[R] N)
    (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) (m : M) :
    (ofDiscreteModuleMap f hf).hom m = f m := (rfl)

/-- The morphism half of the dictionary preserves identities: the identity linear map of a discrete
module becomes the identity morphism of the object it names. -/
@[simp] lemma ofDiscreteModuleMap_id :
    ofDiscreteModuleMap (LinearMap.id (R := R) (M := M)) (fun _ _ ↦ rfl) =
      𝟙 (ofDiscreteModule R G M) :=
  -- Both sides have the identity intertwining map as underlying map: `ofDiscreteModuleMap` is a
  -- `TopRep.ofHom`, and `TopRep.hom_ofHom` and `TopRep.hom_id` hold by `rfl`.
  (rfl)

-- The left-hand side is the composite, which carries both equivariance hypotheses, and the
-- right-hand side derives the equivariance of the composite: a hypothesis occurring on the left
-- only inside a proof is not assigned by unification, and `simp` cannot prove it for symbolic maps.
/-- The morphism half of the dictionary preserves composition: the composite of the morphisms named
by two `G`-equivariant `R`-linear maps is the morphism named by their composite. -/
@[simp] lemma ofDiscreteModuleMap_comp_ofDiscreteModuleMap {P : Type w} [AddCommGroup P]
    [Module R P] [TopologicalSpace P] [DiscreteTopology P] [DistribMulAction G P]
    [SMulCommClass G R P] [ContinuousSMul R P]
    (f : M →ₗ[R] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m)
    (f' : N →ₗ[R] P) (hf' : ∀ (g : G) (n : N), f' (g • n) = g • f' n) :
    ofDiscreteModuleMap f hf ≫ ofDiscreteModuleMap f' hf' =
      ofDiscreteModuleMap (f'.comp f) (fun g m ↦ by simp only [LinearMap.comp_apply, hf, hf']) :=
  -- Both sides have underlying map `f' ∘ f`: `ofDiscreteModuleMap` is a `TopRep.ofHom`, and
  -- `TopRep.hom_ofHom` and `TopRep.hom_comp` hold by `rfl`.
  (rfl)

/-- A `G`-equivariant `R`-linear equivalence of discrete modules as an isomorphism of
`TopRep R G`, with `ofDiscreteModuleMap` of the equivalence and of its inverse as the two
directions. The inverse is equivariant by `MulActionHom.inverse`. -/
def ofDiscreteModuleIso (e : M ≃ₗ[R] N) (he : ∀ (g : G) (m : M), e (g • m) = g • e m) :
    ofDiscreteModule R G M ≅ ofDiscreteModule R G N where
  hom := ofDiscreteModuleMap e.toLinearMap he
  inv := ofDiscreteModuleMap e.symm.toLinearMap fun g n ↦ by
    simpa only [MulActionHom.inverse_apply, LinearEquiv.coe_toLinearMap] using
      (MulActionHom.inverse (M := G) ⟨e, he⟩ e.symm e.symm_apply_apply e.apply_symm_apply).map_smul
        g n
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The forward direction of `ofDiscreteModuleIso e he` is `ofDiscreteModuleMap` of `e`. -/
@[simp] lemma ofDiscreteModuleIso_hom (e : M ≃ₗ[R] N)
    (he : ∀ (g : G) (m : M), e (g • m) = g • e m) :
    (ofDiscreteModuleIso e he).hom = ofDiscreteModuleMap e.toLinearMap he := (rfl)

/-- The inverse direction of `ofDiscreteModuleIso e he` is `ofDiscreteModuleMap` of `e.symm`. -/
@[simp] lemma ofDiscreteModuleIso_inv (e : M ≃ₗ[R] N)
    (he : ∀ (g : G) (m : M), e (g • m) = g • e m) :
    (ofDiscreteModuleIso e he).inv = ofDiscreteModuleMap e.symm.toLinearMap
      (fun g n ↦ e.injective (by rw [he]; simp)) := (rfl)

/-- The inverse direction of `ofDiscreteModuleIso e he` acts on underlying modules as `e.symm`. -/
-- Not `@[simp]`: `ofDiscreteModuleIso_inv` rewrites the inverse in its left-hand side first.
lemma ofDiscreteModuleIso_inv_hom_apply (e : M ≃ₗ[R] N)
    (he : ∀ (g : G) (m : M), e (g • m) = g • e m) (n : N) :
    (ofDiscreteModuleIso e he).inv.hom n = e.symm n := (rfl)

variable (R G M N)

/-- The additive bijection between the morphisms of `TopRep R G` from `ofDiscreteModule R G M` to
`ofDiscreteModule R G N` and Mathlib's `Representation.IntertwiningMap`s of the underlying
representations: a morphism between two objects in the image of the dictionary is exactly a
`G`-equivariant `R`-linear map, continuity of such a map being automatic on discrete modules. On
modules with continuous `G`-action the right-hand side is also, by definition, the type of
morphisms of `TauCeti.DiscreteRep R G`, so this is the hom-set bijection that the equivalence
`TauCeti.discreteRepEquivSmoothTopRep` realises; continuity in the group variable is irrelevant to
the statement, so it is proved here without that hypothesis. -/
def ofDiscreteModuleHomAddEquiv :
    (ofDiscreteModule R G M ⟶ ofDiscreteModule R G N) ≃+
      Representation.IntertwiningMap (Representation.ofDistribMulAction R G M)
        (Representation.ofDistribMulAction R G N) where
  toFun φ := φ.hom.toIntertwiningMap
  invFun f := ofDiscreteModuleMap f.toLinearMap fun g m ↦ f.isIntertwining _ _ g m
  -- Both round trips rewrap the same underlying function, and addition of morphisms of `TopRep` is
  -- addition of the underlying intertwining maps (`TopRep.hom_add`).
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable {R G M N}

/-- `ofDiscreteModuleHomAddEquiv` sends a morphism `φ` to its underlying map. -/
@[simp] lemma ofDiscreteModuleHomAddEquiv_apply_apply
    (φ : ofDiscreteModule R G M ⟶ ofDiscreteModule R G N) (m : M) :
    ofDiscreteModuleHomAddEquiv R G M N φ m = φ.hom m := (rfl)

/-- The inverse of `ofDiscreteModuleHomAddEquiv` sends an intertwining map `f` to the morphism
acting as `f`. -/
@[simp] lemma ofDiscreteModuleHomAddEquiv_symm_apply_hom_apply
    (f : Representation.IntertwiningMap (Representation.ofDistribMulAction R G M)
      (Representation.ofDistribMulAction R G N)) (m : M) :
    ((ofDiscreteModuleHomAddEquiv R G M N).symm f).hom m = f m := (rfl)

end Dictionary

/-! ### Multiplication by a scalar -/

section SMulMap

variable {R : Type u} {G : Type v} [Monoid G]
  {M : Type w} [AddCommGroup M] [DistribSMul R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M]

variable (G M) in
/-- Multiplication by a scalar `r` on a discrete module `M`, as an endomorphism of
`ofDiscreteModule ℤ G M`; it is equivariant because the action of `G` commutes with the scalars.
Use `ofDiscreteModuleSMulMap_hom_apply` to evaluate it. -/
def ofDiscreteModuleSMulMap (r : R) : ofDiscreteModule ℤ G M ⟶ ofDiscreteModule ℤ G M :=
  ofDiscreteModuleMap (DistribSMul.toAddMonoidHom M r).toIntLinearMap
    fun g m ↦ (smul_comm g r m).symm

/-- `ofDiscreteModuleSMulMap G M r` acts on the module as `r • ·`. -/
@[simp]
theorem ofDiscreteModuleSMulMap_hom_apply (r : R) (m : M) :
    (ofDiscreteModuleSMulMap G M r).hom m = r • m :=
  (rfl)

/-- `ofDiscreteModuleSMulMap G M r` is the endomorphism of `ofDiscreteModule ℤ G M` given by
Mathlib's equivariant map `SMulCommClass.toDistribMulActionHom G M r`. -/
theorem ofDiscreteModuleMap_toDistribMulActionHom [SMulCommClass R G M] (r : R) :
    ofDiscreteModuleMap (SMulCommClass.toDistribMulActionHom G M r).toAddMonoidHom.toIntLinearMap
      (fun g m ↦ map_smul (SMulCommClass.toDistribMulActionHom G M r) g m) =
      ofDiscreteModuleSMulMap G M r :=
  TopRep.hom_ext (DFunLike.ext _ _ fun m ↦ (ofDiscreteModuleMap_hom_apply _ _ m).trans
    (ofDiscreteModuleSMulMap_hom_apply (G := G) r m).symm)

end SMulMap

/-! ### The dictionary on compatible pairs -/

section DictionaryPair

variable {R : Type u} [Ring R] [TopologicalSpace R] {G : Type v} [Group G]
  {H : Type*} [Monoid H]
  {M : Type w} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]
  {N : Type w} [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction H N] [SMulCommClass H R N] [ContinuousSMul R N]

/-- The canonical-side coefficient morphism of a **compatible pair**: a monoid homomorphism
`φ : H →* G` together with an `f : M →ₗ[R] N` satisfying `f (φ h • m) = h • f m` becomes a
morphism `TopRep.res φ (ofDiscreteModule R G M) ⟶ ofDiscreteModule R H N`, which is what
`ContinuousCohomology.resMap` consumes. Continuity of `f` is automatic, the source being discrete.
`TauCeti.ofDiscreteModuleMap` is the case `φ = MonoidHom.id G`, by
`TauCeti.ofDiscreteModulePair_id`. -/
def ofDiscreteModulePair (φ : H →* G) (f : M →ₗ[R] N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) :
    TopRep.res φ (ofDiscreteModule R G M) ⟶ ofDiscreteModule R H N :=
  TopRep.ofHom
    { toContinuousLinearMap := ⟨f, continuous_of_discreteTopology (X := M) (Y := N)⟩
      isIntertwining' h := by ext m; exact hf h m }

-- `simp` reduces the carrier and the operators of the `abbrev` `TopRep.res φ` in implicit type
-- arguments before it looks a term up, so the `simp` lemmas below that evaluate on it state their
-- left-hand sides through `dsimp% only`, as in #8315.
/-- The compatible pair `ofDiscreteModulePair φ f hf` acts on underlying modules as `f`. -/
@[simp] lemma ofDiscreteModulePair_hom_apply (φ : H →* G) (f : M →ₗ[R] N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (m : M) :
    (dsimp% only ((ofDiscreteModulePair φ f hf).hom m)) = f m := (rfl)

/-- **The compatible pair is determined by its underlying map**: any morphism
`TopRep.res φ (ofDiscreteModule R G M) ⟶ ofDiscreteModule R H N` whose underlying function is `f`
*is* the compatible pair, morphisms of `TopRep` being determined by their underlying functions.
This is how a statement phrased with `TauCeti.ofDiscreteModulePair` is specialised to a morphism
presented some other way — as an identity morphism, or as `TauCeti.ofDiscreteModuleMap` — without
its body having to be unfolded at the use site. -/
lemma ofDiscreteModulePair_eq_of_hom_apply (φ : H →* G) (f : M →ₗ[R] N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (ψ : TopRep.res φ (ofDiscreteModule R G M) ⟶ ofDiscreteModule R H N)
    (hψ : ∀ m : M, ψ.hom m = f m) :
    ofDiscreteModulePair φ f hf = ψ := by
  ext (m : M); exact (hψ m).symm

/-- The heterogeneous form of `TauCeti.ofDiscreteModulePair_eq_of_hom_apply`: a morphism
`TopRep.res ψ (ofDiscreteModule R G M) ⟶ ofDiscreteModule R H N` whose underlying function is `f`
is heterogeneously equal to the compatible pair along any `φ = ψ`. This compares compatible pairs
whose group homomorphisms agree only propositionally, so that their hom-types differ. -/
lemma ofDiscreteModulePair_heq_of_hom_apply {φ ψ : H →* G} (hφ : φ = ψ) (f : M →ₗ[R] N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (g : TopRep.res ψ (ofDiscreteModule R G M) ⟶ ofDiscreteModule R H N)
    (hg : ∀ m : M, g.hom m = f m) :
    ofDiscreteModulePair φ f hf ≍ g := by
  subst hφ
  exact heq_of_eq (ofDiscreteModulePair_eq_of_hom_apply φ f hf g hg)

end DictionaryPair

section DictionaryPairId

variable {R : Type u} [Ring R] [TopologicalSpace R] {G : Type v} [Group G]
  {M : Type w} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]
  {N : Type w} [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction G N] [SMulCommClass G R N] [ContinuousSMul R N]

/-- At the identity homomorphism the compatible pair is the coefficient morphism
`TauCeti.ofDiscreteModuleMap`; restricting an object along the identity leaves it unchanged. -/
-- Not `@[simp]`: the two sides live in defeq but syntactically different hom-types, so rewriting
-- with it inside a larger term is not type-correct on the nose.
lemma ofDiscreteModulePair_id (f : M →ₗ[R] N)
    (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    ofDiscreteModulePair (MonoidHom.id G) f hf = ofDiscreteModuleMap f hf := (rfl)

/-- **The dictionary commutes with restriction to a subgroup**: restricting the canonical object of
a discrete `G`-module along `S ↪ G` is the canonical object of the same module over `S`, on the
nose rather than up to isomorphism. The two sides are definitionally equal, so a morphism into or
out of one is already a morphism of the other; this lemma names the identification for `rw`. -/
-- Not `@[simp]`: this is an equation between objects, rewritten with explicitly where needed.
lemma res_ofDiscreteModule (S : Subgroup G) :
    TopRep.res (S.subtype : S →* G) (ofDiscreteModule R G M) = ofDiscreteModule R S M := (rfl)

end DictionaryPairId

/-! ### The two coefficient categories -/

section CoefficientCategories

variable (R : Type u) [Ring R] [TopologicalSpace R]
  (G : Type v) [Monoid G] [TopologicalSpace G]

/-- The full subcategory of `TopRep R G` on the smooth discrete objects. Its inclusion into
`TopRep R G` is `TauCeti.smoothDiscreteι`. For a topological group `G` it is equivalent to
`TauCeti.DiscreteRep R G` (`TauCeti.discreteRepEquivSmoothTopRep`); for a topological monoid, open
point stabilizers need not make the action continuous, and `TauCeti.toSmoothDiscrete` need not be
essentially surjective. -/
abbrev SmoothDiscreteTopRep : Type _ :=
  ObjectProperty.FullSubcategory (fun X : TopRep.{w} R G ↦ IsSmoothDiscrete R X)

/-- The inclusion of the smooth discrete objects into `TopRep R G`. This is how such an object
reaches Mathlib's `continuousCohomology n` and `ContinuousCohomology.resMap`, which are defined on
`TopRep R G`. -/
abbrev smoothDiscreteι : SmoothDiscreteTopRep.{u, v, w} R G ⥤ TopRep.{w} R G :=
  ObjectProperty.ι (fun X : TopRep.{w} R G ↦ IsSmoothDiscrete R X)

/-- A discrete `G`-module with continuous `G`-action, bundled: the source side of the dictionary
as a category. For a topological group `G` it is equivalent to `TauCeti.SmoothDiscreteTopRep R G`
(`TauCeti.discreteRepEquivSmoothTopRep`). The fields are exactly the instances
`TauCeti.ofDiscreteModule` and `TauCeti.ofDiscreteModule_isSmoothDiscrete` ask for. -/
structure DiscreteRep where
  /-- the underlying module -/
  V : Type w
  /-- the additive group structure on `V` -/
  [addCommGroup : AddCommGroup V]
  /-- the `R`-module structure on `V` -/
  [module : Module R V]
  /-- the topology on `V` -/
  [topologicalSpace : TopologicalSpace V]
  /-- the topology on `V` is discrete -/
  [discreteTopology : DiscreteTopology V]
  /-- the action of `G` on `V` by additive maps -/
  [distribMulAction : DistribMulAction G V]
  /-- the action of `G` commutes with the scalars -/
  [smulCommClass : SMulCommClass G R V]
  /-- scalar multiplication by `R` is continuous -/
  [continuousSMulRing : ContinuousSMul R V]
  /-- the action of `G` is continuous -/
  [continuousSMul : ContinuousSMul G V]

attribute [instance] DiscreteRep.addCommGroup DiscreteRep.module DiscreteRep.topologicalSpace
  DiscreteRep.discreteTopology DiscreteRep.distribMulAction DiscreteRep.smulCommClass
  DiscreteRep.continuousSMulRing DiscreteRep.continuousSMul

variable {R G}

/-- The representation of `G` on the underlying module of a discrete `G`-module: Mathlib's
`Representation.ofDistribMulAction` at the module's own action. This is the representation whose
intertwining maps are the morphisms of `TauCeti.DiscreteRep` below. -/
abbrev DiscreteRep.ρ (X : DiscreteRep.{u, v, w} R G) : Representation R G X.V :=
  Representation.ofDistribMulAction R G X.V

/-- The discrete `G`-modules with continuous `G`-action form a category under Mathlib's
`Representation.IntertwiningMap`s of the representations they carry, that is, under the
`G`-equivariant `R`-linear maps. Continuity is automatic on discrete modules
(`continuous_of_discreteTopology`), so nothing is carried beyond Mathlib's type. These are the
morphisms of the *source* side, not the morphisms of `TopRep R G` transported along the dictionary,
so `TauCeti.discreteRepEquivSmoothTopRep` proves the morphism dictionary rather than assuming it. -/
instance : Category.{w} (DiscreteRep.{u, v, w} R G) where
  Hom X Y := Representation.IntertwiningMap X.ρ Y.ρ
  id X := .id X.ρ
  comp f g := g.comp f

/-- Mathlib's `Representation.IntertwiningMap.toLinearMap_id`, read at the categorical identity:
the left-hand side of Mathlib's lemma is `Representation.IntertwiningMap.id X.ρ`, so it does not
by itself rewrite a goal phrased with `𝟙 X`. -/
@[simp] lemma DiscreteRep.id_toLinearMap (X : DiscreteRep.{u, v, w} R G) :
    (𝟙 X : X ⟶ X).toLinearMap = LinearMap.id :=
  Representation.IntertwiningMap.toLinearMap_id _

/-- Mathlib's `Representation.IntertwiningMap.comp_toLinearMap`, read at the categorical
composition, which reverses the order of the arguments. -/
@[simp] lemma DiscreteRep.comp_toLinearMap {X Y Z : DiscreteRep.{u, v, w} R G} (f : X ⟶ Y)
    (g : Y ⟶ Z) : (f ≫ g).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap :=
  Representation.IntertwiningMap.comp_toLinearMap _ _ _ g f

/-- Equivariance of a morphism of discrete `G`-modules, phrased with the modules' own actions
rather than with the representations `TauCeti.DiscreteRep.ρ` that
`Representation.IntertwiningMap.isIntertwining` is stated for. -/
lemma DiscreteRep.equivariant {X Y : DiscreteRep.{u, v, w} R G} (f : X ⟶ Y) (g : G) (x : X.V) :
    f.toLinearMap (g • x) = g • f.toLinearMap x := by
  simpa using f.isIntertwining _ _ g x

/-- An equivalence between the underlying representations of two discrete `G`-modules induces an
isomorphism in `DiscreteRep R G`, mirroring `Rep.mkIso`. -/
def DiscreteRep.mkIso {X Y : DiscreteRep.{u, v, w} R G} (e : X.ρ.Equiv Y.ρ) : X ≅ Y where
  hom := e.toIntertwiningMap
  inv := e.symm.toIntertwiningMap
  hom_inv_id := Representation.IntertwiningMap.ext <| LinearMap.ext e.symm_apply_apply
  inv_hom_id := Representation.IntertwiningMap.ext <| LinearMap.ext e.apply_symm_apply

/-- The forward morphism of `DiscreteRep.mkIso e` is `e.toIntertwiningMap`. -/
@[simp] lemma DiscreteRep.mkIso_hom {X Y : DiscreteRep.{u, v, w} R G} (e : X.ρ.Equiv Y.ρ) :
    (DiscreteRep.mkIso e).hom = e.toIntertwiningMap := (rfl)

/-- The inverse morphism of `DiscreteRep.mkIso e` is `e.symm.toIntertwiningMap`. -/
@[simp] lemma DiscreteRep.mkIso_inv {X Y : DiscreteRep.{u, v, w} R G} (e : X.ρ.Equiv Y.ρ) :
    (DiscreteRep.mkIso e).inv = e.symm.toIntertwiningMap := (rfl)

variable (R G)

/-- The dictionary going in, as a functor: a discrete `G`-module with continuous `G`-action goes
to the smooth discrete object it names, and an equivariant map to the morphism it names. -/
@[expose] def toSmoothDiscrete :
    DiscreteRep.{u, v, w} R G ⥤ SmoothDiscreteTopRep.{u, v, w} R G where
  obj X := ⟨ofDiscreteModule R G X.V, ofDiscreteModule_isSmoothDiscrete R G X.V⟩
  map f := ObjectProperty.homMk (ofDiscreteModuleMap f.toLinearMap (DiscreteRep.equivariant f))
  map_id _ := ObjectProperty.hom_ext _ ofDiscreteModuleMap_id
  map_comp f g := ObjectProperty.hom_ext _
    (ofDiscreteModuleMap_comp_ofDiscreteModuleMap f.toLinearMap (DiscreteRep.equivariant f)
      g.toLinearMap (DiscreteRep.equivariant g)).symm

/-- `toSmoothDiscrete` sends a discrete representation `X` to `ofDiscreteModule R G X.V`. -/
@[simp] lemma toSmoothDiscrete_obj_obj (X : DiscreteRep.{u, v, w} R G) :
    ((toSmoothDiscrete R G).obj X).obj = ofDiscreteModule R G X.V := (rfl)

/-- `toSmoothDiscrete` sends a morphism `f` to the morphism acting as `f`. -/
@[simp] lemma toSmoothDiscrete_map_hom_hom_apply {X Y : DiscreteRep.{u, v, w} R G} (f : X ⟶ Y)
    (x : X.V) : ((toSmoothDiscrete R G).map f).hom.hom x = f.toLinearMap x := (rfl)

variable {R G} in
/-- On `((toSmoothDiscrete R G).obj X).obj`, the operator of `g` evaluates `X.ρ g`. -/
lemma toSmoothDiscrete_obj_obj_ρ_apply (X : DiscreteRep.{u, v, w} R G) (g : G) (x : X.V) :
    ((toSmoothDiscrete R G).obj X).obj.ρ g x = X.ρ g x := (rfl)

variable {R G} in
/-- The underlying module of `((toSmoothDiscrete R G).obj X).obj` inherits a `Monoid` structure on
`X.V` at instance transparency; in particular this covers
`(TauCeti.SmoothDiscreteTopRep.of R G M).obj.V`. -/
instance instMonoidToSmoothDiscreteObjV (X : DiscreteRep.{u, v, w} R G) [Monoid X.V] :
    Monoid ((toSmoothDiscrete R G).obj X).obj.V :=
  inferInstanceAs (Monoid X.V)

variable {R G} in
/-- The underlying module of `((toSmoothDiscrete R G).obj X).obj` inherits a `CommMonoid` structure
on `X.V` at instance transparency; in particular this covers
`(TauCeti.SmoothDiscreteTopRep.of R G M).obj.V`. -/
instance instCommMonoidToSmoothDiscreteObjV (X : DiscreteRep.{u, v, w} R G) [CommMonoid X.V] :
    CommMonoid ((toSmoothDiscrete R G).obj X).obj.V :=
  inferInstanceAs (CommMonoid X.V)

section Of

variable (M : Type w) [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M] [ContinuousSMul G M]

/-- A discrete `R`-module `M` with continuous `R`- and `G`-actions, bundled as an object of
`TauCeti.DiscreteRep R G`. When `R` carries the discrete topology and
`TauCeti.Topology.Algebra.MulAction.Discrete` is imported, `ContinuousSMul R M` is supplied
automatically by `TauCeti.continuousSMul_of_discreteTopology`. -/
abbrev DiscreteRep.of : DiscreteRep.{u, v, w} R G where
  V := M

/-- The underlying module of `DiscreteRep.of R G M` is `M`. -/
theorem DiscreteRep.of_V : (DiscreteRep.of R G M).V = M := (rfl)

/-- The representation of `DiscreteRep.of R G M` is `Representation.ofDistribMulAction R G M`. -/
theorem DiscreteRep.of_ρ :
    (DiscreteRep.of R G M).ρ = Representation.ofDistribMulAction R G M := (rfl)

/-- A discrete `R`-module `M` with continuous `R`- and `G`-actions, bundled as an object of
`TauCeti.SmoothDiscreteTopRep R G` via `toSmoothDiscrete` and `DiscreteRep.of`. -/
abbrev SmoothDiscreteTopRep.of : SmoothDiscreteTopRep.{u, v, w} R G :=
  (toSmoothDiscrete R G).obj (DiscreteRep.of R G M)

/-- The underlying `TopRep` of `SmoothDiscreteTopRep.of R G M` is `ofDiscreteModule R G M`. -/
theorem SmoothDiscreteTopRep.of_obj :
    (SmoothDiscreteTopRep.of R G M).obj = ofDiscreteModule R G M := (rfl)

/-- The underlying module of `(SmoothDiscreteTopRep.of R G M).obj` is `M`. -/
theorem SmoothDiscreteTopRep.of_V : (SmoothDiscreteTopRep.of R G M).obj.V = M := (rfl)

variable {R G M} in
/-- In `(SmoothDiscreteTopRep.of R G M).obj`, the operator of `g` is the given action
`m ↦ g • m`. -/
@[simp] theorem SmoothDiscreteTopRep.of_obj_ρ_apply (g : G) (m : M) :
    (SmoothDiscreteTopRep.of R G M).obj.ρ g m = g • m := (rfl)

end Of

end CoefficientCategories

/-! ### Restriction to a subgroup -/

section Restriction

variable (R : Type u) [Ring R] [TopologicalSpace R]
  (G : Type v) [Group G] [TopologicalSpace G] (U : Subgroup G)

variable {R G} in
/-- Restriction of a bundled smooth discrete representation to a subgroup, as an object whose
underlying representation is `TopRep.res U.subtype A.obj` at reducible transparency. It is the
object map of `TauCeti.smoothDiscreteResFunctor` by `rfl`, but not at reducible transparency, so
statements that must see the restricted representation (for instance the domain of
`TauCeti.coindTraceHom`) use this abbreviation. -/
abbrev smoothDiscreteResTopRep (A : SmoothDiscreteTopRep.{u, v, w} R G) :
    SmoothDiscreteTopRep.{u, v, w} R U :=
  ⟨TopRep.res (U.subtype : U →* G) A.obj, A.property.res continuous_subtypeVal⟩

/-- Restriction along `U → G` on smooth discrete representations: Mathlib's `TopRep.resFunctor`
along the subgroup inclusion, lifted to the smooth discrete objects since restriction preserves
smoothness (`TauCeti.IsSmoothDiscrete.res`). The body is `@[expose]`d so that other modules see its
object map as `TauCeti.smoothDiscreteResTopRep` and its action on morphisms as that of
`TopRep.resFunctor`, both by `rfl`. -/
@[expose] def smoothDiscreteResFunctor :
    SmoothDiscreteTopRep.{u, v, w} R G ⥤ SmoothDiscreteTopRep.{u, v, w} R U :=
  ObjectProperty.lift _ (smoothDiscreteι R G ⋙ TopRep.resFunctor (U.subtype : U →* G))
    fun A ↦ A.property.res continuous_subtypeVal

/-- Restriction along `U → G` restricts the underlying topological representation. -/
@[simp]
theorem smoothDiscreteResFunctor_obj (A : SmoothDiscreteTopRep.{u, v, w} R G) :
    (smoothDiscreteResFunctor R G U).obj A =
      ⟨TopRep.res (U.subtype : U →* G) A.obj, A.property.res continuous_subtypeVal⟩ :=
  (rfl)

/-- Restriction along `U → G` does not change the underlying map of a morphism. -/
@[simp] lemma smoothDiscreteResFunctor_map_hom_hom_apply
    {A B : SmoothDiscreteTopRep.{u, v, w} R G} (f : A ⟶ B) (x : A.obj.V) :
    ((smoothDiscreteResFunctor R G U).map f).hom.hom x = f.hom.hom x := (rfl)

end Restriction

/-! ### The equivalence of coefficient categories -/

/-- The underlying module of a smooth discrete object is discrete. This is what lets the object
map of `TauCeti.ofSmoothDiscrete` below build a `TauCeti.DiscreteRep` on it, and what downstream
constructions on smooth discrete objects use to treat their modules as discrete. -/
instance instDiscreteTopologyOfSmoothDiscrete {R : Type u} [Ring R] [TopologicalSpace R]
    {G : Type v} [Monoid G] [TopologicalSpace G] (X : SmoothDiscreteTopRep.{u, v, w} R G) :
    DiscreteTopology X.obj.V :=
  X.property.discreteTopology

/-- The derived action on a smooth discrete object is continuous. -/
local instance instContinuousSMulOfSmoothDiscrete {R : Type u} [Ring R] [TopologicalSpace R]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : SmoothDiscreteTopRep.{u, v, w} R G) : ContinuousSMul G X.obj.V :=
  X.property.continuousSMul

section CoefficientEquivalence

variable (R : Type u) [Ring R] [TopologicalSpace R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The dictionary coming back, as a functor: a smooth discrete object goes to its underlying
module, with the action read off from its operators by `TopRep.distribMulAction`. -/
@[expose] def ofSmoothDiscrete :
    SmoothDiscreteTopRep.{u, v, w} R G ⥤ DiscreteRep.{u, v, w} R G where
  obj X := { V := X.obj.V }
  map φ := φ.hom.hom.toIntertwiningMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `ofSmoothDiscrete` keeps the underlying module of a smooth discrete representation. -/
@[simp] lemma ofSmoothDiscrete_obj_V (X : SmoothDiscreteTopRep.{u, v, w} R G) :
    ((ofSmoothDiscrete R G).obj X).V = X.obj.V := (rfl)

/-- `ofSmoothDiscrete` sends a morphism `φ` to its underlying linear map. -/
@[simp] lemma ofSmoothDiscrete_map_toLinearMap_apply {X Y : SmoothDiscreteTopRep.{u, v, w} R G}
    (φ : X ⟶ Y) (x : X.obj.V) :
    ((ofSmoothDiscrete R G).map φ).toLinearMap x = φ.hom.hom x := (rfl)

/-- `ofSmoothDiscrete` sends a morphism `φ` to its underlying linear map, as an equality of
linear maps. -/
lemma ofSmoothDiscrete_map_toLinearMap {X Y : SmoothDiscreteTopRep.{u, v, w} R G}
    (φ : X ⟶ Y) :
    ((ofSmoothDiscrete R G).map φ).toLinearMap = φ.hom.hom.toLinearMap := (rfl)

/-- The action carried by the module read off a smooth discrete object is the object's own
action. -/
@[simp] lemma ofSmoothDiscrete_obj_smul (X : SmoothDiscreteTopRep.{u, v, w} R G) (g : G)
    (x : ((ofSmoothDiscrete R G).obj X).V) : g • x = X.obj.ρ g x := (rfl)

/-- `ofSmoothDiscrete` keeps the action of a smooth discrete representation.

This is not a simp lemma: simp already proves it from `ofSmoothDiscrete_obj_smul`. -/
lemma ofSmoothDiscrete_obj_ρ_apply (X : SmoothDiscreteTopRep.{u, v, w} R G) (g : G)
    (x : ((ofSmoothDiscrete R G).obj X).V) : ((ofSmoothDiscrete R G).obj X).ρ g x = X.obj.ρ g x :=
  (rfl)

/-- **The dictionary is an equivalence of categories** between the discrete `G`-modules with
continuous `G`-action and the smooth discrete objects of `TopRep R G`. It is the identity on
underlying modules in both directions, the action being read off by `TopRep.distribMulAction`, so
every component of the unit and of the counit is an identity morphism. -/
@[expose, simps! functor inverse unitIso_hom_app unitIso_inv_app counitIso_hom_app
  counitIso_inv_app]
def discreteRepEquivSmoothTopRep :
    DiscreteRep.{u, v, w} R G ≌ SmoothDiscreteTopRep.{u, v, w} R G where
  functor := toSmoothDiscrete R G
  inverse := ofSmoothDiscrete R G
  -- Both round trips return the module, or the object, they started from, so every component is
  -- an identity morphism and naturality is the dictionary's own morphism laws at a point.
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun _ ↦
    Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
  counitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun _ ↦
    ObjectProperty.hom_ext _ (TopRep.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl))

/-- `toSmoothDiscrete` is an equivalence of categories, with inverse `ofSmoothDiscrete`. -/
instance isEquivalence_toSmoothDiscrete : (toSmoothDiscrete.{u, v, w} R G).IsEquivalence :=
  (discreteRepEquivSmoothTopRep R G).isEquivalence_functor

/-- `ofSmoothDiscrete` is an equivalence of categories, with inverse `toSmoothDiscrete`. -/
instance isEquivalence_ofSmoothDiscrete : (ofSmoothDiscrete.{u, v, w} R G).IsEquivalence :=
  (discreteRepEquivSmoothTopRep R G).isEquivalence_inverse

/-- Applying `toSmoothDiscrete` and then `ofSmoothDiscrete` returns the original discrete
representation on the nose. -/
lemma ofSmoothDiscrete_toSmoothDiscrete_obj (X : DiscreteRep.{u, v, w} R G) :
    (ofSmoothDiscrete R G).obj ((toSmoothDiscrete R G).obj X) = X := (rfl)

end CoefficientEquivalence

/-! ### The smooth discrete subcategory is proper -/

section NotSmooth

/-- An object of `TopRep R G` whose underlying module is discrete need not be smooth. Here the
two-element group `(ZMod 3)ˣ` acts on the discrete module `ZMod 3` by multiplication, so the
stabilizer of `1` is the singleton `{1}`; giving the group the indiscrete topology `⊤`, whose only
open sets are `∅` and the whole group, makes that singleton non-open. The statement names that
topology explicitly: it is not the topology `(ZMod 3)ˣ` has as the unit group of the discrete ring
`ZMod 3`, for which the same object is smooth. This is why the dictionary above has the discrete
`G`-modules *with continuous `G`-action* as its source, and it is what the hypothesis
`ContinuousSMul G M` of `TauCeti.ofDiscreteModule_isSmoothDiscrete` rules out. Stating it needs
`TauCeti.ofDiscreteModule` to be available without that hypothesis, which is why the hypothesis
sits on the results that use it rather than on the construction. -/
lemma not_isSmoothDiscrete_ofDiscreteModule_units_zmod :
    ¬ @IsSmoothDiscrete ℤ _ _ (ZMod 3)ˣ _ ⊤ (ofDiscreteModule ℤ (ZMod 3)ˣ (ZMod 3)) := by
  let : TopologicalSpace (ZMod 3)ˣ := ⊤
  intro h
  have hopen := h.stabilizer_isOpen (1 : ZMod 3)
  simp only [ofDiscreteModule_ρ_apply_apply] at hopen
  rcases (TopologicalSpace.isOpen_top_iff _).1 hopen with h₀ | h₁
  · exact Set.eq_empty_iff_forall_notMem.1 h₀ 1 (one_smul _ _)
  · have hneg : (-1 : (ZMod 3)ˣ) • (1 : ZMod 3) = 1 := Set.eq_univ_iff_forall.1 h₁ (-1)
    revert hneg
    decide

end NotSmooth

end TauCeti
