/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Separation.Basic

/-!
# Total disconnectedness of discrete sets and of a universe lift

A discrete set is totally disconnected, since a preconnected discrete set has at most one point.
In a `T₁` space every finite set is discrete (`Set.Finite.isDiscrete`), which is how a finite
ω-limit set is shown to be a single point. Likewise a continuous map from a preconnected space to a
discrete space is constant, so it is the constant map at its limit along any nontrivial filter
(`Continuous.eq_const_of_tendsto`). In a totally disconnected space every connected component is
a single point, so the projection to the connected components is injective
(`ConnectedComponents.mk_injective`). A space that acts faithfully on a totally disconnected space
with continuous orbit maps is totally disconnected
(`TotallyDisconnectedSpace.of_continuous_smul`). More generally an injective family of maps
into a totally disconnected space with continuous evaluations has a totally disconnected
parameter space (`TotallyDisconnectedSpace.of_injective_continuous_apply`).

The universe lift `ULift X` of a topological space embeds into `X` via `ULift.down`
(`Topology.IsEmbedding.uliftDown`), so it is totally disconnected when `X` is. Mathlib records the
analogous transport for compactness (`ULift.compactSpace`) and the separation axioms; this instance
completes the profinite instance stack on `ULift X`, which the universal properties of free
pro-`p` groups need when a target group has to be lifted to the universe of the generating set.
-/

public section

universe u v

/-- **A discrete set is totally disconnected.** -/
theorem IsDiscrete.isTotallyDisconnected {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsDiscrete s) : IsTotallyDisconnected s := fun _t hts ht ↦
  ht.isDiscrete_iff_subsingleton.1 (hs.mono hts)

open Filter Topology in
/-- **A continuous map from a preconnected space to a discrete space is constant at its limit.** If
it tends to `x` along a nontrivial filter, then it is the constant map at `x`. -/
theorem Continuous.eq_const_of_tendsto {X Y : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] [DiscreteTopology Y] {f : X → Y} (hf : Continuous f) {l : Filter X}
    [l.NeBot] {y : Y} (h : Tendsto f l (𝓝 y)) : f = Function.const X y :=
  funext fun x => tendsto_const_nhds_iff.1 <|
    h.congr fun x' => hf.isConst_of_preconnectedSpace x' x

/-- On a totally disconnected space every connected component is a single point, so the projection
to the connected components is injective. -/
theorem ConnectedComponents.mk_injective {X : Type*} [TopologicalSpace X]
    [TotallyDisconnectedSpace X] :
    Function.Injective (ConnectedComponents.mk : X → ConnectedComponents X) := fun x y h ↦ by
  simpa using ConnectedComponents.coe_eq_coe.1 h

/-- An injective family of maps into a totally disconnected space with continuous evaluations
has a totally disconnected parameter space. -/
theorem TotallyDisconnectedSpace.of_injective_continuous_apply {G X M : Type*}
    [TopologicalSpace G] [TopologicalSpace M] [TotallyDisconnectedSpace M]
    (f : G → X → M) (hf : Function.Injective f)
    (hcont : ∀ x : X, Continuous fun g ↦ f g x) : TotallyDisconnectedSpace G :=
  ⟨isTotallyDisconnected_of_image (continuous_pi hcont).continuousOn hf
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

/-- If `G` acts faithfully on a totally disconnected space `M` and every orbit map `g ↦ g • x` is
continuous, then `G` is totally disconnected. -/
theorem TotallyDisconnectedSpace.of_continuous_smul {G M : Type*} [TopologicalSpace G]
    [TopologicalSpace M] [SMul G M] [FaithfulSMul G M] [TotallyDisconnectedSpace M]
    (hcont : ∀ x : M, Continuous fun g : G ↦ g • x) : TotallyDisconnectedSpace G :=
  .of_injective_continuous_apply (fun g x ↦ g • x)
    (fun _ _ h ↦ FaithfulSMul.eq_of_smul_eq_smul (congrFun h)) hcont

/-- The universe lift of a totally disconnected space is totally disconnected. -/
instance ULift.totallyDisconnectedSpace {X : Type u} [TopologicalSpace X]
    [TotallyDisconnectedSpace X] : TotallyDisconnectedSpace (ULift.{v} X) :=
  Topology.IsEmbedding.uliftDown.isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
