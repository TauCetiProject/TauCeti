/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Basic
import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.FiberBundle.GroupCocycle
import TauCeti.Topology.Homotopy.Covering
import TauCeti.Topology.SeparatedMap

/-!
# Coverings of simply connected spaces are homeomorphisms

A covering map `p : E → X` of a simply connected space `X` is a homeomorphism when its total
space `E` is path-connected, or when `E` is connected and `X` is locally path-connected. This file
proves these two forms, by the two classical arguments. Connectedness of `E` alone does not
suffice without the local hypothesis on `X`.

* *Path lifting.* If `E` is path-connected, `p` is injective, because a path joining two points
  of a fibre projects to a null-homotopic loop (`IsCoveringMap.injective`), and surjective, because
  its range is clopen (`IsCoveringMap.surjective`). A bijective covering map is a homeomorphism.
  This is `IsCoveringMap.isHomeomorph`; it needs no local hypothesis on `X`.
* *The lifting criterion.* If `X` is moreover locally path-connected, it is enough for `E` to be
  connected. By the lifting criterion `IsCoveringMap.existsUnique_continuousMap_lifts`, the
  identity of `X` lifts through `p` to a continuous map `s : X → E` with a prescribed value `e₀` at
  `p e₀`. Then `s` is a continuous section of `p`
  (`IsCoveringMap.exists_rightInverse_of_simplyConnectedSpace`), and `s ∘ p` and the identity of
  `E` are two lifts of `p` through `p` that agree at `e₀`, so they are equal by uniqueness of lifts
  (`IsSeparatedMap.leftInverse_of_rightInverse`): the section `s` is a two-sided inverse of `p`.
  This is `IsCoveringMap.isHomeomorph_of_connectedSpace`.

Neither form assumes the total space simply connected. They are how a connected covering group or
connected homogeneous covering of a simply connected space is shown to be trivial; see
`TauCeti.Topology.Algebra.GroupAction.Covering` for orbit maps.

A two-chart cocycle on such a base therefore splits: a continuous function `g` on the intersection
of two open sets covering a simply connected, locally path-connected space, with values in a totally
disconnected group, has the form `-a + b` with `a` and `b` continuous on the two sets
(`IsOpen.exists_continuousOn_eq_add_of_simplyConnectedSpace`). These functions are locally constant,
so the group may be taken discrete. Then `g` is the transition function of a covering space which is
trivial over each of the two sets, and a global section of it, read in the two charts, gives `a` and
`b`.

## Main results

* `IsCoveringMap.exists_rightInverse_of_simplyConnectedSpace`: a covering map of a simply
  connected, locally path-connected space has a continuous section through every point of its total
  space.
* `IsCoveringMap.isHomeomorph`: a covering map from a path-connected space to a simply connected
  space is a homeomorphism.
* `IsCoveringMap.isHomeomorph_of_connectedSpace`: a covering map from a connected space to a
  simply connected, locally path-connected space is a homeomorphism.
* `IsOpen.exists_continuousOn_eq_add_of_simplyConnectedSpace`: a continuous function to a
  totally disconnected group on the intersection of two open sets covering a simply connected,
  locally path-connected space splits.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.3,
  Propositions 1.33 (the lifting criterion) and 1.34 (unique lifting).
-/

public section

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- **A covering map from a path-connected space to a simply connected space is a
homeomorphism.** -/
protected theorem isHomeomorph [PathConnectedSpace E] [SimplyConnectedSpace X]
    (hp : IsCoveringMap p) : IsHomeomorph p :=
  ⟨hp.continuous, hp.isOpenMap, hp.injective, hp.surjective⟩

/-- A covering map of a simply connected, locally path-connected space has a continuous section
through every point of its total space. -/
theorem exists_rightInverse_of_simplyConnectedSpace [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (hp : IsCoveringMap p) (e₀ : E) :
    ∃ s : X → E, Continuous s ∧ Function.RightInverse s p ∧ s (p e₀) = e₀ := by
  obtain ⟨s, ⟨hs₀, hs⟩, -⟩ := hp.existsUnique_continuousMap_lifts (ContinuousMap.id X) (p e₀) e₀
    (ContinuousMap.id_apply _).symm
  exact ⟨s, s.continuous, congrFun (hs.trans (ContinuousMap.coe_id X)), hs₀⟩

/-- **A covering map from a connected space to a simply connected, locally path-connected space
is a homeomorphism.** Its inverse is the lift of the identity of the base through the covering
map. The total space need not be simply connected. -/
theorem isHomeomorph_of_connectedSpace [ConnectedSpace E] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (hp : IsCoveringMap p) : IsHomeomorph p := by
  obtain ⟨e₀⟩ := ‹ConnectedSpace E›.toNonempty
  obtain ⟨s, hs, hsec, -⟩ := hp.exists_rightInverse_of_simplyConnectedSpace e₀
  exact hp.isSeparatedMap.isHomeomorph_of_rightInverse hp.isLocalHomeomorph.isLocallyInjective
    hp.continuous hs hsec

end IsCoveringMap

open Bundle MulOpposite Multiplicative Set TauCeti Topology in
/-- The splitting theorem `IsOpen.exists_continuousOn_eq_add_of_simplyConnectedSpace` for locally
constant functions, without a topology on the group. -/
private theorem IsOpen.exists_eventually_eq_add_of_simplyConnectedSpace {X A : Type*}
    [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [AddGroup A]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {g : X → A}
    (hg : ∀ x ∈ U ∩ V, ∀ᶠ y in 𝓝 x, g y = g x) :
    ∃ a b : X → A, (∀ x ∈ U, ∀ᶠ y in 𝓝 x, a y = a x) ∧ (∀ x ∈ V, ∀ᶠ y in 𝓝 x, b y = b x) ∧
      ∀ x ∈ U ∩ V, b x = a x + g x := by
  classical
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  have hg : ContinuousOn g (U ∩ V) := fun x hx ↦
    (Filter.EventuallyEq.continuousAt (hg x hx)).continuousWithinAt
  -- The transition functions: `g` from `U` to `V`, and `-g` back, acting by right translations.
  let τ : Bool → Bool → X → A
    | false, true => g
    | true, false => -g
    | _, _ => 0
  let c : Bool → Bool → X → (Multiplicative A)ᵐᵒᵖ := fun i j x ↦ op (ofAdd (τ i j x))
  let W : Bool → Set X := fun i ↦ cond i V U
  have hW : ∀ i, IsOpen (W i) := Bool.rec hU hV
  have hc : ∀ i j k x, x ∈ W i ∩ W j ∩ W k → c j k x * c i j x = c i k x := fun i j k x _ ↦ by
    cases i <;> cases j <;> cases k <;> simp [c, τ]
  have hτ : ∀ i j, ContinuousOn (τ i j) (W i ∩ W j) := by
    rintro (_ | _) (_ | _)
    exacts [continuousOn_const, hg, (hg.mono (inter_comm V U).subset).neg, continuousOn_const]
  have hindex : ∀ x, x ∈ W (decide (x ∉ U)) := fun x ↦ by
    by_cases hx : x ∈ U
    · simp [W, hx]
    · simpa [W, hx] using (hUV.ge (mem_univ x)).resolve_left hx
  -- The covering space which is trivial over `U` and over `V`, with these transition functions.
  let Z := fiberBundleCoreOfGroupCocycle W c hc (Multiplicative A) hW _ hindex fun i j ↦
    (continuous_op.comp continuous_ofAdd).comp_continuousOn (hτ i j)
  have hbase : ∀ i, (Z.localTriv i).baseSet = W i :=
    fiberBundleCoreOfGroupCocycle_localTriv_baseSet W c hc _ hW _ hindex _
  have hchange : ∀ x ∈ U ∩ V, ∀ v,
      (Z.localTriv false).coordChange (Z.localTriv true) x v = c false true x • v := fun x hx ↦
    fiberBundleCoreOfGroupCocycle_localTriv_coordChange W c hc _ hW _ hindex _ false true hx
  have cov : IsCoveringMap (π (Multiplicative A) Z.Fiber) := FiberBundle.isCoveringMap
  -- It has a global section `l`; the functions `a` and `b` are `l` read in the two charts.
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨l, hl, hlx, -⟩ :=
    cov.exists_rightInverse_of_simplyConnectedSpace ⟨x₀, (1 : Multiplicative A)⟩
  have hproj : ∀ x, Z.proj (l x) = x := hlx
  have hmem : ∀ i, ∀ x ∈ W i, Z.proj (l x) ∈ (Z.localTriv i).baseSet := fun i x hx ↦ by
    rwa [hbase, hproj]
  have hchart : ∀ i, ContinuousOn (fun x ↦ toAdd (Z.localTriv i (l x)).2) (W i) := fun i ↦
    continuous_toAdd.comp_continuousOn <| continuous_snd.comp_continuousOn <|
      (Z.localTriv i).continuousOn.comp hl.continuousOn fun x hx ↦
        (Z.localTriv i).mem_source.2 (hmem i x hx)
  have hconst : ∀ i, ∀ x ∈ W i, ∀ᶠ y in 𝓝 x,
      toAdd (Z.localTriv i (l y)).2 = toAdd (Z.localTriv i (l x)).2 := fun i x hx ↦
    (hchart i).eventually_eq_of_locallyConnectedSpace ((hW i).mem_nhds hx)
  refine ⟨_, _, hconst false, hconst true, fun x hx ↦ ?_⟩
  have h := (Z.localTriv false).coordChange_apply_snd (Z.localTriv true) (hmem false x hx.1)
  rw [hproj, hchange x hx] at h
  rw [← h]
  simp [c, τ]

open Set Topology in
/-- Let two open sets `U` and `V` cover a simply connected, locally path-connected space, and let
`g` be a function to a totally disconnected group which is continuous on `U ∩ V`. Then there are `a`
continuous on `U` and `b` continuous on `V` with `b = a + g` on `U ∩ V`. The addition of the group
need not be continuous. All three functions are locally constant on these sets. -/
theorem IsOpen.exists_continuousOn_eq_add_of_simplyConnectedSpace {X A : Type*}
    [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [AddGroup A]
    [TopologicalSpace A] [TotallyDisconnectedSpace A] {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) {g : X → A} (hg : ContinuousOn g (U ∩ V)) :
    ∃ a b : X → A, ContinuousOn a U ∧ ContinuousOn b V ∧ ∀ x ∈ U ∩ V, b x = a x + g x := by
  obtain ⟨a, b, ha, hb, hab⟩ := hU.exists_eventually_eq_add_of_simplyConnectedSpace hV hUV
    fun x hx ↦ hg.eventually_eq_of_locallyConnectedSpace ((hU.inter hV).mem_nhds hx)
  have key {f : X → A} {W : Set X} (hf : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, f y = f x) : ContinuousOn f W :=
    fun x hx ↦ (Filter.EventuallyEq.continuousAt (hf x hx)).continuousWithinAt
  exact ⟨a, b, key ha, key hb, hab⟩
