/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.Topology.Connected.Unicoherent.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ZMod

/-!
# Simply connected spaces are unicoherent

A simply connected, locally path-connected space is unicoherent
(`SimplyConnectedSpace.unicoherentSpace`). No separation axiom is assumed. For example, `ℝ` and `ℂ`
are unicoherent.

The reason is that a locally constant function `g` on the intersection of two open sets covering
such a space, with values in a discrete group, has the form `-a + b` with `a` and `b` locally
constant on the two sets (`TauCeti.exists_continuousOn_eq_add_of_simplyConnectedSpace`): `g` is
the transition function of a covering space which is trivial over each of the two sets, and this
covering space has a global section.

## Tags

unicoherent, simply connected, covering space
-/

public section

open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- Let two open sets `U` and `V` cover a simply connected, locally path-connected space, and let
`g` be a function to a discrete group which is locally constant on `U ∩ V`. Then there are `a`
locally constant on `U` and `b` locally constant on `V` with `b = a + g` on `U ∩ V`. -/
theorem exists_continuousOn_eq_add_of_simplyConnectedSpace {A : Type*} [AddGroup A]
    [TopologicalSpace A] [DiscreteTopology A] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) {g : X → A} (hg : ContinuousOn g (U ∩ V)) :
    ∃ a b : X → A, ContinuousOn a U ∧ ContinuousOn b V ∧ ∀ x ∈ U ∩ V, b x = a x + g x := by
  classical
  -- The transition functions: `g` from `U` to `V`, and `-g` back.
  let τ : Bool → Bool → X → A
    | false, true => g
    | true, false => -g
    | _, _ => 0
  have hτ : ∀ i j, ContinuousOn (τ i j) (cond i V U ∩ cond j V U) := by
    rintro (_ | _) (_ | _)
    exacts [continuousOn_const, hg, (hg.mono (inter_comm V U).subset).neg, continuousOn_const]
  -- The covering space which is trivial over `U` and over `V`, with these transition functions.
  let Z : FiberBundleCore Bool X A :=
    { baseSet := fun i ↦ cond i V U
      isOpen_baseSet := Bool.rec hU hV
      indexAt := fun x ↦ decide (x ∉ U)
      mem_baseSet_at := fun x ↦ by
        by_cases hx : x ∈ U
        · simp [hx]
        · simpa [hx] using (hUV.ge (mem_univ x)).resolve_left hx
      coordChange := fun i j x v ↦ v + τ i j x
      coordChange_self := fun i x _ v ↦ by cases i <;> simp [τ]
      continuousOn_coordChange := fun i j ↦
        continuousOn_snd.add ((hτ i j).comp continuousOn_fst fun p hp ↦ hp.1)
      coordChange_comp := fun i j k x _ v ↦ by
        cases i <;> cases j <;> cases k <;> simp [τ, add_assoc] }
  have cov : IsCoveringMap Z.proj := IsCoveringMap.mk _ (fun _ ↦ A)
    (fun x ↦ Z.localTriv (Z.indexAt x)) Z.mem_baseSet_at
  -- It has a global section `l`; the functions `a` and `b` are `l` read in the two charts.
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨l, ⟨-, hl⟩, -⟩ :=
    cov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀ ⟨x₀, (0 : A)⟩ rfl
  have hlx : ∀ x, (l x).proj = x := congrFun hl
  have hchart : ∀ i, ContinuousOn (fun x ↦ (Z.localTriv i (l x)).2) (cond i V U) := fun i ↦
    continuousOn_snd.comp ((Z.localTriv i).continuousOn.comp l.continuous.continuousOn
      fun x hx ↦ (Z.localTriv i).mem_source.2 (by rwa [← hlx x] at hx)) (mapsTo_univ _ _)
  refine ⟨_, _, hchart false, hchart true, fun x hx ↦ ?_⟩
  rw [← hlx x] at hx
  have h := Z.coordChange_comp (Z.indexAt (l x).proj) false true (l x).proj
    ⟨⟨Z.mem_baseSet_at _, hx.1⟩, hx.2⟩ (l x).snd
  exact h.symm.trans (congrArg (fun y ↦ (Z.localTriv false (l x)).2 + g y) (hlx x))

/-- A simply connected, locally path-connected space is unicoherent. -/
instance (priority := 100) _root_.SimplyConnectedSpace.unicoherentSpace : UnicoherentSpace X :=
  .of_forall_exists_continuousOn_eq_add (A := ZMod 2) fun _ _ hU hV hUV _ hg ↦
    exists_continuousOn_eq_add_of_simplyConnectedSpace hU hV hUV hg

end TauCeti
