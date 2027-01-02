/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import TauCeti.Topology.Connected.Unicoherent.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.Connected.Unicoherent.Cocycle

/-!
# Products of unicoherent spaces

The product of two unicoherent, locally connected spaces is unicoherent. No separation axiom is
assumed.

This follows from a theorem on cocycles which does not mention unicoherence. Let `G` be a totally
disconnected topological group. A continuous function `g` to `G` on the intersection of two open
sets `U` and `V` covering a space is a cocycle of the cover, and it is a coboundary if `b = a + g`
on `U ∩ V` for some `a` continuous on `U` and `b` continuous on `V`. If all these cocycles are
coboundaries on `X` and on `Y`, and `Y` is locally connected, then they are coboundaries on
`X × Y`. The group need not be commutative, and nothing else is assumed of `X`.

Local connectedness of `Y` cannot be dropped in the theorem on cocycles. On the Sorgenfrey line `S`,
two disjoint closed sets are separated by an open and closed set, so all cocycles are coboundaries.
On `S × S`, let `U` be the complement of the points `(t, -t)` with `t` irrational, `V` the
complement of those with `t` rational, and let `g (x, y)`, with values in `ZMod 2`, be `1` if
`2 ^ (2 * n) ≤ x + y < 2 ^ (2 * n + 1)` for an integer `n`, and `0` otherwise. By the Baire category
theorem this cocycle is not a coboundary.

In the theorem on unicoherent spaces, local connectedness cannot be dropped for both factors. Let
`T` be the union of the unit circle and a ray `t ↦ (1 + exp (-t)) * exp (t * I)`, `t ≥ 0`, that
winds towards it, and let `ρ` be the radial projection of `T` onto the circle. Then `T` is
unicoherent. But the two sets of points `(x, y)` of `T × T` for which `ρ x / ρ y` lies in the closed
upper, respectively lower, half-circle are closed and connected, they cover `T × T`, and their
intersection is not connected, since `ρ x / ρ y` takes exactly the values `1` and `-1` on it.

## Main statements

* `IsOpen.exists_continuousOn_eq_add_prod`: for a totally disconnected topological group `G` and a
  locally connected space `Y`, if every `G`-valued cocycle of a cover by two open sets is a
  coboundary on `X` and on `Y`, then the same holds on `X × Y`.
* `TauCeti.UnicoherentSpace.prod`: the product of two unicoherent, locally connected spaces is
  unicoherent.

## References

* S. Eilenberg, _Transformations continues en circonférence et la topologie du plan_, Fund. Math. 26
  (1936), 61–112, Théorème 5 (the analogue for maps to the circle, on metric spaces)
* K. Kuratowski, _Topology_, Volume II, Academic Press, 1968, §57, I, Theorem 4

The results of this file are adapted from an earlier Lean development by Paulo Duarte.

## Tags

unicoherent, product, locally connected, cocycle, coboundary
-/

public section

open Set Topology TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

section Cocycle

variable {G : Type*} [LocallyConnectedSpace Y] [AddGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [TotallyDisconnectedSpace G] {U V : Set (X × Y)} {g : X × Y → G}

/-- Let `b = a + g` be a splitting of a cocycle `g` on `X × Y` such that `a` and `b` are continuous
in the second variable. If every component of `Y` contains a point `y₀` such that `a` and `b` are
continuous on the slice `y = y₀`, then `a` and `b` are continuous. -/
private theorem continuousOn_and_continuousOn_of_eq_add {a b : X × Y → G} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) (hg : ContinuousOn g (U ∩ V))
    (hab : ∀ z ∈ U ∩ V, b z = a z + g z)
    (ha : ∀ z ∈ U, ContinuousAt (fun y ↦ a (z.fst, y)) z.snd)
    (hb : ∀ z ∈ V, ContinuousAt (fun y ↦ b (z.fst, y)) z.snd)
    (h : ∀ x y, ∃ y₀ ∈ connectedComponent y,
      ((x, y₀) ∈ U → ContinuousAt (fun x' ↦ a (x', y₀)) x) ∧
        ((x, y₀) ∈ V → ContinuousAt (fun x' ↦ b (x', y₀)) x)) :
    ContinuousOn a U ∧ ContinuousOn b V := by
  have hiff {z : X × Y} (hzU : z ∈ U) (hzV : z ∈ V) : ContinuousAt a z ↔ ContinuousAt b z := by
    have hmem := (hU.inter hV).mem_nhds ⟨hzU, hzV⟩
    have hgz := hg.continuousAt hmem
    rw [continuousAt_congr (Filter.eventuallyEq_of_mem hmem hab)]
    exact ⟨fun h ↦ h.add hgz, fun h ↦
      (h.sub hgz).congr (.of_forall fun _ ↦ add_sub_cancel_right _ _)⟩
  -- For fixed `x`, the set of `y` such that the splitting is continuous at `(x, y)` is open and
  -- closed.
  let Q (x : X) (y : Y) : Prop :=
    ((x, y) ∈ U → ContinuousAt a (x, y)) ∧ ((x, y) ∈ V → ContinuousAt b (x, y))
  have hQU {x : X} {y : Y} (hy : (x, y) ∈ U) : Q x y ↔ ContinuousAt a (x, y) :=
    ⟨fun h ↦ h.1 hy, fun h ↦ ⟨fun _ ↦ h, fun hyV ↦ (hiff hy hyV).1 h⟩⟩
  have hQV {x : X} {y : Y} (hy : (x, y) ∈ V) : Q x y ↔ ContinuousAt b (x, y) :=
    ⟨fun h ↦ h.2 hy, fun h ↦ ⟨fun hyU ↦ (hiff hyU hy).2 h, fun _ ↦ h⟩⟩
  have ha' {x : X} {y : Y} (hy : (x, y) ∈ U) :=
    (Filter.eventually_of_mem (hU.mem_nhds hy) ha).eventually_continuousAt_prodMk_iff
  have hb' {x : X} {y : Y} (hy : (x, y) ∈ V) :=
    (Filter.eventually_of_mem (hV.mem_nhds hy) hb).eventually_continuousAt_prodMk_iff
  have hQ (x : X) : IsLocallyConstant (Q x) := (IsLocallyConstant.iff_eventually_eq _).2 fun y ↦ by
    obtain hy | hy := hUV.ge (mem_univ (x, y))
    · filter_upwards [ha' hy, (hU.preimage (.prodMk_right x)).mem_nhds hy] with y' h h'
      rw [hQU h', hQU hy, h, (ha' hy).self_of_nhds]
    · filter_upwards [hb' hy, (hV.preimage (.prodMk_right x)).mem_nhds hy] with y' h h'
      rw [hQV h', hQV hy, h, (hb' hy).self_of_nhds]
  have hall (x : X) (y : Y) : Q x y := by
    obtain ⟨y₀, hy₀, hU₀, hV₀⟩ := h x y
    rw [(hQ x).apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent
      hy₀]
    exact ⟨fun h ↦ (ha' h).self_of_nhds.2 (hU₀ h), fun h ↦ (hb' h).self_of_nhds.2 (hV₀ h)⟩
  exact ⟨continuousOn_of_forall_continuousAt fun ⟨x, y⟩ ↦ (hall x y).1,
    continuousOn_of_forall_continuousAt fun ⟨x, y⟩ ↦ (hall x y).2⟩

/-- **Cocycles on a product.** Let `G` be a totally disconnected topological group and `Y` a locally
connected space. Suppose that on `X` and on `Y`, for every two open sets `U` and `V` covering the
space, every function `g` to `G` that is continuous on `U ∩ V` satisfies `b = a + g` on `U ∩ V` for
some `a` continuous on `U` and `b` continuous on `V`. Then the same holds on `X × Y`. The group need
not be commutative. -/
theorem IsOpen.exists_continuousOn_eq_add_prod (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hg : ContinuousOn g (U ∩ V))
    (hX : ∀ U V : Set X, IsOpen U → IsOpen V → U ∪ V = univ → ∀ g : X → G,
      ContinuousOn g (U ∩ V) → ∃ a b : X → G, ContinuousOn a U ∧ ContinuousOn b V ∧
        ∀ x ∈ U ∩ V, b x = a x + g x)
    (hY : ∀ U V : Set Y, IsOpen U → IsOpen V → U ∪ V = univ → ∀ g : Y → G,
      ContinuousOn g (U ∩ V) → ∃ a b : Y → G, ContinuousOn a U ∧ ContinuousOn b V ∧
        ∀ y ∈ U ∩ V, b y = a y + g y) :
    ∃ a b : X × Y → G, ContinuousOn a U ∧ ContinuousOn b V ∧ ∀ z ∈ U ∩ V, b z = a z + g z := by
  classical
  have hh (y : Y) : Continuous fun x : X ↦ (x, y) := .prodMk_left y
  have hv (x : X) : Continuous fun y : Y ↦ (x, y) := .prodMk_right x
  -- Split `g` on every slice `y = const` and on every slice `x = const`.
  choose a₀ b₀ ha₀ hb₀ hab₀ using fun y ↦ hX _ _ (hU.preimage (hh y)) (hV.preimage (hh y))
    (by rw [← preimage_union, hUV, preimage_univ]) _
    (hg.comp (hh y).continuousOn (mapsTo_preimage _ (U ∩ V)))
  choose a₁ b₁ ha₁ hb₁ hab₁ using fun x ↦ hY _ _ (hU.preimage (hv x)) (hV.preimage (hv x))
    (by rw [← preimage_union, hUV, preimage_univ]) _
    (hg.comp (hv x).continuousOn (mapsTo_preimage _ (U ∩ V)))
  -- Choose a point `c q` in every component `q` of `Y`. On each slice `x = const`, add a constant
  -- `k x q` on `q`, so that the splitting agrees with that of the slice `y = c q` at `(x, c q)`.
  obtain ⟨c, hc⟩ := (ConnectedComponents.surjective_coe (X := Y)).hasRightInverse
  let k (x : X) (q : ConnectedComponents Y) : G :=
    if (x, c q) ∈ U then a₀ (c q) x - a₁ x (c q) else b₀ (c q) x - b₁ x (c q)
  have hkU {x q} (h : (x, c q) ∈ U) : k x q + a₁ x (c q) = a₀ (c q) x := by simp [k, h]
  have hkV {x q} (h : (x, c q) ∈ V) : k x q + b₁ x (c q) = b₀ (c q) x := by
    by_cases hxU : (x, c q) ∈ U
    · simp [hab₀ _ _ ⟨hxU, h⟩, hab₁ _ _ ⟨hxU, h⟩, ← add_assoc, hkU hxU]
    · simp [k, hxU]
  have hk (x : X) : Continuous fun y : Y ↦ k x y :=
    (continuous_of_discreteTopology (f := k x)).comp ConnectedComponents.continuous_coe
  have hab : ∀ z ∈ U ∩ V, k z.fst z.snd + b₁ z.fst z.snd = k z.fst z.snd + a₁ z.fst z.snd + g z :=
    fun ⟨x, y⟩ hz ↦ by simp [hab₁ x y hz, add_assoc]
  have hU₀ (x : X) (y : Y) (h : (x, c y) ∈ U) :
      ContinuousAt (fun x' ↦ k x' (c y) + a₁ x' (c y)) x := by
    have hW := (hU.preimage (hh (c y))).mem_nhds h
    refine ((ha₀ (c y)).continuousAt hW).congr ?_
    filter_upwards [hW] with x' hx' using by simpa [hc y] using (hkU hx').symm
  have hV₀ (x : X) (y : Y) (h : (x, c y) ∈ V) :
      ContinuousAt (fun x' ↦ k x' (c y) + b₁ x' (c y)) x := by
    have hW := (hV.preimage (hh (c y))).mem_nhds h
    refine ((hb₀ (c y)).continuousAt hW).congr ?_
    filter_upwards [hW] with x' hx' using by simpa [hc y] using (hkV hx').symm
  have ⟨ha, hb⟩ := continuousOn_and_continuousOn_of_eq_add hU hV hUV hg hab
    (fun ⟨x, y⟩ hz ↦ (hk x).continuousAt.add <|
      (ha₁ x).continuousAt ((hU.preimage (hv x)).mem_nhds hz))
    (fun ⟨x, y⟩ hz ↦ (hk x).continuousAt.add <|
      (hb₁ x).continuousAt ((hV.preimage (hv x)).mem_nhds hz))
    fun x y ↦ ⟨c y, ConnectedComponents.coe_eq_coe'.1 (hc y), hU₀ x y, hV₀ x y⟩
  exact ⟨_, _, ha, hb, hab⟩

end Cocycle

/-- The product of two unicoherent, locally connected spaces is unicoherent. -/
instance TauCeti.UnicoherentSpace.prod [UnicoherentSpace X] [UnicoherentSpace Y]
    [LocallyConnectedSpace X] [LocallyConnectedSpace Y] : UnicoherentSpace (X × Y) :=
  .of_forall_exists_continuousOn_eq_add (A := ZMod 2) fun _ _ hU hV hUV _ hg ↦
    hU.exists_continuousOn_eq_add_prod hV hUV hg
      (fun _ _ hU hV hUV _ hg ↦ hU.exists_continuousOn_eq_add hV hUV hg)
      fun _ _ hU hV hUV _ hg ↦ hU.exists_continuousOn_eq_add hV hUV hg
