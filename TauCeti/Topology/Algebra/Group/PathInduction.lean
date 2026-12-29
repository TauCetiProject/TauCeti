/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Subpath
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.UnitInterval
import TauCeti.Topology.Homotopy.Path

/-!
# Induction along paths from the identity of a topological group

Let `G` be a topological group and let `P` be a property of the paths in `G` from the identity
that is invariant under homotopy fixing both ends. This file proves that `P` holds for every path
from the identity as soon as it holds for the constant paths and is preserved when a path `p` from
`1` to `g` is extended by a path `q` from `g` that stays *close to `g`*, in the sense that its right
translate `q t * g⁻¹` lies in a fixed neighbourhood `W` of the identity
(`TauCeti.path_induction_of_trans`).

The proof cuts a path `γ` into its initial subpaths `γ|[0, s]`. The parameters `s` whose initial
subpath has the property form a subset of `[0, 1]` that contains `0`, and that is open and closed:
near every parameter `s₀` the values of `γ` stay in a translate `W₁ γ(s₀)` of a neighbourhood `W₁`
with `W₁ W₁⁻¹ ⊆ W`, so for any two parameters `a`, `b` near `s₀` the subpath `γ|[a, b]` stays close
to `γ a`, and `γ|[0, b]` is homotopic to `γ|[0, a]` followed by `γ|[a, b]`
(`Path.Homotopic.subpath_trans_subpath`). Since `[0, 1]` is connected, every parameter has the
property.

This is the local-to-global step used to replace continuous paths in a group of diffeomorphisms
by smooth ones: it suffices to replace paths that stay near one point.

`Path.exists_homotopic_interpolation` provides one way to replace such a path. If a set admits a
continuous family of paths from a basepoint to its points, constant at the basepoint, then a path
from the basepoint in the set is homotopic to the family path for its endpoint. This step applies
in any topological space.
-/

public section

open Set Filter Topology unitInterval

namespace Path

/-- A path `q` from `x` in a set `W` is homotopic with fixed endpoints to the interpolation of its
endpoint, provided `F` continuously interpolates from `x` to each point of `W` and is constant on
`x`. The interpolating paths take values in the ambient space. -/
theorem exists_homotopic_interpolation {X : Type*} [TopologicalSpace X] {x y : X}
    {W : Set X} {F : I × W → X} (q : Path x y) (hq : ∀ t, q t ∈ W) (hF : Continuous F)
    (h₀ : ∀ w, F (0, w) = x) (h₁ : ∀ w, F (1, w) = w.val)
    (hx : ∀ t w, w.val = x → F (t, w) = x) :
    ∃ p : Path x y, (∀ t, p t = F (t, ⟨q 1, hq 1⟩)) ∧ q.Homotopic p := by
  let lift (t : I) : W := ⟨q t, hq t⟩
  let H : (ContinuousMap.const I x).Homotopy q.toContinuousMap :=
    { toFun := fun z ↦ F (z.1, lift z.2)
      continuous_toFun := hF.comp (continuous_fst.prodMk
        ((q.continuous.subtype_mk hq).comp continuous_snd))
      map_zero_left := fun t ↦ h₀ (lift t)
      map_one_left := fun t ↦ h₁ (lift t) }
  let p : Path x y := (H.evalAt 1).cast rfl q.target.symm
  refine ⟨p, fun _ ↦ rfl, (Homotopic.trans_left_cancel (e := Path.refl x) ?_).symm⟩
  -- The two initial edges of the homotopy square are constant at `x`.
  refine Homotopic.of_coe_eq ?_ ?_ (Homotopic.map_trans_evalAt H Path.id)
  · exact Path.coe_trans_congr (funext fun _ ↦ rfl) rfl
  · refine Path.coe_trans_congr ?_ ?_
    · funext t
      exact (hx t (lift 0) q.source).symm
    · funext t
      simp

end Path

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Induction along paths from the identity.** Let `P` be a property of the paths in a
topological group `G` from the identity, invariant under homotopy fixing both ends, holding for
the constant paths, and preserved when a path `p` from `1` to `g` is followed by a path `q` from
`g` whose right translate `t ↦ q t * g⁻¹` stays in a fixed neighbourhood `W` of the identity. Then
`P` holds for every path from the identity. -/
theorem path_induction_of_trans (P : ∀ {g : G}, Path (1 : G) g → Prop)
    (hhom : ∀ {g : G} {p q : Path (1 : G) g}, p.Homotopic q → P p → P q)
    (hconst : ∀ {g : G} (p : Path (1 : G) g), (∀ t, p t = 1) → P p) {W : Set G} (hW : W ∈ 𝓝 1)
    (htrans : ∀ {g g' : G} (p : Path (1 : G) g) (q : Path g g'), P p → (∀ t, q t * g⁻¹ ∈ W) →
      P (p.trans q))
    {g : G} (γ : Path (1 : G) g) : P γ := by
  obtain ⟨W₁, hW₁, hW₁W⟩ := exists_nhds_split_inv hW
  -- The parameters `s` for which every path from `1` tracing `γ|[0, s]` has the property.
  set T : Set I := {s | ∀ (y : G) (p : Path (1 : G) y), (∀ t, p t = γ.subpath 0 s t) → P p}
  -- Near each parameter, membership in `T` passes from any parameter to any other.
  have hloc (s₀ : I) : ∃ O ∈ 𝓝 s₀, ∀ a ∈ O, ∀ b ∈ O, a ∈ T → b ∈ T := by
    have hc : (fun u : I ↦ γ u * (γ s₀)⁻¹) ⁻¹' W₁ ∈ 𝓝 s₀ :=
      (γ.continuous.mul continuous_const).continuousAt.preimage_mem_nhds (by simpa using hW₁)
    obtain ⟨lo, hi, -, hO, hOW⟩ := exists_Icc_mem_subset_of_mem_nhds hc
    refine ⟨Icc lo hi, hO, fun a ha b hb haT y q hq ↦ ?_⟩
    have hy : y = γ b := q.target.symm.trans ((hq 1).trans (γ.subpath 0 b).target)
    -- The subpath `γ|[a, b]` stays close to `γ a`.
    have hseg (t : I) : (γ.subpath a b).cast rfl hy t * (γ a)⁻¹ ∈ W := by
      have h₁ := hW₁W _ (Path.subpath_apply_mem (V := (fun u ↦ u * (γ s₀)⁻¹) ⁻¹' W₁)
        (fun u hu ↦ hOW hu) ha hb t) _ (hOW ha)
      simpa [div_eq_mul_inv, mul_assoc] using h₁
    have hP := htrans _ _ (haT _ ((γ.subpath 0 a).cast γ.source.symm rfl) fun _ ↦ rfl) hseg
    refine hhom ?_ hP
    -- `γ|[0, a]` followed by `γ|[a, b]` is homotopic to `γ|[0, b]`, which `q` traces.
    have hqe : q = (γ.subpath 0 b).cast γ.source.symm hy := Path.ext (funext hq)
    rw [hqe, ← Path.cast_trans]
    exact (Path.Homotopic.subpath_trans_subpath γ 0 a b).pathCast _ _
  have h0 : (0 : I) ∈ T := fun _ p hp ↦ hconst p fun t ↦ by
    rw [hp, Path.subpath_self, Path.refl_apply, γ.source]
  -- `[0, 1]` is connected, so membership in `T` passes from `0` to `1`.
  have h1 : (1 : I) ∈ T := PreconnectedSpace.induction₂' (fun a b : I ↦ a ∈ T → b ∈ T)
    (fun s ↦ by
      obtain ⟨O, hO, hOT⟩ := hloc s
      filter_upwards [hO] with b hb
      exact ⟨hOT s (mem_of_mem_nhds hO) b hb, hOT b hb s (mem_of_mem_nhds hO)⟩)
    ⟨fun _ _ _ h₁ h₂ h ↦ h₂ (h₁ h)⟩ 0 1 h0
  exact h1 g γ fun t ↦ by
    rw [Path.subpath_zero_one, Path.cast_coe]

end TauCeti
