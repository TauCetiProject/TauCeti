/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Subpath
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
-/

public section

open Set Filter Topology unitInterval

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
  have hTo : IsOpen T := isOpen_iff_mem_nhds.2 fun s hs ↦ by
    obtain ⟨O, hO, hOT⟩ := hloc s
    exact mem_of_superset hO fun b hb ↦ hOT s (mem_of_mem_nhds hO) b hb hs
  have hTc : IsOpen Tᶜ := isOpen_iff_mem_nhds.2 fun s hs ↦ by
    obtain ⟨O, hO, hOT⟩ := hloc s
    exact mem_of_superset hO fun b hb hbT ↦ hs (hOT b hb s (mem_of_mem_nhds hO) hbT)
  have h0 : (0 : I) ∈ T := fun _ p hp ↦ hconst p fun t ↦ by
    rw [hp, Path.subpath_self, Path.refl_apply, γ.source]
  have hT : T = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.1 hTc, hTo⟩ ⟨0, h0⟩
  exact (hT ▸ mem_univ (1 : I) : (1 : I) ∈ T) g γ fun t ↦ by
    rw [Path.subpath_zero_one, Path.cast_coe]

end TauCeti
