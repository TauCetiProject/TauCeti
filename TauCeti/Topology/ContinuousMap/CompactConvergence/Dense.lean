/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.TietzeExtension

/-!
# Density on compact sets

A family of functions approximates continuous functions on compact sets if it can approximate
every continuous restriction to any compact set, to arbitrarily small uniform error. The
approximants may be arbitrary functions. For a family of continuous maps, Tietze extension
identifies this property with density in the compact-open topology.

The functions approximated by a family uniformly on every compact set form its closure for the
topology of uniform convergence on compact sets (`mem_closureOnCompacts_iff_mem_closure`). This
closure is idempotent, contains the uniform-on-compacta limits of its members, is a submodule when
the family is one, and inherits every invariance of the family under continuous reparametrization.

## Main definitions

* `TauCeti.DenseOnCompacts S`: `S` approximates every function continuous on a compact set.
* `TauCeti.closureOnCompacts S`: the functions approximated by `S` uniformly on compact sets.
* `Submodule.closureOnCompacts p`: the same closure of a submodule, as a submodule.
-/

public section

open scoped Topology

namespace TauCeti

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [PseudoMetricSpace Y]

/-- A family is dense on compact sets if it approximates every function continuous on a compact
set uniformly on that set, to arbitrary accuracy. -/
def DenseOnCompacts (S : Set (X → Y)) : Prop :=
  ∀ ⦃K : Set X⦄, IsCompact K → ∀ ⦃f : X → Y⦄, ContinuousOn f K → ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ g ∈ S, ∀ x ∈ K, dist (f x) (g x) < ε

/-- The uniform approximation formulation of density on compact sets. -/
theorem denseOnCompacts_iff {S : Set (X → Y)} :
    DenseOnCompacts S ↔
      ∀ ⦃K : Set X⦄, IsCompact K → ∀ ⦃f : X → Y⦄, ContinuousOn f K → ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ g ∈ S, ∀ x ∈ K, dist (f x) (g x) < ε := (Iff.rfl)

/-- The functions that a family `S` approximates uniformly on every compact set, to arbitrary
accuracy. This is the closure of `S` for the topology of uniform convergence on compact sets
(`mem_closureOnCompacts_iff_mem_closure`). -/
def closureOnCompacts (S : Set (X → Y)) : Set (X → Y) :=
  {f | ∀ ⦃K : Set X⦄, IsCompact K → ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ g ∈ S, ∀ x ∈ K, dist (f x) (g x) < ε}

/-- Membership in the closure on compact sets is uniform approximation on each compact set. -/
theorem mem_closureOnCompacts_iff {S : Set (X → Y)} {f : X → Y} :
    f ∈ closureOnCompacts S ↔
      ∀ ⦃K : Set X⦄, IsCompact K → ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ g ∈ S, ∀ x ∈ K, dist (f x) (g x) < ε :=
  (Iff.rfl)

/-- A family lies in its closure on compact sets. -/
theorem subset_closureOnCompacts (S : Set (X → Y)) : S ⊆ closureOnCompacts S :=
  fun f hf _ _ _ hε => ⟨f, hf, fun x _ => by simpa using hε⟩

/-- The closure on compact sets is monotone in the family. -/
@[gcongr]
theorem closureOnCompacts_mono {S T : Set (X → Y)} (hST : S ⊆ T) :
    closureOnCompacts S ⊆ closureOnCompacts T := fun _ hf _ hK _ hε =>
  let ⟨g, hg, hfg⟩ := hf hK hε
  ⟨g, hST hg, hfg⟩

/-- The closure on compact sets is idempotent. -/
@[simp]
theorem closureOnCompacts_closureOnCompacts (S : Set (X → Y)) :
    closureOnCompacts (closureOnCompacts S) = closureOnCompacts S := by
  refine (subset_closureOnCompacts _).antisymm' fun f hf K hK ε hε => ?_
  obtain ⟨g, hg, hfg⟩ := hf hK (half_pos hε)
  obtain ⟨h, hh, hgh⟩ := hg hK (half_pos hε)
  refine ⟨h, hh, fun x hx => (dist_triangle _ (g x) _).trans_lt ?_⟩
  simpa [add_halves] using add_lt_add (hfg x hx) (hgh x hx)

/-- The closure on compact sets contains every limit, uniform on each compact set, of functions
eventually in it. -/
theorem mem_closureOnCompacts_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {S : Set (X → Y)} {F : ι → X → Y} {f : X → Y}
    (hF : ∀ᶠ i in l, F i ∈ closureOnCompacts S)
    (hFf : ∀ K, IsCompact K → TendstoUniformlyOn F f l K) :
    f ∈ closureOnCompacts S := by
  rw [← closureOnCompacts_closureOnCompacts]
  intro K hK ε hε
  obtain ⟨i, hi, hiK⟩ :=
    (hF.and (Metric.tendstoUniformlyOn_iff.mp (hFf K hK) ε hε)).exists
  exact ⟨F i, hi, hiK⟩

/-- Functions approximated by `S` stay approximated by `T` after precomposition with a continuous
map `e`, if precomposition with `e` maps `S` into `T`. -/
theorem comp_mem_closureOnCompacts {X' : Type*} [TopologicalSpace X'] {S : Set (X → Y)}
    {T : Set (X' → Y)} {e : X' → X} (he : Continuous e) (hST : Set.MapsTo (· ∘ e) S T)
    {f : X → Y} (hf : f ∈ closureOnCompacts S) : f ∘ e ∈ closureOnCompacts T := by
  intro K hK ε hε
  obtain ⟨g, hg, hfg⟩ := hf (hK.image he) hε
  exact ⟨g ∘ e, hST hg, fun x hx => hfg (e x) (Set.mem_image_of_mem e hx)⟩

/-- The closure on compact sets is the closure for the topology of uniform convergence on
compact sets. -/
theorem mem_closureOnCompacts_iff_mem_closure {S : Set (X → Y)} {f : X → Y} :
    f ∈ closureOnCompacts S ↔
      UniformOnFun.ofFun {K | IsCompact K} f ∈
        closure (UniformOnFun.ofFun {K | IsCompact K} '' S) := by
  rw [mem_closure_iff_nhds_basis (UniformOnFun.hasBasis_nhds_of_basis X Y {K : Set X | IsCompact K}
    _ ⟨∅, isCompact_empty⟩
    (fun K hK L hL => ⟨K ∪ L, hK.union hL, Set.subset_union_left, Set.subset_union_right⟩)
    Metric.uniformity_basis_dist)]
  simp only [Set.mem_ofPred_eq, Set.exists_mem_image, Prod.forall, and_imp]
  simp [mem_closureOnCompacts_iff, UniformOnFun.gen, dist_comm, forall_comm (α := ℝ)]

/-- A dense family can be replaced by any family approximating its members uniformly on compact
sets. -/
theorem DenseOnCompacts.of_approx {S T : Set (X → Y)} (hT : DenseOnCompacts T)
    (hST : T ⊆ closureOnCompacts S) :
    DenseOnCompacts S := by
  refine denseOnCompacts_iff.mpr fun K hK f hf ε hε => ?_
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨g, hg, hfg⟩ := denseOnCompacts_iff.mp hT hK hf hhalf
  obtain ⟨h, hh, hgh⟩ := hST hg hK hhalf
  refine ⟨h, hh, fun x hx => (dist_triangle _ (g x) _).trans_lt ?_⟩
  simpa [add_halves] using add_lt_add (hfg x hx) (hgh x hx)

/-- On a normal Hausdorff space, approximation by continuous maps on all compact sets agrees
with density in the compact-open topology, for a target admitting Tietze extension. -/
theorem dense_iff_denseOnCompacts [NormalSpace X] [T2Space X] [TietzeExtension.{u, v} Y]
    {S : Set C(X, Y)} :
    Dense S ↔ DenseOnCompacts ((fun g : C(X, Y) => (g : X → Y)) '' S) := by
  have hb (f : C(X, Y)) :=
    mem_closure_iff_nhds_basis
      (nhds_basis_uniformity' Metric.uniformity_basis_dist.compactConvergenceUniformity (x := f))
      (t := S)
  rw [TauCeti.denseOnCompacts_iff]
  constructor
  · intro h K hK f hf ε hε
    let fK : C(K, Y) := ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
    obtain ⟨F, hF⟩ := fK.exists_restrict_eq hK.isClosed
    obtain ⟨g, hg, hfg⟩ := (hb F).mp (h F) (K, ε) ⟨hK, hε⟩
    refine ⟨g, ⟨g, hg, rfl⟩, fun x hx => ?_⟩
    have hxF : F x = f x := congrFun (congrArg DFunLike.coe hF) ⟨x, hx⟩
    exact hxF ▸ hfg x hx
  · intro h f
    refine (hb f).mpr fun ⟨K, ε⟩ ⟨hK, hε⟩ => ?_
    obtain ⟨_, ⟨g, hg, rfl⟩, hfg⟩ := h hK f.continuous.continuousOn hε
    exact ⟨g, hg, hfg⟩

end TauCeti

namespace Submodule

variable {𝕜 X Y : Type*} [NormedField 𝕜] [TopologicalSpace X] [SeminormedAddCommGroup Y]
  [NormedSpace 𝕜 Y]

/-- The functions approximated by a submodule `p` uniformly on every compact set, as a
submodule. -/
def closureOnCompacts (p : Submodule 𝕜 (X → Y)) : Submodule 𝕜 (X → Y) where
  carrier := TauCeti.closureOnCompacts (p : Set (X → Y))
  zero_mem' := TauCeti.subset_closureOnCompacts _ p.zero_mem
  add_mem' := by
    intro f g hf hg K hK ε hε
    obtain ⟨f', hf', hff'⟩ := hf hK (half_pos hε)
    obtain ⟨g', hg', hgg'⟩ := hg hK (half_pos hε)
    refine ⟨f' + g', p.add_mem hf' hg', fun x hx => (dist_add_add_le _ _ _ _).trans_lt ?_⟩
    simpa [add_halves] using add_lt_add (hff' x hx) (hgg' x hx)
  smul_mem' := by
    intro c f hf K hK ε hε
    have hc : 0 < ‖c‖ + 1 := by positivity
    obtain ⟨g, hg, hfg⟩ := hf hK (div_pos hε hc)
    refine ⟨c • g, p.smul_mem c hg, fun x hx => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀]
    calc ‖c‖ * dist (f x) (g x) ≤ ‖c‖ * (ε / (‖c‖ + 1)) := by gcongr; exact (hfg x hx).le
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hc]
        nlinarith

/-- The carrier of `p.closureOnCompacts` is the closure on compact sets of `p`. -/
@[simp]
theorem coe_closureOnCompacts (p : Submodule 𝕜 (X → Y)) :
    (p.closureOnCompacts : Set (X → Y)) = TauCeti.closureOnCompacts (p : Set (X → Y)) := (rfl)

/-- A submodule is contained in its closure on compact sets. -/
theorem le_closureOnCompacts (p : Submodule 𝕜 (X → Y)) : p ≤ p.closureOnCompacts :=
  TauCeti.subset_closureOnCompacts _

end Submodule
