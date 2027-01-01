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
import Mathlib.Topology.Algebra.UniformConvergence
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Density on compact sets

A family of functions approximates continuous functions on compact sets if it can approximate
every continuous restriction to any compact set, to arbitrarily small uniform error. The
approximants may be arbitrary functions. For a family of continuous maps, Tietze extension
identifies this property with density in the compact-open topology.

The functions approximated by a family uniformly on every compact set form its closure for the
topology of uniform convergence on compact sets (`mem_closureOnCompacts_iff_mem_closure`), and lie
in its closure for pointwise convergence (`Set.closureOnCompacts_subset_closure`). The former
closure is idempotent, contains the uniform-on-compacta limits of its members, is an additive
submonoid or a submodule when the family is one, and inherits every invariance of the family under
continuous reparametrization. On a compactly coherent space, for instance a weakly locally compact
or a sequential one, it consists of continuous functions if the family does
(`continuous_of_mem_closureOnCompacts`).

If a set of real functions approximates the bounded continuous functions uniformly on compact sets,
then finitely many of its members detect when two points of a given compact set are far apart
(`IsCompact.exists_finset_forall_dist_lt_imp_mem`).

## Main definitions

* `TauCeti.DenseOnCompacts S`: `S` approximates every function continuous on a compact set.
* `TauCeti.closureOnCompacts S`: the functions approximated by `S` uniformly on compact sets.
* `AddSubmonoid.closureOnCompacts p`: the same closure of an additive submonoid, as an additive
  submonoid.
* `Submodule.closureOnCompacts p`: the same closure of a submodule, as a submodule.
-/

public section

open scoped BoundedContinuousFunction Topology Uniformity UniformConvergence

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

/-- A family closed for uniform convergence on compact sets contains the closure of `S`
exactly when it contains `S`. -/
theorem closureOnCompacts_subset_iff {S T : Set (X → Y)} (hT : closureOnCompacts T = T) :
    closureOnCompacts S ⊆ T ↔ S ⊆ T :=
  ⟨(subset_closureOnCompacts S).trans, fun h => hT ▸ closureOnCompacts_mono h⟩

/-- The closure on compact sets is the closure for the topology of uniform convergence on
compact sets. -/
theorem mem_closureOnCompacts_iff_mem_closure {S : Set (X → Y)} {f : X → Y} :
    f ∈ closureOnCompacts S ↔
      UniformOnFun.ofFun {K | IsCompact K} f ∈
        closure (UniformOnFun.ofFun {K | IsCompact K} '' S) := by
  rw [mem_closure_iff_nhds_basis (UniformOnFun.hasBasis_nhds_of_basis X Y {K : Set X | IsCompact K}
    _ ⟨∅, isCompact_empty⟩
    (directedOn_of_sup_mem fun _ _ hK hL => IsCompact.union hK hL)
    Metric.uniformity_basis_dist)]
  simp only [Set.mem_ofPred_eq, Set.exists_mem_image, Prod.forall, and_imp]
  simp [mem_closureOnCompacts_iff, UniformOnFun.gen, dist_comm, forall_comm (α := ℝ)]

/-- The closure on compact sets is contained in the closure for pointwise convergence, the product
topology on `X → Y`. -/
theorem _root_.Set.closureOnCompacts_subset_closure (S : Set (X → Y)) :
    closureOnCompacts S ⊆ closure S := by
  intro f hf
  have hcont : Continuous (UniformOnFun.toFun {K : Set X | IsCompact K} : _ → X → Y) :=
    (UniformOnFun.uniformContinuous_toFun Set.sUnion_isCompact_eq_univ).continuous
  simpa only [UniformOnFun.toFun_ofFun] using
    map_mem_closure (t := S) hcont (mem_closureOnCompacts_iff_mem_closure.mp hf)
      (by rintro _ ⟨g, hg, rfl⟩; simpa only [UniformOnFun.toFun_ofFun] using hg)

/-- The closure on compact sets is idempotent. -/
@[simp]
theorem closureOnCompacts_closureOnCompacts (S : Set (X → Y)) :
    closureOnCompacts (closureOnCompacts S) = closureOnCompacts S := by
  have himage : UniformOnFun.ofFun {K | IsCompact K} '' closureOnCompacts S =
      closure (UniformOnFun.ofFun {K | IsCompact K} '' S) := by
    ext g
    rw [Equiv.image_eq_preimage_symm, Set.mem_preimage, mem_closureOnCompacts_iff_mem_closure,
      Equiv.apply_symm_apply]
  ext f
  simp only [mem_closureOnCompacts_iff_mem_closure, himage, closure_closure]

/-- The closure on compact sets contains every limit, uniform on each compact set, of functions
eventually in it. -/
theorem mem_closureOnCompacts_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {S : Set (X → Y)} {F : ι → X → Y} {f : X → Y}
    (hF : ∀ᶠ i in l, F i ∈ closureOnCompacts S)
    (hFf : ∀ K, IsCompact K → TendstoUniformlyOn F f l K) :
    f ∈ closureOnCompacts S := by
  rw [mem_closureOnCompacts_iff_mem_closure]
  exact isClosed_closure.mem_of_tendsto
    (UniformOnFun.tendsto_iff_tendstoUniformlyOn.mpr hFf)
    (hF.mono fun _ hi => mem_closureOnCompacts_iff_mem_closure.mp hi)

/-- On a compactly coherent space, a function approximated uniformly on compact sets by continuous
functions is continuous. -/
theorem continuous_of_mem_closureOnCompacts [CompactlyCoherentSpace X] {S : Set (X → Y)}
    (hS : ∀ g ∈ S, Continuous g) {f : X → Y} (hf : f ∈ closureOnCompacts S) : Continuous f := by
  have hmem := closure_minimal (Set.image_subset_iff.2 fun g hg => by
      simpa only [Set.mem_preimage, Set.mem_ofPred_eq, UniformOnFun.toFun_ofFun] using hS g hg)
    (UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith)
    (mem_closureOnCompacts_iff_mem_closure.1 hf)
  simpa only [Set.mem_ofPred_eq, UniformOnFun.toFun_ofFun] using hmem

/-- Functions approximated by `S` stay approximated by `T` after precomposition with a continuous
map `e`, if precomposition with `e` maps `S` into `T`. -/
theorem comp_mem_closureOnCompacts {X' : Type*} [TopologicalSpace X'] {S : Set (X → Y)}
    {T : Set (X' → Y)} {e : X' → X} (he : Continuous e) (hST : Set.MapsTo (· ∘ e) S T)
    {f : X → Y} (hf : f ∈ closureOnCompacts S) : f ∘ e ∈ closureOnCompacts T := by
  have hmap : Set.MapsTo
      (fun g => UniformOnFun.ofFun {K | IsCompact K} (UniformOnFun.toFun {K | IsCompact K} g ∘ e))
      (UniformOnFun.ofFun {K | IsCompact K} '' S) (UniformOnFun.ofFun {K | IsCompact K} '' T) := by
    rintro _ ⟨g, hg, rfl⟩
    simpa only [UniformOnFun.toFun_ofFun] using
      Set.mem_image_of_mem (UniformOnFun.ofFun {K | IsCompact K}) (hST hg)
  rw [mem_closureOnCompacts_iff_mem_closure] at hf ⊢
  simpa only [UniformOnFun.toFun_ofFun] using
    hmap.closure
      (UniformOnFun.precomp_uniformContinuous (fun _ hK => IsCompact.image hK he)).continuous hf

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

/-- A family that is dense on compact sets approximates every continuous function uniformly on
compact sets. -/
theorem DenseOnCompacts.mem_closureOnCompacts {S : Set (X → Y)} (hS : DenseOnCompacts S)
    {f : X → Y} (hf : Continuous f) : f ∈ closureOnCompacts S :=
  fun _ hK _ hε => hS hK hf.continuousOn hε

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

/-- A family with dense range in `C(X, Y)` approximates every continuous function uniformly on
each compact set. -/
theorem _root_.DenseRange.exists_dist_lt_of_isCompact {ι : Type*} {d : ι → C(X, Y)}
    (hd : DenseRange d) (f : C(X, Y)) {K : Set X} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) : ∃ j, ∀ x ∈ K, dist (d j x) (f x) < ε := by
  have hnhds : {g : C(X, Y) | ∀ x ∈ K, dist (g x) (f x) < ε} ∈ 𝓝 f := by
    have hU : {p : Y × Y | dist p.1 p.2 < ε} ∈ 𝓤 Y := Metric.dist_mem_uniformity hε
    have hent :
        {fg : C(X, Y) × C(X, Y) | ∀ x ∈ K, dist (fg.1 x) (fg.2 x) < ε} ∈ 𝓤 C(X, Y) :=
      ContinuousMap.hasBasis_compactConvergenceUniformity.mem_of_mem
        (i := (K, {p : Y × Y | dist p.1 p.2 < ε})) ⟨hK, hU⟩
    refine Filter.mem_of_superset (_root_.mem_nhds_left f hent) ?_
    intro g hg x hx
    exact (dist_comm _ _).trans_lt (hg x hx)
  obtain ⟨_, hg, j, rfl⟩ := mem_closure_iff_nhds.1 (hd f) _ hnhds
  exact ⟨j, hg⟩

/-- **Finitely many test functions detect distances on a compact set.** Let `S` be a set of real
functions that approximates every bounded continuous function uniformly on compact sets, let `K` be
compact and let `V` be an entourage. Then there is a finite subset `F` of `S` such that for each
`x ∈ K` a single `f ∈ F`, depending on `x`, tells `x` apart from all `y ∈ K` with `(y, x) ∉ V`: it
satisfies `|f y - f x| ≥ 1` for them. That one function serves all `y` is more than what a family
separating the points of `K` gives. -/
theorem _root_.IsCompact.exists_finset_forall_dist_lt_imp_mem {X : Type*} [UniformSpace X]
    {K : Set X} (hK : IsCompact K) {S : Set (X → ℝ)} (hS : ∀ f : X →ᵇ ℝ, ⇑f ∈ closureOnCompacts S)
    {V : Set (X × X)} (hV : V ∈ 𝓤 X) :
    ∃ F : Finset (X → ℝ), ↑F ⊆ S ∧
      ∀ x ∈ K, ∃ f ∈ F, ∀ y ∈ K, dist (f y) (f x) < 1 → (y, x) ∈ V := by
  classical
  obtain ⟨W, hW, hWo, hWs, hWV⟩ := comp_open_symm_mem_uniformity_sets hV
  -- Some `g ∈ S` is less than `2` near `x`, and more than `3` outside the `W`-ball around `x`.
  have hloc (x : X) : ∃ g ∈ S, ∃ U ∈ 𝓝 x, (∀ y ∈ K ∩ U, (y, x) ∈ W ∧ g y < 2) ∧
      ∀ y ∈ K, (y, x) ∉ W → 3 < g y := by
    obtain ⟨φ, hφ, hφx, hφ1⟩ := CompletelyRegularSpace.completely_regular_isOpen x
      {y | (y, x) ∈ W} (hWo.preimage (by fun_prop)) (refl_mem_uniformity hW)
    obtain ⟨g, hg, hgφ⟩ : ∃ g ∈ S, ∀ y ∈ K, |4 * (φ y : ℝ) - g y| < 1 := by
      let f : X →ᵇ ℝ := .ofNormedAddCommGroup (fun y ↦ 4 * (φ y : ℝ)) (by fun_prop) 4 fun y ↦ by
        rw [Real.norm_of_nonneg (by linarith [(φ y).property.1])]
        linarith [(φ y).property.2]
      exact mem_closureOnCompacts_iff.1 (hS f) hK one_pos
    refine ⟨g, hg, _, Filter.inter_mem (mem_nhds_right x hW)
      ((hφ.subtypeVal.tendsto x).eventually_lt_const (u := 1 / 4) (by simp [hφx])),
      fun y hy ↦ ⟨hy.2.1, ?_⟩, fun y hy hyW ↦ ?_⟩
    · have hφy : (φ y : ℝ) < 1 / 4 := hy.2.2
      linarith [(abs_lt.1 (hgφ y hy.1)).1]
    · have hφy : (φ y : ℝ) = 1 := congrArg Subtype.val (hφ1 hyW)
      linarith [(abs_lt.1 (hgφ y hy)).2]
  choose g hg U hU hgU hgW using hloc
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover U fun x _ ↦ hU x
  refine ⟨t.image g, by simpa [Set.subset_def] using fun x _ ↦ hg x, fun x hx ↦ ?_⟩
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 (ht hx)
  obtain ⟨hxW, hgx⟩ := hgU z x ⟨hx, hxz⟩
  refine ⟨g z, Finset.mem_image_of_mem g hz, fun y hy hyx ↦ hWV ⟨z, ?_, hWs.symm _ _ hxW⟩⟩
  by_contra hyW
  linarith [hgW z y hy hyW, (abs_lt.1 hyx).2]

end TauCeti

namespace AddSubmonoid

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] [AddMonoid Y] [LipschitzAdd Y]

/-- The functions approximated by an additive submonoid `p` uniformly on every compact set, as an
additive submonoid. -/
def closureOnCompacts (p : AddSubmonoid (X → Y)) : AddSubmonoid (X → Y) where
  carrier := TauCeti.closureOnCompacts p
  zero_mem' := TauCeti.subset_closureOnCompacts _ (zero_mem p)
  add_mem' {f₁ f₂} h₁ h₂ := TauCeti.mem_closureOnCompacts_iff.2 fun K hK ε hε => by
    obtain ⟨δ, hδ, hadd⟩ := Metric.uniformContinuous_iff.1
      (lipschitzWith_lipschitz_const_add_edist (β := Y)).uniformContinuous ε hε
    obtain ⟨g₁, hg₁, h₁⟩ := TauCeti.mem_closureOnCompacts_iff.1 h₁ hK hδ
    obtain ⟨g₂, hg₂, h₂⟩ := TauCeti.mem_closureOnCompacts_iff.1 h₂ hK hδ
    refine ⟨g₁ + g₂, add_mem hg₁ hg₂, fun x hx => ?_⟩
    have hx' : dist (f₁ x, f₂ x) (g₁ x, g₂ x) < δ := by
      rw [Prod.dist_eq]
      exact max_lt (h₁ x hx) (h₂ x hx)
    exact hadd hx'

/-- The carrier of `p.closureOnCompacts` is the closure on compact sets of `p`. -/
@[simp]
theorem coe_closureOnCompacts (p : AddSubmonoid (X → Y)) :
    (p.closureOnCompacts : Set (X → Y)) = TauCeti.closureOnCompacts (p : Set (X → Y)) := (rfl)

/-- Membership in the additive submonoid closure is membership in the closure on compact sets of
its carrier. -/
@[simp]
theorem mem_closureOnCompacts {p : AddSubmonoid (X → Y)} {f : X → Y} :
    f ∈ p.closureOnCompacts ↔ f ∈ TauCeti.closureOnCompacts (p : Set (X → Y)) := (Iff.rfl)

/-- An additive submonoid is contained in its closure on compact sets. -/
theorem le_closureOnCompacts (p : AddSubmonoid (X → Y)) : p ≤ p.closureOnCompacts :=
  TauCeti.subset_closureOnCompacts _

/-- The closure on compact sets is monotone in the additive submonoid. -/
@[gcongr]
theorem closureOnCompacts_mono {p q : AddSubmonoid (X → Y)} (h : p ≤ q) :
    p.closureOnCompacts ≤ q.closureOnCompacts :=
  TauCeti.closureOnCompacts_mono h

/-- The additive submonoid closure on compact sets is idempotent. -/
@[simp]
theorem closureOnCompacts_closureOnCompacts (p : AddSubmonoid (X → Y)) :
    p.closureOnCompacts.closureOnCompacts = p.closureOnCompacts :=
  SetLike.coe_injective (TauCeti.closureOnCompacts_closureOnCompacts _)

/-- An additive submonoid that is closed on compact sets contains the closure on compact sets of an
additive submonoid `p` exactly when it contains `p`. -/
theorem closureOnCompacts_le_iff {p q : AddSubmonoid (X → Y)} (hq : q.closureOnCompacts = q) :
    p.closureOnCompacts ≤ q ↔ p ≤ q := by
  rw [← SetLike.coe_subset_coe, coe_closureOnCompacts, TauCeti.closureOnCompacts_subset_iff
    (by rw [← coe_closureOnCompacts, hq]), SetLike.coe_subset_coe]

end AddSubmonoid

namespace Submodule

variable {𝕜 X Y : Type*} [NormedField 𝕜] [TopologicalSpace X] [SeminormedAddCommGroup Y]
  [NormedSpace 𝕜 Y]

/-- The functions approximated by a submodule `p` uniformly on every compact set, as a
submodule. -/
def closureOnCompacts (p : Submodule 𝕜 (X → Y)) : Submodule 𝕜 (X → Y) :=
  -- Bundle `ofFun` as a linear map to take the closure in the compact-convergence topology.
  let ofFun : (X → Y) →ₗ[𝕜] X →ᵤ[{K | IsCompact K}] Y :=
    { toFun := UniformOnFun.ofFun _
      map_add' := UniformOnFun.ofFun_add
      map_smul' := UniformOnFun.ofFun_smul }
  let q := (p.map ofFun).topologicalClosure.comap ofFun
  have hcarrier : TauCeti.closureOnCompacts (p : Set (X → Y)) = (q : Set (X → Y)) :=
    Set.ext fun f => by
      rw [comap_coe, Set.mem_preimage, topologicalClosure_coe, map_coe,
        TauCeti.mem_closureOnCompacts_iff_mem_closure]
      rfl
  q.copy (TauCeti.closureOnCompacts (p : Set (X → Y))) hcarrier

/-- The carrier of `p.closureOnCompacts` is the closure on compact sets of `p`. -/
@[simp]
theorem coe_closureOnCompacts (p : Submodule 𝕜 (X → Y)) :
    (p.closureOnCompacts : Set (X → Y)) = TauCeti.closureOnCompacts (p : Set (X → Y)) := (rfl)

/-- Membership in the submodule closure is membership in the closure on compact sets of its
carrier. -/
@[simp]
theorem mem_closureOnCompacts {p : Submodule 𝕜 (X → Y)} {f : X → Y} :
    f ∈ p.closureOnCompacts ↔ f ∈ TauCeti.closureOnCompacts (p : Set (X → Y)) := (Iff.rfl)

/-- A submodule is contained in its closure on compact sets. -/
theorem le_closureOnCompacts (p : Submodule 𝕜 (X → Y)) : p ≤ p.closureOnCompacts :=
  TauCeti.subset_closureOnCompacts _

/-- The closure on compact sets is monotone in the submodule. -/
@[gcongr]
theorem closureOnCompacts_mono {p q : Submodule 𝕜 (X → Y)} (h : p ≤ q) :
    p.closureOnCompacts ≤ q.closureOnCompacts := by
  simp only [← SetLike.coe_subset_coe, coe_closureOnCompacts]
  exact TauCeti.closureOnCompacts_mono (SetLike.coe_subset_coe.mpr h)

/-- The submodule closure on compact sets is idempotent. -/
@[simp]
theorem closureOnCompacts_closureOnCompacts (p : Submodule 𝕜 (X → Y)) :
    p.closureOnCompacts.closureOnCompacts = p.closureOnCompacts :=
  SetLike.coe_injective (by simp only [coe_closureOnCompacts,
    TauCeti.closureOnCompacts_closureOnCompacts])

/-- A submodule closed for uniform convergence on compact sets contains the closure of `p`
exactly when it contains `p`. -/
theorem closureOnCompacts_le_iff {p q : Submodule 𝕜 (X → Y)} (hq : q.closureOnCompacts = q) :
    p.closureOnCompacts ≤ q ↔ p ≤ q := by
  simp only [← SetLike.coe_subset_coe, coe_closureOnCompacts]
  exact TauCeti.closureOnCompacts_subset_iff
    (by simpa only [coe_closureOnCompacts] using congrArg SetLike.coe hq)

end Submodule
