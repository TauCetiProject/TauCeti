/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Tower
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent
import TauCeti.Topology.Maps.Proper.LocallyCompact

/-!
# The topology of the limit of a tower of groups

For a tower of groups `G₀ ← G₁ ← G₂ ← ⋯` whose groups are topological spaces, the limit
`TauCeti.GroupTower.lim` is a subgroup of the product `∏ₙ Gₙ`, and carries the subspace topology of
the product topology. This file records the basic topological properties of this limit: the
coordinate projections are continuous, a map into the limit is continuous exactly when its
coordinates are, so the lift of continuous homomorphisms is continuous, and for Hausdorff groups
and continuous transition maps the limit is closed in the product, hence compact when every group
is compact.

If the transition maps are open quotient maps, then so are the projections, and the projections from
the limit of a tower of proper maps are proper. For topological groups this means that the
projections have compact kernels if the transition maps are open quotient maps with compact kernels.
So the limit of such a tower of locally compact topological groups is locally compact, although the
groups need not be compact and the limit need not be profinite. If the transition maps are open
quotient maps, a continuous homomorphism from the limit to a group with no small subgroups factors
through some `Gₙ`; if they are continuous, a map into the limit has dense range as soon as its
coordinates have. The global Weil group of a number field is a limit of this kind.

## Main statements

* `TauCeti.GroupTower.continuous_iff`: a map into the limit is continuous exactly when each of its
  coordinates is.
* `TauCeti.GroupTower.continuous_lift`: the lift of continuous homomorphisms is continuous.
* `TauCeti.GroupTower.isClosed_lim`: for Hausdorff groups and continuous transitions, the limit is
  closed in the product.
* `TauCeti.GroupTower.compactSpace_lim`: for compact Hausdorff groups and continuous transitions,
  the limit is compact.
* `TauCeti.GroupTower.denseRange_iff_denseRange_proj`, `TauCeti.GroupTower.Hom.denseRange_limMap`:
  density of the range of a map into the limit, and of the map of limits induced by a morphism.
* `TauCeti.GroupTower.isOpenQuotientMap_proj`, `TauCeti.GroupTower.isProperMap_proj`: the
  projections from the limit are open quotient maps, or proper, if the transition maps are.
* `TauCeti.GroupTower.locallyCompactSpace_lim`: for topological groups, the limit is locally compact
  if the transition maps are proper and one of the groups is locally compact.
* `TauCeti.GroupTower.exists_comp_proj_eq`,
  `TauCeti.GroupTower.exists_comp_proj_eq_of_finite_range`: if the transition maps are open quotient
  maps, a continuous homomorphism from the limit whose image has no small subgroups, for instance a
  finite image in a T₁ group, factors through some `Gₙ`.
* `TauCeti.GroupTower.limContinuousMulEquivConj`: changing the transition maps by suitable inner
  automorphisms does not change the limit.
-/

public section

open Filter Topology

namespace TauCeti.GroupTower

variable {G : ℕ → Type*} [∀ n, Group (G n)] [∀ n, TopologicalSpace (G n)] (r : GroupTower G)

/-- A map into the limit is continuous exactly when each of its coordinates is continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → r.lim} :
    Continuous f ↔ ∀ n, Continuous fun x ↦ r.proj n (f x) := by
  simp only [continuous_induced_rng, continuous_pi_iff, proj_apply, Function.comp_apply]

/-- The coordinate projections of the limit are continuous. -/
@[continuity, fun_prop]
theorem continuous_proj (n : ℕ) : Continuous (r.proj n) :=
  r.continuous_iff.mp continuous_id n

/-- The lift of continuous homomorphisms into the limit is continuous. -/
theorem continuous_lift {M : Type*} [MulOneClass M] [TopologicalSpace M] (f : ∀ n, M →* G n)
    (hf : ∀ n x, r n (f (n + 1) x) = f n x) (hc : ∀ n, Continuous (f n)) :
    Continuous (r.lift f hf) :=
  (r.continuous_iff).mpr fun n ↦ by simpa using hc n

/-- For Hausdorff groups and continuous transition maps, the compatible families form a closed
subset of the product. -/
theorem isClosed_lim [∀ n, T2Space (G n)] (hr : ∀ n, Continuous (r n)) :
    IsClosed (r.lim : Set (∀ n, G n)) := by
  convert isClosed_iInter fun n ↦
    isClosed_eq ((hr n).comp (continuous_apply (n + 1))) (continuous_apply (A := G) n) using 1
  ext g
  simp

/-- For compact Hausdorff groups and continuous transition maps, the limit is compact. -/
theorem compactSpace_lim [∀ n, T2Space (G n)] [∀ n, CompactSpace (G n)]
    (hr : ∀ n, Continuous (r n)) : CompactSpace r.lim :=
  isCompact_iff_compactSpace.mp (r.isClosed_lim hr).isCompact

/-! ### Neighbourhoods -/

/-- The composites of continuous transition maps are continuous. -/
theorem continuous_transitionOfLE (hr : ∀ n, Continuous (r n)) {m n : ℕ} (h : m ≤ n) :
    Continuous (r.transitionOfLE h) := by
  induction n, h using Nat.le_induction with
  | base => simpa using continuous_id
  | succ n h ih =>
    rw [r.transitionOfLE_succ_right h]
    exact ih.comp (hr n)

/-- The composites of transition maps that are open quotient maps are open quotient maps. -/
theorem isOpenQuotientMap_transitionOfLE (hr : ∀ n, IsOpenQuotientMap (r n)) {m n : ℕ}
    (h : m ≤ n) : IsOpenQuotientMap (r.transitionOfLE h) := by
  induction n, h using Nat.le_induction with
  | base => simpa using IsOpenQuotientMap.id
  | succ n h ih =>
    rw [r.transitionOfLE_succ_right h]
    exact ih.comp (hr n)

/-- For continuous transition maps, a set is a neighbourhood of a point `g` of the limit exactly
when, for all large `n`, it contains the preimage of a neighbourhood of the `n`-th coordinate
of `g`. -/
theorem mem_nhds_iff_eventually (hr : ∀ n, Continuous (r n)) {g : r.lim} {s : Set r.lim} :
    s ∈ 𝓝 g ↔ ∀ᶠ n in atTop, ∃ U ∈ 𝓝 (r.proj n g), r.proj n ⁻¹' U ⊆ s := by
  have hanti : Antitone fun n ↦ comap (r.proj n) (𝓝 (r.proj n g)) := fun m n h ↦ by
    have hmn : r.proj m = r.transitionOfLE h ∘ r.proj n := funext fun x ↦ by simp
    beta_reduce
    rw [hmn, ← comap_comap]
    exact comap_mono ((r.continuous_transitionOfLE hr h).tendsto _).le_comap
  have hnhds : 𝓝 g = ⨅ n, comap (r.proj n) (𝓝 (r.proj n g)) := by
    have hproj (n : ℕ) : ⇑(r.proj n) = Function.eval n ∘ Subtype.val := funext (r.proj_apply n)
    rw [IsInducing.subtypeVal.nhds_eq_comap, nhds_pi, Filter.pi, comap_iInf]
    exact iInf_congr fun n ↦ comap_comap.trans
      (congrArg₂ comap (hproj n).symm (congrArg 𝓝 (r.proj_apply n g).symm))
  rw [hnhds, mem_iInf_of_directed hanti.directed_ge]
  refine ⟨fun ⟨n, hn⟩ ↦ (eventually_ge_atTop n).mono fun m hm ↦ mem_comap.mp (hanti hm hn),
    fun h ↦ ?_⟩
  obtain ⟨n, hn⟩ := h.exists
  exact ⟨n, mem_comap.mpr hn⟩

/-- Every neighbourhood of `1` in the limit contains the kernel of the projection to `Gₙ`, for all
large `n`. The transition maps need not be continuous. -/
theorem eventually_ker_proj_subset {s : Set r.lim} (hs : s ∈ 𝓝 1) :
    ∀ᶠ n in atTop, ((r.proj n).ker : Set r.lim) ⊆ s := by
  rw [IsInducing.subtypeVal.nhds_eq_comap, nhds_pi, mem_comap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨I, U, hU, hUt⟩ := Filter.mem_pi'.mp ht
  refine (eventually_ge_atTop (I.sup id)).mono fun n hn g hg ↦ hts (hUt fun i hi ↦ ?_)
  have hg' : (g : ∀ n, G n) n = 1 := (r.proj_apply n g).symm.trans ((r.proj n).mem_ker.mp hg)
  have hin : i ≤ n := (Finset.le_sup (f := id) hi).trans hn
  rw [← r.transitionOfLE_coe hin, hg', map_one]
  exact mem_of_mem_nhds (hU i)

/-! ### Dense maps into the limit -/

/-- For continuous transition maps, a map into the limit has dense range if all its coordinates have
dense range. -/
theorem denseRange_of_denseRange_proj (hr : ∀ n, Continuous (r n)) {X : Type*} {f : X → r.lim}
    (hf : ∀ n, DenseRange fun x ↦ r.proj n (f x)) : DenseRange f := fun g ↦ by
  refine mem_closure_iff_nhds.mpr fun s hs ↦ ?_
  obtain ⟨n, U, hU, hUs⟩ := ((r.mem_nhds_iff_eventually hr).mp hs).exists
  obtain ⟨_, hxU, x, rfl⟩ := mem_closure_iff_nhds.mp (hf n _) U hU
  exact ⟨f x, hUs hxU, x, rfl⟩

/-- For continuous surjective transition maps, a map into the limit has dense range exactly when all
its coordinates have dense range. -/
theorem denseRange_iff_denseRange_proj (hr : ∀ n, Continuous (r n))
    (hs : ∀ n, Function.Surjective (r n)) {X : Type*} {f : X → r.lim} :
    DenseRange f ↔ ∀ n, DenseRange fun x ↦ r.proj n (f x) :=
  ⟨fun hf n ↦ (r.proj_surjective hs n).denseRange.comp hf (r.continuous_proj n),
    r.denseRange_of_denseRange_proj hr⟩

section Hom

variable {r} {H : ℕ → Type*} [∀ n, Group (H n)] [∀ n, TopologicalSpace (H n)] {s : GroupTower H}

/-- A morphism of towers with continuous components induces a continuous homomorphism of the
limits. -/
theorem Hom.continuous_limMap (f : Hom r s) (hf : ∀ n, Continuous (f.app n)) :
    Continuous f.limMap :=
  s.continuous_iff.mpr fun n ↦ ((hf n).comp (r.continuous_proj n)).congr fun g ↦ by simp

omit [∀ n, TopologicalSpace (G n)] in
/-- Let `f` be a morphism of towers whose source has surjective transition maps and whose target has
continuous ones. If the components of `f` have dense range, then so does the induced homomorphism of
the limits. It need not be surjective, even if all components are. -/
theorem Hom.denseRange_limMap (f : Hom r s) (hr : ∀ n, Function.Surjective (r n))
    (hs : ∀ n, Continuous (s n)) (hf : ∀ n, DenseRange (f.app n)) : DenseRange f.limMap :=
  s.denseRange_of_denseRange_proj hs fun n ↦ by
    have h : (fun g ↦ s.proj n (f.limMap g)) = f.app n ∘ r.proj n := funext fun g ↦ by simp
    rw [h, DenseRange, (r.proj_surjective hr n).range_comp]
    exact hf n

end Hom

/-! ### Open and proper projections -/

/-- If the transition maps are open quotient maps, then so are the projections from the limit. -/
theorem isOpenQuotientMap_proj (hr : ∀ n, IsOpenQuotientMap (r n)) (n : ℕ) :
    IsOpenQuotientMap (r.proj n) := by
  refine ⟨r.proj_surjective (fun n ↦ (hr n).surjective) n, r.continuous_proj n,
    IsOpenMap.of_nhds_le fun g s hs ↦ ?_⟩
  obtain ⟨m, ⟨U, hU, hUs⟩, hnm⟩ := (((r.mem_nhds_iff_eventually fun n ↦ (hr n).continuous).mp
    (mem_map.mp hs)).and (eventually_ge_atTop n)).exists
  have hU' := (r.isOpenQuotientMap_transitionOfLE hr hnm).isOpenMap.image_mem_nhds hU
  rw [proj_apply, transitionOfLE_coe, ← r.proj_apply] at hU'
  refine mem_of_superset hU' ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨x, rfl⟩ := r.proj_surjective (fun n ↦ (hr n).surjective) m u
  simpa using hUs hu

/-- If the transition maps are proper, then so are the projections from the limit. For topological
groups and transition maps that are open quotient maps this says that the projections have compact
kernels if the transition maps do, by `MonoidHom.isProperMap_iff_isCompact_ker`. -/
theorem isProperMap_proj (hr : ∀ n, IsProperMap (r n)) (n : ℕ) : IsProperMap (r.proj n) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨r.continuous_proj n, fun 𝒰 y hy ↦ ?_⟩
  -- Properness of `rₙ₊ₖ` lifts a limit in `Gₙ₊ₖ` of the image of `𝒰` to a limit in `Gₙ₊ₖ₊₁`.
  have hstep (k : ℕ) (x : G (n + k)) (hx : Tendsto (r.proj (n + k)) 𝒰 (𝓝 x)) :
      ∃ x', r (n + k) x' = x ∧ Tendsto (r.proj (n + (k + 1))) 𝒰 (𝓝 x') := by
    refine (isProperMap_iff_ultrafilter.mp (hr (n + k))).2
      (𝒰 := 𝒰.map (r.proj (n + (k + 1)))) ?_
    refine tendsto_map'_iff.mpr (hx.congr fun g ↦ ?_)
    rw [Function.comp_apply, proj_apply, proj_apply]
    exact (r.map_coe_succ (n + k) g).symm
  choose! lift hlift using hstep
  let z (k : ℕ) : G (n + k) := Nat.rec y (fun k x ↦ lift k x) k
  have hz (k : ℕ) : Tendsto (r.proj (n + k)) 𝒰 (𝓝 (z k)) := by
    induction k with
    | zero => exact hy
    | succ k ih => exact (hlift k _ ih).2
  obtain ⟨g, hg⟩ := r.exists_coe_add_eq n z fun k ↦ (hlift k _ (hz k)).1
  refine ⟨g, (r.proj_apply n g).trans (hg 0), tendsto_id'.mp <|
    tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun m ↦ ?_)⟩
  have hm := ((r.continuous_transitionOfLE (fun n ↦ (hr n).continuous)
    (Nat.le_add_left m n)).tendsto _).comp (hz m)
  rw [← hg m, transitionOfLE_coe] at hm
  exact hm.congr fun x ↦ by simp

/-- For topological groups, if the transition maps are proper and one of the groups is locally
compact, then the limit is locally compact. -/
theorem locallyCompactSpace_lim [∀ n, IsTopologicalGroup (G n)] (hr : ∀ n, IsProperMap (r n))
    (n : ℕ) [WeaklyLocallyCompactSpace (G n)] : LocallyCompactSpace r.lim :=
  have := (r.isProperMap_proj hr n).weaklyLocallyCompactSpace
  inferInstance

/-! ### Homomorphisms out of the limit -/

/-- A continuous homomorphism from the limit whose image has no small subgroups is trivial on the
kernel of the projection to `Gₙ`, for all large `n`. This applies to homomorphisms with finite image
in a T₁ group, and to all continuous homomorphisms to `GLₘ(ℂ)`. -/
theorem eventually_ker_proj_le_ker {M : Type*} [Group M] [TopologicalSpace M] (φ : r.lim →ₜ* M)
    (hφ : HasNoSmallSubgroups (φ : r.lim →* M).range) :
    ∀ᶠ n in atTop, (r.proj n).ker ≤ (φ : r.lim →* M).ker := by
  let ψ : r.lim →ₜ* (φ : r.lim →* M).range :=
    ⟨(φ : r.lim →* M).rangeRestrict, φ.continuous.subtype_mk _⟩
  obtain ⟨N, hN, h⟩ := ψ.exists_mem_nhds_one_forall_le_ker_of_hasNoSmallSubgroups hφ
  exact (r.eventually_ker_proj_subset hN).mono fun n hn ↦
    (h _ hn).trans_eq (φ : r.lim →* M).ker_rangeRestrict

/-- If the transition maps are open quotient maps, then a continuous homomorphism from the limit
whose image has no small subgroups factors through the projection to some `Gₙ`. -/
theorem exists_comp_proj_eq (hr : ∀ n, IsOpenQuotientMap (r n)) {M : Type*} [Group M]
    [TopologicalSpace M] (φ : r.lim →ₜ* M)
    (hφ : HasNoSmallSubgroups (φ : r.lim →* M).range) :
    ∃ (n : ℕ) (ψ : G n →ₜ* M), ∀ g, ψ (r.proj n g) = φ g := by
  obtain ⟨n, hn⟩ := (r.eventually_ker_proj_le_ker φ hφ).exists
  let p : r.lim →ₜ* G n := ⟨r.proj n, r.continuous_proj n⟩
  exact ⟨n, .liftOfIsQuotientMap p (r.isOpenQuotientMap_proj hr n).isQuotientMap φ hn,
    fun g ↦ ContinuousMonoidHom.liftOfIsQuotientMap_comp_apply p _ φ hn g⟩

/-- If the transition maps are open quotient maps, then a continuous homomorphism with finite image
from the limit to a T₁ group factors through the projection to some `Gₙ`. -/
theorem exists_comp_proj_eq_of_finite_range (hr : ∀ n, IsOpenQuotientMap (r n)) {M : Type*}
    [Group M] [TopologicalSpace M] [T1Space M] (φ : r.lim →ₜ* M) (hφ : (Set.range φ).Finite) :
    ∃ (n : ℕ) (ψ : G n →ₜ* M), ∀ g, ψ (r.proj n g) = φ g :=
  have : Finite (φ : r.lim →* M).range := by
    rw [← SetLike.coe_sort_coe, Set.finite_coe_iff, MonoidHom.coe_range]
    simpa using hφ
  r.exists_comp_proj_eq hr φ hasNoSmallSubgroups_of_discreteTopology

/-! ### Changing the transition maps by inner automorphisms -/

/-- The isomorphism `TauCeti.GroupTower.limEquivConj` from the limit of a tower to the limit of a
conjugated tower, as an isomorphism of topological groups. -/
def limContinuousMulEquivConj [∀ n, SeparatelyContinuousMul (G n)] {x y : ∀ n, G n}
    (h : ∀ n, y n * (r n (y (n + 1)))⁻¹ = x n) : r.lim ≃ₜ* (r.conj x).lim where
  toMulEquiv := r.limEquivConj h
  continuous_toFun := (r.conj x).continuous_iff.mpr fun n ↦ by
    simpa using ((r.continuous_proj n).const_mul (y n)).mul_const (y n)⁻¹
  continuous_invFun := r.continuous_iff.mpr fun n ↦ by
    simpa using (((r.conj x).continuous_proj n).const_mul (y n)⁻¹).mul_const (y n)

@[simp]
theorem coe_limContinuousMulEquivConj_apply [∀ n, SeparatelyContinuousMul (G n)]
    {x y : ∀ n, G n} (h : ∀ n, y n * (r n (y (n + 1)))⁻¹ = x n) (g : r.lim) (n : ℕ) :
    (r.limContinuousMulEquivConj h g : ∀ n, G n) n = y n * (g : ∀ n, G n) n * (y n)⁻¹ :=
  r.coe_limEquivConj_apply h g n

@[simp]
theorem coe_limContinuousMulEquivConj_symm_apply [∀ n, SeparatelyContinuousMul (G n)]
    {x y : ∀ n, G n} (h : ∀ n, y n * (r n (y (n + 1)))⁻¹ = x n) (g : (r.conj x).lim) (n : ℕ) :
    ((r.limContinuousMulEquivConj h).symm g : ∀ n, G n) n =
      (y n)⁻¹ * (g : ∀ n, G n) n * y n :=
  r.coe_limEquivConj_symm_apply h g n

end TauCeti.GroupTower
