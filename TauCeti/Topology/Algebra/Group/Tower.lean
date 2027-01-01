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
import TauCeti.Topology.Compactness.InverseSystem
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
* `TauCeti.GroupTower.exists_mul_map_inv_eq_of_isCompact`,
  `TauCeti.GroupTower.subsingleton_limOne_of_compactSpace`: `lim¹` is trivial for towers of compact
  Hausdorff groups with continuous transition maps.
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
* `TauCeti.GroupTower.exists_forall_proj_eq_conj`,
  `TauCeti.GroupTower.exists_eq_conj_of_forall_proj_eq_conj`: the universal property of the limit
  for homomorphisms that are compatible only up to conjugation by elements of compact subgroups.
* `TauCeti.GroupTower.exists_forall_proj_eq_conj_of_le_map`: the existence part for subgroups that
  need not be compact, if each of them is contained in the image of the next one.
* `TauCeti.GroupTower.exists_continuousMulEquiv_lim`: for a tower of groups over `Γ` with
  commutative kernels and transition maps that are surjective on the kernels, a topological
  extension of `Γ` that maps to the tower up to conjugation is isomorphic to the limit, if it is
  embedded in the product and its kernel is the limit of the kernels.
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

/-- Let the `Gₙ` be Hausdorff and the transition maps continuous, and let `Aₙ ≤ Gₙ` be compact
subgroups that the transition maps preserve. Then every family `x` with `xₙ ∈ Aₙ` is of the form
`xₙ = yₙ rₙ(yₙ₊₁)⁻¹` with `yₙ ∈ Aₙ`. For compact groups `Gₙ` this says that `lim¹` is trivial
(`TauCeti.GroupTower.subsingleton_limOne_of_compactSpace`). The transition maps need not be
surjective, in contrast to `TauCeti.GroupTower.exists_mul_map_inv_eq`. -/
theorem exists_mul_map_inv_eq_of_isCompact [∀ n, SeparatelyContinuousMul (G n)]
    [∀ n, T2Space (G n)] (hr : ∀ n, Continuous (r n)) {A : ∀ n, Subgroup (G n)}
    (hA : ∀ n, IsCompact (A n : Set (G n))) (hrA : ∀ n, A (n + 1) ≤ (A n).comap (r n))
    {x : ∀ n, G n} (hx : ∀ n, x n ∈ A n) :
    ∃ y : ∀ n, G n, (∀ n, y n ∈ A n) ∧ ∀ n, y n * (r n (y (n + 1)))⁻¹ = x n := by
  have (n : ℕ) : CompactSpace (A n) := isCompact_iff_compactSpace.1 (hA n)
  -- The equations say that `y` is a compatible family for the maps `g ↦ xₙ rₙ(g)`.
  obtain ⟨y, hy⟩ := exists_forall_map_succ_eq_of_compact_t2 (S := fun n ↦ A n)
    (fun n g ↦ ⟨x n * r n g, mul_mem (hx n) (hrA n g.property)⟩)
    fun n ↦ (((hr n).comp continuous_subtypeVal).const_mul (x n)).subtype_mk _
  exact ⟨fun n ↦ y n, fun n ↦ (y n).property, fun n ↦
    mul_inv_eq_iff_eq_mul.2 (congrArg Subtype.val (hy n)).symm⟩

/-- **Towers of compact Hausdorff groups have trivial `lim¹`**, if the transition maps are
continuous. -/
theorem subsingleton_limOne_of_compactSpace [∀ n, SeparatelyContinuousMul (G n)]
    [∀ n, T2Space (G n)] [∀ n, CompactSpace (G n)] (hr : ∀ n, Continuous (r n)) :
    Subsingleton r.limOne := by
  refine subsingleton_of_forall_eq 1 fun a ↦ ?_
  induction a using Quotient.inductionOn with | h x => ?_
  obtain ⟨y, -, hy⟩ := r.exists_mul_map_inv_eq_of_isCompact hr (A := fun _ ↦ ⊤) (x := x.val)
    (fun n ↦ isCompact_univ) (fun _ _ _ ↦ trivial) fun _ ↦ trivial
  rw [one_def]
  exact r.limOne_mk_eq_mk_iff.2 ⟨y, fun n ↦ by simpa using hy n⟩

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
  obtain ⟨N, hN, h⟩ := (φ : r.lim →* M).rangeRestrict
    |>.exists_mem_nhds_one_forall_le_ker_of_hasNoSmallSubgroups
      (φ.continuous.subtype_mk _).continuousAt hφ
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

/-! ### Families that are compatible up to conjugation -/

section Conj

variable [∀ n, SeparatelyContinuousMul (G n)] {A : ∀ n, Subgroup (G n)}

/-- Let `fₙ : M → Gₙ` be compatible with the transition maps up to conjugation by `aₙ`. If
`yₙ rₙ(yₙ₊₁)⁻¹ = aₙ⁻¹`, then the conjugates of the `fₙ` by the `yₙ⁻¹` are the coordinates of a
homomorphism to the limit. -/
private theorem exists_forall_proj_eq_conj_of_mul_map_inv_eq {M : Type*} [Monoid M]
    [TopologicalSpace M] (f : ∀ n, M →ₜ* G n) {a y : ∀ n, G n}
    (ha : ∀ n x, r n (f (n + 1) x) = a n * f n x * (a n)⁻¹)
    (hy : ∀ n, y n * (r n (y (n + 1)))⁻¹ = (a n)⁻¹) :
    ∃ φ : M →ₜ* r.lim, ∀ n x, r.proj n (φ x) = (y n)⁻¹ * f n x * (y n)⁻¹⁻¹ := by
  -- The `fₙ` are compatible with the transition maps conjugated by the `aₙ⁻¹`.
  have hlift (n : ℕ) (x : M) : r.conj (fun n ↦ (a n)⁻¹) n (f (n + 1) x) = f n x := by
    rw [conj_apply, ha]
    group
  let ψ : M →ₜ* (r.conj fun n ↦ (a n)⁻¹).lim :=
    ⟨lift _ (fun n ↦ (f n : M →* G n)) hlift, continuous_lift _ _ hlift fun n ↦ (f n).continuous⟩
  refine ⟨(r.limContinuousMulEquivConj hy).symm.toContinuousMonoidHom.comp ψ, fun n x ↦ ?_⟩
  rw [inv_inv, proj_apply]
  exact (r.coe_limContinuousMulEquivConj_symm_apply hy (ψ x) n).trans <|
    congrArg (fun g ↦ (y n)⁻¹ * g * y n) (coe_lift_apply _ _ hlift x n)

/-- Let `Aₙ ≤ Gₙ` be subgroups such that `rₙ` maps `Aₙ₊₁` onto a group that contains `Aₙ`. Let
`fₙ : M → Gₙ` be continuous homomorphisms that are compatible with the transition maps up to
conjugation by elements of the `Aₙ`. Then there is a continuous homomorphism from `M` to the limit
whose coordinates are the `fₙ`, up to conjugation by elements of the `Aₙ`. The `Aₙ` need not be
compact, in contrast to `TauCeti.GroupTower.exists_forall_proj_eq_conj`. -/
theorem exists_forall_proj_eq_conj_of_le_map (hA : ∀ n, A n ≤ (A (n + 1)).map (r n))
    {M : Type*} [Monoid M] [TopologicalSpace M] (f : ∀ n, M →ₜ* G n)
    (hf : ∀ n, ∃ a ∈ A n, ∀ x, r n (f (n + 1) x) = a * f n x * a⁻¹) :
    ∃ φ : M →ₜ* r.lim, ∀ n, ∃ a ∈ A n, ∀ x, r.proj n (φ x) = a * f n x * a⁻¹ := by
  choose a haA ha using hf
  obtain ⟨y, hyA, hy⟩ := r.exists_mem_mul_map_inv_eq hA fun n ↦ inv_mem (haA n)
  obtain ⟨φ, hφ⟩ := r.exists_forall_proj_eq_conj_of_mul_map_inv_eq f ha hy
  exact ⟨φ, fun n ↦ ⟨(y n)⁻¹, inv_mem (hyA n), hφ n⟩⟩

/-- **Uniqueness of the limit of a tower of extensions with commutative kernels.** Let the `Gₙ` be
groups over `Γ` by homomorphisms `pₙ` whose kernels are commutative, such that `rₙ` maps the kernel
of `pₙ₊₁` onto the kernel of `pₙ`. Let
`E` be a group with a surjective homomorphism `q` to `Γ`, and let `fₙ : E → Gₙ` be homomorphisms
over `Γ` that are compatible with the transition maps up to conjugation by elements of the kernels.
Suppose that the `fₙ` embed `E` into the product of the `Gₙ`, and that every element of the limit
over `1 ∈ Γ` comes from `E`. Then there is an isomorphism of topological groups from `E` to the
limit whose coordinates are the `fₙ`, up to conjugation by elements of the kernels. -/
theorem exists_continuousMulEquiv_lim {Γ E : Type*} [Group Γ] [Group E] [TopologicalSpace E]
    {p : ∀ n, G n →* Γ} [∀ n, IsMulCommutative (p n).ker]
    (hker : ∀ n, (p n).ker ≤ (p (n + 1)).ker.map (r n)) {q : E →* Γ}
    (hq : Function.Surjective q) (f : ∀ n, E →* G n) (hpf : ∀ n e, p n (f n e) = q e)
    (hf : ∀ n, ∃ a ∈ (p n).ker, ∀ e, r n (f (n + 1) e) = a * f n e * a⁻¹)
    (hemb : IsEmbedding fun e n ↦ f n e)
    (hlim : ∀ g : r.lim, p 0 (r.proj 0 g) = 1 → ∃ e, ∀ n, f n e = r.proj n g) :
    ∃ φ : E ≃ₜ* r.lim, ∀ n, ∃ a ∈ (p n).ker, ∀ e, r.proj n (φ e) = a * f n e * a⁻¹ := by
  obtain ⟨φ, hφ⟩ := r.exists_forall_proj_eq_conj_of_le_map hker
    (fun n ↦ ⟨f n, (continuous_apply n).comp hemb.continuous⟩) hf
  choose a ha hφ using hφ
  replace hφ (n : ℕ) (e : E) : r.proj n (φ e) = a n * f n e * (a n)⁻¹ := hφ n e
  have hφq (e : E) : p 0 (r.proj 0 (φ e)) = q e := by
    rw [hφ, map_mul, map_mul, map_inv, (ha 0 : p 0 _ = 1), hpf, one_mul, inv_one, mul_one]
  -- Over `1 ∈ Γ` the coordinates of `φ` are the `fₙ`, because the kernels are commutative.
  have hφ1 (e : E) (he : q e = 1) (n : ℕ) : r.proj n (φ e) = f n e := by
    have h : a n * f n e = f n e * a n :=
      congrArg Subtype.val (mul_comm' (⟨a n, ha n⟩ : (p n).ker) ⟨f n e, (hpf n e).trans he⟩)
    rw [hφ, h, mul_inv_cancel_right]
  have hsurj : Function.Surjective φ := fun g ↦ by
    obtain ⟨e₀, he₀⟩ := hq (p 0 (r.proj 0 g))
    have h1 : p 0 (r.proj 0 (g * (φ e₀)⁻¹)) = 1 := by
      rw [map_mul, map_inv, map_mul, map_inv, hφq, he₀, mul_inv_cancel]
    obtain ⟨e, he⟩ := hlim _ h1
    have hqe : q e = 1 := by rw [← hpf 0, he, h1]
    refine ⟨e * e₀, ?_⟩
    rw [map_mul, ← eq_mul_inv_iff_mul_eq]
    exact r.lim_ext fun n ↦ by rw [hφ1 e hqe, he]
  have hind : IsInducing φ := by
    refine .of_comp (g := fun g n ↦ (a n)⁻¹ * r.proj n g * a n) φ.continuous
      (continuous_pi fun n ↦ ((r.continuous_proj n).const_mul _).mul_const _) ?_
    convert hemb.isInducing using 1
    ext e n
    simp only [Function.comp_apply, hφ]
    group
  have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).2 fun e he ↦ by
    have hqe : q e = 1 := by rw [← hφq, he, map_one, map_one]
    refine hemb.injective (funext fun n ↦ ?_)
    rw [← hφ1 e hqe, he, map_one, map_one]
  let ψ := MulEquiv.ofBijective φ ⟨hinj, hsurj⟩
  exact ⟨⟨ψ, φ.continuous, (ψ.toEquiv.toHomeomorphOfIsInducing hind).continuous_invFun⟩,
    fun n ↦ ⟨a n, ha n, hφ n⟩⟩

variable [∀ n, T2Space (G n)]

/-- Let the `Gₙ` be Hausdorff and the transition maps continuous, and let `Aₙ ≤ Gₙ` be compact
subgroups that the transition maps preserve. Let `fₙ : M → Gₙ` be continuous homomorphisms that are
compatible with the transition maps up to conjugation by elements of the `Aₙ`. Then there is a
continuous homomorphism from `M` to the limit whose coordinates are the `fₙ`, up to conjugation by
elements of the `Aₙ`. -/
theorem exists_forall_proj_eq_conj (hr : ∀ n, Continuous (r n))
    (hA : ∀ n, IsCompact (A n : Set (G n))) (hrA : ∀ n, A (n + 1) ≤ (A n).comap (r n))
    {M : Type*} [Monoid M] [TopologicalSpace M] (f : ∀ n, M →ₜ* G n)
    (hf : ∀ n, ∃ a ∈ A n, ∀ x, r n (f (n + 1) x) = a * f n x * a⁻¹) :
    ∃ φ : M →ₜ* r.lim, ∀ n, ∃ a ∈ A n, ∀ x, r.proj n (φ x) = a * f n x * a⁻¹ := by
  choose a haA ha using hf
  obtain ⟨y, hyA, hy⟩ := r.exists_mul_map_inv_eq_of_isCompact hr hA hrA fun n ↦ inv_mem (haA n)
  obtain ⟨φ, hφ⟩ := r.exists_forall_proj_eq_conj_of_mul_map_inv_eq f ha hy
  exact ⟨φ, fun n ↦ ⟨(y n)⁻¹, inv_mem (hyA n), hφ n⟩⟩

/-- Let the `Gₙ` be Hausdorff and the transition maps continuous, and let `Aₙ ≤ Gₙ` be compact
subgroups that the transition maps preserve. If the coordinates of two maps to the limit are
conjugate by elements of the `Aₙ`, then the two maps are conjugate by an element of the limit whose
coordinates lie in the `Aₙ`. -/
theorem exists_eq_conj_of_forall_proj_eq_conj (hr : ∀ n, Continuous (r n))
    (hA : ∀ n, IsCompact (A n : Set (G n))) (hrA : ∀ n, A (n + 1) ≤ (A n).comap (r n))
    {X : Type*} {φ ψ : X → r.lim}
    (h : ∀ n, ∃ a ∈ A n, ∀ x, r.proj n (ψ x) = a * r.proj n (φ x) * a⁻¹) :
    ∃ g : r.lim, (∀ n, r.proj n g ∈ A n) ∧ ∀ x, ψ x = g * φ x * g⁻¹ := by
  simp only [proj_apply] at h ⊢
  choose a haA ha using h
  -- The `aₙ` are compatible up to elements of `Aₙ` that centralize the `n`-th coordinates of `φ`.
  let Z (n : ℕ) : Subgroup (G n) := .centralizer (Set.range fun x ↦ (φ x : ∀ n, G n) n)
  have hZ (n : ℕ) (g : G n) : g ∈ Z n ↔ ∀ x, (φ x : ∀ n, G n) n * g = g * (φ x : ∀ n, G n) n := by
    simp only [Z, Subgroup.mem_centralizer_iff, Set.forall_mem_range]
  have hx (n : ℕ) : (a n)⁻¹ * r n (a (n + 1)) ∈ A n ⊓ Z n := by
    refine Subgroup.mem_inf.2
      ⟨mul_mem (inv_mem (haA n)) (hrA n (haA (n + 1))), (hZ n _).2 fun x ↦ ?_⟩
    have hφψ := congrArg (r n) (ha (n + 1) x)
    rw [map_coe_succ, map_mul, map_mul, map_inv, map_coe_succ, ha, eq_mul_inv_iff_mul_eq] at hφψ
    rw [mul_assoc, ← hφψ]
    group
  obtain ⟨y, hyA, hy⟩ := r.exists_mul_map_inv_eq_of_isCompact hr (A := fun n ↦ A n ⊓ Z n)
    (fun n ↦ (hA n).inter_right (Set.isClosed_centralizer _))
    (fun n g hg ↦ ⟨hrA n hg.1, (hZ n _).2 fun x ↦ by
      simpa using congrArg (r n) ((hZ (n + 1) g).1 hg.2 x)⟩) hx
  refine ⟨⟨fun n ↦ a n * y n, r.mem_lim.2 fun n ↦ ?_⟩, fun n ↦ mul_mem (haA n) (hyA n).1,
    fun x ↦ r.lim_ext fun n ↦ ?_⟩
  · rw [map_mul, ← inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hy, inv_mul_cancel_right]
  · have := (hZ n _).1 (hyA n).2 x
    simp only [proj_apply, Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply, ha]
    rw [mul_inv_rev, mul_assoc (a n) (y n), ← this]
    group

end Conj

end TauCeti.GroupTower
