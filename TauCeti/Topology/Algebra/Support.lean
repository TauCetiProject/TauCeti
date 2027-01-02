/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.ContinuousMap.CocompactMap
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Order.Compact

/-!
# Topological support of a translate

The topological support of a right translate of a function on a topological group, and of a
function transported along a homeomorphism, next to Mathlib's `mulTSupport_comp_eq_preimage`.

## Main results

* `TauCeti.tsupport_one_sub_smul_subset_sdiff_singleton`: scalar multiplication by `1 - ρ` with
  `ρ = 1` near `p` removes `p` from the topological support.
* `TauCeti.mulTSupport_comp_mul_right`: the topological multiplicative support of
  `fun y => f (y * x)` is the preimage of that of `f` under `(· * x)`, with additive version
  `TauCeti.tsupport_comp_add_right`.
* `TauCeti.mulTSupport_comp_div_right`: the topological multiplicative support of
  `fun y => f (y / x)` is the preimage of that of `f` under `(· / x)`, with additive version
  `TauCeti.tsupport_comp_sub_right`.
* `Homeomorph.tsupport_comp_symm`: transporting a function `F` along a homeomorphism `e` gives
  `F ∘ e⁻¹`, whose topological support is `e(tsupport F)`, with multiplicative version
  `Homeomorph.mulTSupport_comp_symm`.
* `Homeomorph.tsupport_comp_symm_subset_interior_image`: support in the interior of a set is
  transported to support in the interior of its image, with multiplicative version
  `Homeomorph.mulTSupport_comp_symm_subset_interior_image`.
* `TauCeti.preimage_one_subset_tsupport`: the set where a function equals one lies in its
  topological support.
* `TauCeti.eq_zero_of_notMem_tsupport_norm`: a section of a family of normed groups vanishes off
  the topological support of its fibre norm, `TauCeti.tsupport_norm_eq_closure_setOf_ne_zero`:
  that support is the closure of the set where the section does not vanish, and
  `TauCeti.tsupport_norm_smul_subset_left`: the topological support of the fibre norm of `c • X`
  lies in that of `c`.
* `Continuous.smul_of_continuousOn_of_tsupport_subset`: a continuous function supported
  in `U`, times a function continuous on `U`, is continuous.
* `Continuous.continuousOn_smul_comp_snd_of_continuousAt`: for `f` continuous,
  `(x, y) ↦ F (x, y) • f y` is continuous on `s ×ˢ univ` when `F` is continuous at every `(x, y)`
  with `x ∈ s` and `y ∈ tsupport f`.
* `Continuous.lt_of_support_subset_Icc_of_ne_zero`: a nonzero continuous function supported in
  `[a, b]`, in a partially ordered space where `a` is not isolated, forces `a < b`.
* `TauCeti.tsupport_snd_smul_fst_subset`: the topological support of `(x, y) ↦ f y • g x` lies in
  `tsupport g ×ˢ tsupport f`.
* `IsClosed.tsupport_subset_iff`: a function has topological support in a closed set `s` exactly
  when it vanishes off `s`, with multiplicative version `IsClosed.mulTSupport_subset_iff`.
* `TauCeti.tsupport_subset_of_tendsto`: a pointwise limit of functions vanishing off a closed set
  has topological support in that set.
* `TauCeti.disjoint_tsupport_iff_eventuallyEq`: a set is disjoint from the topological support of
  `f` exactly when `f` vanishes near it, with multiplicative version
  `TauCeti.disjoint_mulTSupport_iff_eventuallyEq`.
* `TauCeti.eventuallyEq_zero_of_tsupport_subset_Ioi`: a function whose topological support lies
  in `Set.Ioi a` vanishes near every point `r ≤ a`.
* `HasCompactSupport.comp_of_forall_mem_imp_mem`: a function of `Ψ y` that vanishes outside `T` is
  compactly supported when the preimage of `T` under `Ψ` lies in a compact set.
* `HasCompactSupport.comp_subtypeVal`: the restriction of a compactly supported function to a set
  containing its topological support is compactly supported.
* `HasCompactSupport.comp_cocompactMap`: the pullback of a compactly supported function along a
  cocompact map is compactly supported, with multiplicative version
  `HasCompactMulSupport.comp_cocompactMap`.
* `HasCompactSupport.comp_isProperMap`: the composite of a compactly supported function and a proper
  map is compactly supported, with multiplicative version `HasCompactMulSupport.comp_isProperMap`.
* `HasCompactSupport.comp_prodMk_right` and `HasCompactSupport.comp_prodMk_left`: the slices
  `y ↦ f (x, y)` and `x ↦ f (x, y)` of a compactly supported function on a product are compactly
  supported, with multiplicative versions `HasCompactMulSupport.comp_prodMk_right` and
  `HasCompactMulSupport.comp_prodMk_left`.
* `HasCompactSupport.of_graph` and `HasCompactSupport.of_shear`: a function vanishing where the
  graph point `(t, s t)`, or the sheared point `(t, y + s t)`, leaves the topological support of a
  compactly supported function is compactly supported.
* `HasCompactSupport.of_tsupport_subset_ball`: in a proper space, a function whose topological
  support lies in a ball is compactly supported, with multiplicative version
  `HasCompactMulSupport.of_mulTSupport_subset_ball`.
* `HasCompactSupport.of_tsupport_subset_image`: a function whose topological support lies in the
  image of a compact set under a map continuous on it is compactly supported, with multiplicative
  version `HasCompactMulSupport.of_mulTSupport_subset_image`.
* `HasCompactSupport.mono_of_eq_zero`: a function vanishing wherever a compactly supported
  function vanishes is compactly supported, with multiplicative version
  `HasCompactMulSupport.mono_of_eq_one`.
* `HasCompactSupport.of_forall_mem_support_eq_one`: a function is compactly supported when a
  compactly supported function is equal to `1` on its support.
* `TauCeti.tsupport_subset_tsupport_of_forall_eq_one`: the topological support of `f` lies in that
  of `g` when `g` is equal to `1` on the topological support of `f`; likewise for their images
  under a map (`TauCeti.image_tsupport_subset_of_forall_eq_one`).
* `IsCompact.hasCompactSupport_indicator_sub`: a translate `x ↦ s.indicator f (x - a)` of the
  indicator of a compact set in a topological additive group is compactly supported.
* `TauCeti.hasCompactSupport_pi_iff`: a function with values in a finite product is compactly
  supported exactly when every coordinate is, with multiplicative version
  `TauCeti.hasCompactMulSupport_pi_iff`.
* `TauCeti.tsupport_pi`: the topological support of a function with values in a finite product is
  the union of those of its coordinates, with multiplicative version `TauCeti.mulTSupport_pi`.
* `HasCompactSupport.fintype_prod`: a product `x ↦ ∏ᵢ gᵢ (xᵢ)` of compactly supported functions
  of the coordinates is compactly supported on the product space.
* `TauCeti.sum_eventuallyEq_of_notMem_tsupport`: near a point outside the topological supports
  of all summands but one, a finite sum agrees with that summand, with multiplicative version
  `TauCeti.prod_eventuallyEq_of_notMem_mulTSupport`.
* `TauCeti.apply_sum_smul_eq_sum_sq_mul_of_notMem_tsupport`: a functional that depends only on
  the germ at `x` and is quadratic under scaling does not mix functions whose topological
  supports at `x` are disjoint.
* `TauCeti.exists_continuous_abs_le_fun_smul_eq`: a continuous scalar function multiplying a
  compactly supported function can be replaced by a globally bounded continuous one.
-/

public section

namespace TauCeti

variable {X G : Type*} [TopologicalSpace X] [Group X] [SeparatelyContinuousMul X] [One G]

/-- The topological multiplicative support of a right translate `fun y => f (y * x)` is the
preimage of the topological multiplicative support under the translation. -/
@[to_additive /-- The topological support of a translate `fun y => f (y + x)` is the preimage of
the topological support under the translation. -/]
theorem mulTSupport_comp_mul_right (f : X → G) (x : X) :
    (mulTSupport fun y => f (y * x)) = (· * x) ⁻¹' mulTSupport f :=
  mulTSupport_comp_eq_preimage f (Homeomorph.mulRight x)

/-- The topological multiplicative support of a right translate is the preimage of the
topological multiplicative support under the opposite translation. -/
@[to_additive /-- The topological support of a translate is the translated topological
support. -/]
theorem mulTSupport_comp_div_right (f : X → G) (x : X) :
    (mulTSupport fun y => f (y / x)) = (· / x) ⁻¹' mulTSupport f := by
  simpa [div_eq_mul_inv, Function.comp_def] using
    mulTSupport_comp_eq_preimage f (Homeomorph.mulRight x⁻¹)

section Prod

variable {Y R M : Type*} [Zero R] [Zero M] [SMulWithZero R M]

omit [TopologicalSpace X] [Group X] [SeparatelyContinuousMul X] in
/-- The function `(x, y) ↦ f y • g x` is supported in `support g ×ˢ support f`. -/
theorem support_snd_smul_fst_subset (f : Y → R) (g : X → M) :
    Function.support (fun p : X × Y ↦ f p.2 • g p.1) ⊆ Function.support g ×ˢ Function.support f :=
  fun _ hp ↦ ⟨right_ne_zero_of_smul hp, left_ne_zero_of_smul hp⟩

omit [Group X] [SeparatelyContinuousMul X] in
/-- The function `(x, y) ↦ f y • g x` is supported in `tsupport g ×ˢ tsupport f`. -/
theorem tsupport_snd_smul_fst_subset [TopologicalSpace Y] (f : Y → R) (g : X → M) :
    tsupport (fun p : X × Y ↦ f p.2 • g p.1) ⊆ tsupport g ×ˢ tsupport f :=
  closure_minimal ((support_snd_smul_fst_subset f g).trans
    (Set.prod_mono (subset_tsupport _) (subset_tsupport _)))
    ((isClosed_tsupport _).prod (isClosed_tsupport _))

end Prod

open scoped Topology in
/-- A set `s` is disjoint from the topological multiplicative support of `f` exactly when `f` is
equal to `1` near `s`. -/
@[to_additive /-- A set `s` is disjoint from the topological support of `f` exactly when `f`
vanishes near `s`. -/]
theorem disjoint_mulTSupport_iff_eventuallyEq {Y M : Type*} [TopologicalSpace Y] [One M]
    {f : Y → M} {s : Set Y} : Disjoint s (mulTSupport f) ↔ f =ᶠ[𝓝ˢ s] 1 := by
  simp only [Set.disjoint_left, Filter.EventuallyEq, eventually_nhdsSet_iff_forall,
    notMem_mulTSupport_iff_eventuallyEq]

/-- The set where a function equals one lies in its topological support. -/
theorem preimage_one_subset_tsupport {Y M : Type*} [TopologicalSpace Y] [Zero M] [One M]
    [NeZero (1 : M)] (χ : Y → M) : χ ⁻¹' {1} ⊆ tsupport χ :=
  fun x hx => subset_tsupport χ <| by simp [Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx)]

open scoped Topology in
/-- A function whose topological support lies in `Set.Ioi a` vanishes near every point `r ≤ a`. -/
theorem eventuallyEq_zero_of_tsupport_subset_Ioi {Y M : Type*} [TopologicalSpace Y] [Preorder Y]
    [Zero M] {f : Y → M} {a : Y} (hf : tsupport f ⊆ Set.Ioi a) {r : Y} (hr : r ≤ a) :
    f =ᶠ[𝓝 r] 0 :=
  notMem_tsupport_iff_eventuallyEq.1 fun h ↦ (hf h).not_ge hr

/-- A section of a family of normed groups vanishes off the closed support of its fibre norm. -/
theorem eq_zero_of_notMem_tsupport_norm {B : Type*} [TopologicalSpace B] {E : B → Type*}
    [∀ x, NormedAddGroup (E x)] {X : ∀ x, E x} {x : B}
    (hx : x ∉ tsupport fun x ↦ ‖X x‖) : X x = 0 :=
  norm_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun x ↦ ‖X x‖) hx)

/-- The closed support of the fibre norm of a section of a family of normed groups is the closure
of the set where the section does not vanish. -/
theorem tsupport_norm_eq_closure_setOf_ne_zero {B : Type*} [TopologicalSpace B] {E : B → Type*}
    [∀ x, NormedAddGroup (E x)] (X : ∀ x, E x) :
    tsupport (fun x ↦ ‖X x‖) = closure {x | X x ≠ 0} := by
  simp only [tsupport, Function.support, norm_ne_zero_iff]

/-- The closed support of the fibre norm of `c • X`, for a section `X` of a family of seminormed
groups with a scalar action, lies in the closed support of `c`. -/
theorem tsupport_norm_smul_subset_left {B R : Type*} [TopologicalSpace B] [Zero R]
    {E : B → Type*} [∀ x, SeminormedAddGroup (E x)] [∀ x, SMulWithZero R (E x)] (c : B → R)
    (X : ∀ x, E x) : tsupport (fun x ↦ ‖c x • X x‖) ⊆ tsupport c :=
  closure_mono <| Function.support_subset_iff'.2 fun x hx ↦ by
    simp [Function.notMem_support.1 hx]

end TauCeti

/-- A function has topological multiplicative support in a closed set `s` exactly when it is equal
to `1` off `s`. -/
@[to_additive /-- A function has topological support in a closed set `s` exactly when it vanishes
off `s`. -/]
theorem IsClosed.mulTSupport_subset_iff {Y M : Type*} [TopologicalSpace Y] [One M] {f : Y → M}
    {s : Set Y} (hs : IsClosed s) : mulTSupport f ⊆ s ↔ ∀ x ∉ s, f x = 1 :=
  hs.closure_subset_iff.trans Function.mulSupport_subset_iff'

open scoped Topology in
/-- A pointwise limit of functions that vanish off a closed set `s` has topological support in `s`.
-/
theorem TauCeti.tsupport_subset_of_tendsto {ι X M : Type*} [TopologicalSpace X]
    [TopologicalSpace M] [T2Space M] [Zero M] {l : Filter ι} [l.NeBot] {s : Set X}
    (hs : IsClosed s) {f : ι → X → M} {g : X → M} (hf : ∀ i, ∀ x ∉ s, f i x = 0)
    (hg : ∀ x, Filter.Tendsto (fun i ↦ f i x) l (𝓝 (g x))) : tsupport g ⊆ s :=
  hs.tsupport_subset_iff.2 fun x hx ↦
    tendsto_nhds_unique (hg x) (tendsto_const_nhds.congr fun i ↦ (hf i x hx).symm)

namespace Continuous

/-- A function `b` continuous with topological support in `U`, times a function `a` continuous
on `U`, is continuous. The function `a` need not be continuous off `U`, and `U` need not be
open. -/
theorem smul_of_continuousOn_of_tsupport_subset {Z 𝕜 F : Type*} [TopologicalSpace Z]
    [TopologicalSpace 𝕜] [Zero F] [TopologicalSpace F] [SMulZeroClass 𝕜 F]
    [ContinuousSMul 𝕜 F] {a : Z → 𝕜} {b : Z → F} {U : Set Z} (hb : Continuous b)
    (hbU : tsupport b ⊆ U) (ha : ContinuousOn a U) : Continuous fun x ↦ a x • b x := by
  have hzero : ∀ x ∈ Uᶜ, b x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hbU h)
  refine continuous_of_tsupport fun x hx ↦ ?_
  have hxU : x ∈ U := hbU (tsupport_smul_subset_right _ _ hx)
  rw [← continuousWithinAt_univ, ← Set.union_compl_self U, continuousWithinAt_union]
  refine ⟨(ha x hxU).smul hb.continuousAt.continuousWithinAt, ?_⟩
  exact (continuousWithinAt_const.smul hb.continuousAt.continuousWithinAt).congr
    (fun y hy ↦ by simp [hzero y hy]) rfl

/-- For `f` continuous, the function `(x, y) ↦ F (x, y) • f y` is continuous on `s ×ˢ univ` as
soon as `F` is continuous at every `(x, y)` with `x ∈ s` and `y ∈ tsupport f`: off the support
of `f` the function vanishes near `(x, y)`. -/
theorem continuousOn_smul_comp_snd_of_continuousAt {X Y 𝕜 M : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace 𝕜] [Zero M] [TopologicalSpace M] [SMulZeroClass 𝕜 M]
    [ContinuousSMul 𝕜 M] {F : X × Y → 𝕜} {f : Y → M} {s : Set X} (hf : Continuous f)
    (hF : ∀ x ∈ s, ∀ y ∈ tsupport f, ContinuousAt F (x, y)) :
    ContinuousOn (fun p : X × Y ↦ F p • f p.2) (s ×ˢ Set.univ) := by
  rintro ⟨x, y⟩ ⟨hx, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hy : y ∈ tsupport f
  · exact (hF x hx y hy).smul (hf.continuousAt.comp continuousAt_snd)
  · have h0 : ∀ᶠ z in nhds y, f z = 0 := notMem_tsupport_iff_eventuallyEq.1 hy
    refine (continuousAt_const (y := (0 : M))).congr ?_
    filter_upwards [continuousAt_snd.eventually h0] with p hp
    simp only [hp, smul_zero]

open scoped Topology in
/-- If a nonzero continuous function on a partially ordered topological space, with values in a
T₁ space, is supported in `[a, b]` and `a` is not an isolated point, then `a < b`. -/
theorem lt_of_support_subset_Icc_of_ne_zero {X M : Type*} [TopologicalSpace X] [PartialOrder X]
    [Zero M] [TopologicalSpace M] [T1Space M] {f : X → M} {a b : X} [(𝓝[≠] a).NeBot]
    (hf : Continuous f) (hs : Function.support f ⊆ Set.Icc a b) (hne : f ≠ 0) : a < b := by
  have hn := Function.support_nonempty_iff.mpr hne
  refine (Set.nonempty_Icc.mp (hn.mono hs)).lt_of_ne fun h ↦ not_isOpen_singleton a ?_
  rw [← h, Set.Icc_self, hn.subset_singleton_iff] at hs
  exact hs ▸ hf.isOpen_support

end Continuous

namespace Homeomorph

variable {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y] [One α]

/-- The topological multiplicative support of a function transported along a homeomorphism `e`
is the image under `e` of its topological multiplicative support. -/
@[to_additive /-- The topological support of a function transported along a homeomorphism `e` is
the image under `e` of its topological support. -/]
theorem mulTSupport_comp_symm (e : X ≃ₜ Y) (F : X → α) :
    mulTSupport (F ∘ e.symm) = e '' mulTSupport F := by
  rw [e.image_eq_preimage_symm, mulTSupport_comp_eq_preimage]

/-- A function whose topological multiplicative support lies in the interior of `s`, transported
along a homeomorphism `e`, has topological multiplicative support in the interior of `e(s)`. -/
@[to_additive /-- A function supported in the interior of `s`, transported along a homeomorphism
`e`, is supported in the interior of `e(s)`. -/]
theorem mulTSupport_comp_symm_subset_interior_image (e : X ≃ₜ Y) {F : X → α} {s : Set X}
    (h : mulTSupport F ⊆ interior s) : mulTSupport (F ∘ e.symm) ⊆ interior (e '' s) := by
  rw [e.mulTSupport_comp_symm, ← e.image_interior]
  exact Set.image_mono h

end Homeomorph

/-- A function of `Ψ y` that vanishes outside `T` is compactly supported when the preimage under
`Ψ` of `T` lies in a compact set. -/
theorem HasCompactSupport.comp_of_forall_mem_imp_mem {X Y Z : Type*} [TopologicalSpace X]
    [R1Space X] [Zero Z] {Ψ : X → Y} {T : Set Y} {K : Set X} (hK : IsCompact K)
    (hΨK : ∀ y, Ψ y ∈ T → y ∈ K) {k : Y → Z}
    (hkz : ∀ z ∉ T, k z = 0) : HasCompactSupport fun y ↦ k (Ψ y) :=
  HasCompactSupport.intro hK fun y hy ↦ hkz _ fun h ↦ hy (hΨK y h)

/-- The restriction of a function to a set `U` containing its support closure has compact support
if the function does. -/
theorem HasCompactSupport.comp_subtypeVal {X M : Type*} [TopologicalSpace X] [Zero M]
    {f : X → M} {U : Set X} (hf : HasCompactSupport f) (h : tsupport f ⊆ U) :
    HasCompactSupport (fun x : U ↦ f x) :=
  HasCompactSupport.intro' (K := ((↑) : U → X) ⁻¹' tsupport f)
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hf (by simpa using h))
    ((isClosed_tsupport f).preimage continuous_subtypeVal) fun x hx ↦
      image_eq_zero_of_notMem_tsupport (x := (x : X)) hx

/-- The pullback `g ∘ f` of a function with compact multiplicative support along a cocompact map
`f` has compact multiplicative support. -/
@[to_additive /-- The pullback `g ∘ f` of a compactly supported function along a cocompact map `f`
is compactly supported. -/]
theorem HasCompactMulSupport.comp_cocompactMap {X Y M : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [One M] {g : Y → M} (hg : HasCompactMulSupport g) (f : CocompactMap X Y) :
    HasCompactMulSupport (g ∘ f) :=
  (f.isCompact_preimage_of_isClosed hg (isClosed_mulTSupport g)).of_isClosed_subset
    (isClosed_mulTSupport _) (mulTSupport_comp_subset_preimage g (map_continuous f))

/-- The composite of a function with compact multiplicative support and a proper map has compact
multiplicative support. -/
@[to_additive /-- The composite of a compactly supported function and a proper map is compactly
supported. -/]
theorem HasCompactMulSupport.comp_isProperMap {X Y M : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [One M] {f : Y → M} (hf : HasCompactMulSupport f) {g : X → Y}
    (hg : IsProperMap g) : HasCompactMulSupport (f ∘ g) :=
  (hg.isCompact_preimage hf).of_isClosed_subset (isClosed_mulTSupport _)
    (mulTSupport_comp_subset_preimage f hg.continuous)

/-- A slice `y ↦ f (x, y)` of a function with compact multiplicative support on a product has
compact multiplicative support. -/
@[to_additive HasCompactSupport.comp_prodMk_right /-- A slice `y ↦ f (x, y)` of a compactly
supported function on a product is compactly supported. -/]
theorem HasCompactMulSupport.comp_prodMk_right {X Y M : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [One M] {f : X × Y → M} (hf : HasCompactMulSupport f)
    (x : X) : HasCompactMulSupport fun y ↦ f (x, y) :=
  have hK : IsClosed (Prod.mk x ⁻¹' mulTSupport f) :=
    (isClosed_mulTSupport f).preimage (.prodMk_right x)
  .intro' ((hf.isCompact.image continuous_snd).of_isClosed_subset hK fun y hy ↦ ⟨(x, y), hy, rfl⟩)
    hK fun _ hy ↦ image_eq_one_of_notMem_mulTSupport hy

/-- A slice `x ↦ f (x, y)` of a function with compact multiplicative support on a product has
compact multiplicative support. -/
@[to_additive HasCompactSupport.comp_prodMk_left /-- A slice `x ↦ f (x, y)` of a compactly
supported function on a product is compactly supported. -/]
theorem HasCompactMulSupport.comp_prodMk_left {X Y M : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [One M] {f : X × Y → M} (hf : HasCompactMulSupport f)
    (y : Y) : HasCompactMulSupport fun x ↦ f (x, y) :=
  have hK : IsClosed ((·, y) ⁻¹' mulTSupport f) :=
    (isClosed_mulTSupport f).preimage (.prodMk_left y)
  .intro' ((hf.isCompact.image continuous_fst).of_isClosed_subset hK fun x hx ↦ ⟨(x, y), hx, rfl⟩)
    hK fun _ hx ↦ image_eq_one_of_notMem_mulTSupport hx

/-- In a proper space, a function whose topological multiplicative support lies in a ball has
compact multiplicative support. -/
@[to_additive /-- In a proper space, a function whose topological support lies in a ball has
compact support. -/]
theorem HasCompactMulSupport.of_mulTSupport_subset_ball {X β : Type*} [PseudoMetricSpace X]
    [ProperSpace X] [One β] {g : X → β} {c : X} {r : ℝ} (h : mulTSupport g ⊆ Metric.ball c r) :
    HasCompactMulSupport g :=
  .of_mulSupport_subset_isCompact (isCompact_closedBall c r)
    ((subset_mulTSupport g).trans (h.trans Metric.ball_subset_closedBall))

/-- A function whose topological multiplicative support lies in the image `g '' K` of a compact
set `K` under a map `g` continuous on `K` has compact multiplicative support. -/
@[to_additive /-- A function whose topological support lies in the image `g '' K` of a compact set
`K` under a map `g` continuous on `K` has compact support. -/]
theorem HasCompactMulSupport.of_mulTSupport_subset_image {X Y β : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [One β] {K : Set X} (hK : IsCompact K) {g : X → Y}
    (hg : ContinuousOn g K) {ψ : Y → β} (h : mulTSupport ψ ⊆ g '' K) : HasCompactMulSupport ψ :=
  (hK.image_of_continuousOn hg).of_isClosed_subset (isClosed_mulTSupport ψ) h

/-- A function equal to `1` wherever a function with compact multiplicative support is equal to
`1` has compact multiplicative support. -/
@[to_additive /-- A function vanishing wherever a compactly supported function vanishes is
compactly supported. -/]
theorem HasCompactMulSupport.mono_of_eq_one {X β γ : Type*} [TopologicalSpace X] [One β] [One γ]
    {f : X → β} {g : X → γ} (hf : HasCompactMulSupport f) (hg : ∀ x, f x = 1 → g x = 1) :
    HasCompactMulSupport g :=
  hf.mono <| Function.mulSupport_subset_iff'.2 fun x hx ↦ hg x (Function.notMem_mulSupport.1 hx)

/-- A function is compactly supported when a compactly supported function is equal to `1` on its
support. -/
theorem HasCompactSupport.of_forall_mem_support_eq_one {X β γ : Type*} [TopologicalSpace X]
    [Zero β] [One β] [NeZero (1 : β)] [Zero γ] {f : X → β} {g : X → γ} (hf : HasCompactSupport f)
    (hfg : ∀ x ∈ Function.support g, f x = 1) : HasCompactSupport g :=
  hf.mono fun x hx ↦ by
    rw [Function.mem_support, hfg x hx]
    exact one_ne_zero

open Filter Set in
open scoped Topology in
/-- Cutting a function off by `1 - ρ`, where `ρ = 1` near `p`, removes `p` from its
closed support without enlarging that support elsewhere. -/
theorem TauCeti.tsupport_one_sub_smul_subset_sdiff_singleton {X R M : Type*}
    [TopologicalSpace X] [Ring R] [AddCommGroup M] [Module R M]
    {φ : X → M} {ρ : X → R} {s : Set X} {p : X} (hφ : tsupport φ ⊆ s)
    (hρ : ρ =ᶠ[𝓝 p] fun _ ↦ 1) :
    tsupport (fun x ↦ (1 - ρ x) • φ x) ⊆ s \ {p} := by
  intro x hx
  refine ⟨hφ (tsupport_smul_subset_right _ _ hx), ?_⟩
  rintro rfl
  exact notMem_tsupport_iff_eventuallyEq.2
    (hρ.mono fun y hy ↦ by simp [hy]) hx

/-- The topological support of `f` lies in that of `g` when `g` is equal to `1` on the topological
support of `f`. -/
theorem TauCeti.tsupport_subset_tsupport_of_forall_eq_one {X β γ : Type*} [TopologicalSpace X]
    [Zero β] [Zero γ] [One γ] [NeZero (1 : γ)] {f : X → β} {g : X → γ}
    (hfg : ∀ x ∈ tsupport f, g x = 1) : tsupport f ⊆ tsupport g :=
  fun x hx ↦ subset_tsupport g <| by
    rw [Function.mem_support, hfg x hx]
    exact one_ne_zero

/-- The image of the topological support of `f` under a map `h` lies in a set `U` when the image of
the topological support of `g` does and `g` is equal to `1` on the topological support of `f`. -/
theorem TauCeti.image_tsupport_subset_of_forall_eq_one {X Y β γ : Type*} [TopologicalSpace X]
    [Zero β] [Zero γ] [One γ] [NeZero (1 : γ)] {f : X → β} {g : X → γ} {h : X → Y} {U : Set Y}
    (hfg : ∀ x ∈ tsupport f, g x = 1) (hg : h '' tsupport g ⊆ U) : h '' tsupport f ⊆ U :=
  (Set.image_mono (tsupport_subset_tsupport_of_forall_eq_one hfg)).trans hg

/-- The indicator of a compact set `s`, translated by `a`, has compact support: the support of
`x ↦ s.indicator f (x - a)` lies in the compact set `s + a`. -/
theorem IsCompact.hasCompactSupport_indicator_sub {G M : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [Zero M] {s : Set G} (hs : IsCompact s) (f : G → M) (a : G) :
    HasCompactSupport fun x ↦ s.indicator f (x - a) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hs.image (f := fun x : G ↦ x + a) (continuous_id.add continuous_const))
    fun x hx ↦ ⟨x - a, ?_, sub_add_cancel x a⟩
  by_contra h
  exact hx (Set.indicator_of_notMem h _)

/-- A product `x ↦ ∏ᵢ gᵢ (xᵢ)` of compactly supported functions of the coordinates is compactly
supported on the product space: it vanishes off the compact set `∏ᵢ tsupport gᵢ`. -/
theorem HasCompactSupport.fintype_prod {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {M : Type*} [CommMonoidWithZero M] {g : ∀ i, X i → M}
    (hg : ∀ i, HasCompactSupport (g i)) :
    HasCompactSupport fun x : ∀ i, X i ↦ ∏ i, g i (x i) := by
  refine .intro' (isCompact_univ_pi hg) (isClosed_set_pi fun i _ ↦ isClosed_tsupport (g i))
    fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := not_forall.1 fun h ↦ hx (Set.mem_univ_pi.2 h)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)

/-- A function of `t` that vanishes whenever the point `(t, s t)` of the graph of `s` lies outside
the topological support of a compactly supported `φ` on `X × Y` is compactly supported: it vanishes
off the compact projection of `tsupport φ`. -/
theorem HasCompactSupport.of_graph {X Y M N : Type*} [TopologicalSpace X] [R1Space X]
    [TopologicalSpace Y] [Zero M] [Zero N] {φ : X × Y → M} (hφc : HasCompactSupport φ)
    {s : X → Y} {F : X → N} (hF : ∀ t, (t, s t) ∉ tsupport φ → F t = 0) : HasCompactSupport F :=
  .intro (hφc.isCompact.image continuous_fst) fun t ht ↦ hF t fun h ↦ ht ⟨_, h, rfl⟩

/-- A function on `X × G` that vanishes wherever the shear `(t, y) ↦ (t, y + s t)`, for a
continuous `s`, leaves the topological support of a compactly supported `g` is compactly
supported: it vanishes off the compact image of `tsupport g` under the inverse shear. -/
theorem HasCompactSupport.of_shear {X G M N : Type*} [TopologicalSpace X] [R1Space X] [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [Zero M] [Zero N] {g : X × G → M}
    (hgc : HasCompactSupport g) {s : X → G} (hs : Continuous s) {F : X × G → N}
    (hF : ∀ p : X × G, (p.1, p.2 + s p.1) ∉ tsupport g → F p = 0) : HasCompactSupport F :=
  .intro (hgc.isCompact.image (f := fun q : X × G ↦ (q.1, q.2 - s q.1)) (by fun_prop))
    fun p hp ↦ hF p fun h ↦ hp ⟨_, h, by simp⟩

namespace TauCeti

/-- A function with values in a finite product has compact multiplicative support exactly when
each coordinate has compact multiplicative support. -/
@[to_additive /-- A function with values in a finite product is compactly supported exactly when
each coordinate is compactly supported. -/]
theorem hasCompactMulSupport_pi_iff {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {M : ι → Type*} [∀ i, One (M i)] {f : X → ∀ i, M i} :
    HasCompactMulSupport f ↔ ∀ i, HasCompactMulSupport (f · i) := by
  simp [hasCompactMulSupport_iff_eventuallyEq, Filter.EventuallyEq, funext_iff]

/-- The topological multiplicative support of a function with values in a finite product is the
union of those of its coordinates. -/
@[to_additive /-- The topological support of a function with values in a finite product is the
union of those of its coordinates. -/]
theorem mulTSupport_pi {X ι : Type*} [TopologicalSpace X] [Finite ι] {M : ι → Type*}
    [∀ i, One (M i)] (f : X → ∀ i, M i) : mulTSupport f = ⋃ i, mulTSupport (f · i) := by
  simp only [mulTSupport]
  rw [← closure_iUnion_of_finite]
  congr 1
  ext x
  simp [Function.ne_iff]

open scoped Topology in
/-- Near a point outside the topological multiplicative supports of all `f j` with `j ∈ s` and
`j ≠ i`, the product `∏ j ∈ s, f j` agrees with `f i`. -/
@[to_additive /-- Near a point outside the topological supports of all `f j` with `j ∈ s` and
`j ≠ i`, the sum `∑ j ∈ s, f j` agrees with `f i`. -/]
theorem prod_eventuallyEq_of_notMem_mulTSupport {X M κ : Type*} [TopologicalSpace X]
    [CommMonoid M] {s : Finset κ} {f : κ → X → M} {x : X} {i : κ} (hi : i ∈ s)
    (h : ∀ j ∈ s, j ≠ i → x ∉ mulTSupport (f j)) : (∏ j ∈ s, f j) =ᶠ[𝓝 x] f i := by
  classical
  have h₁ : ∀ᶠ y in 𝓝 x, ∀ j ∈ s.erase i, f j y = 1 := (Filter.eventually_all_finset _).2
    fun j hj ↦ notMem_mulTSupport_iff_eventuallyEq.1 (h j (Finset.mem_of_mem_erase hj)
      (Finset.ne_of_mem_erase hj))
  filter_upwards [h₁] with y hy
  rw [Finset.prod_apply, ← Finset.mul_prod_erase s _ hi, Finset.prod_eq_one hy, mul_one]

open scoped Topology in
/-- Let `Q` be a functional of functions `X → M` that depends only on the germ at `x` and satisfies
`Q (a • φ) = a ^ 2 * Q φ`. If `x` lies in the topological support of at most one `v j`, then
`Q (∑ j, c j • v j) = ∑ j, c j ^ 2 * Q (v j)`. -/
theorem apply_sum_smul_eq_sum_sq_mul_of_notMem_tsupport {X R M κ : Type*} [TopologicalSpace X]
    [Semiring R] [AddCommMonoid M] [SMulZeroClass R M] [Fintype κ] {v : κ → X → M} {x : X}
    (Q : (X → M) → R) (hQ : ∀ (a : R) φ, Q (a • φ) = a ^ 2 * Q φ)
    (hQx : ∀ φ ψ, φ =ᶠ[𝓝 x] ψ → Q φ = Q ψ) (c : κ → R)
    (hv : ∀ i j, i ≠ j → x ∈ tsupport (v i) → x ∉ tsupport (v j)) :
    Q (∑ j, c j • v j) = ∑ j, c j ^ 2 * Q (v j) := by
  classical
  -- `Q` vanishes on functions vanishing near `x`, since such a function is `0 • 0` near `x`.
  have hzero : ∀ φ : X → M, φ =ᶠ[𝓝 x] 0 → Q φ = 0 := fun φ hφ ↦ by
    rw [hQx φ ((0 : R) • 0) (hφ.trans (.of_eq (smul_zero _).symm)), hQ, zero_pow two_ne_zero,
      zero_mul]
  have hzero' : ∀ j, x ∉ tsupport (v j) → c j ^ 2 * Q (v j) = 0 := fun j hj ↦ by
    rw [hzero _ (notMem_tsupport_iff_eventuallyEq.1 hj), mul_zero]
  by_cases hx : ∃ i, x ∈ tsupport (v i)
  · obtain ⟨i, hi⟩ := hx
    have hi' : ∀ j ≠ i, x ∉ tsupport (v j) := fun j hj ↦ hv i j (Ne.symm hj) hi
    rw [hQx _ _ (sum_eventuallyEq_of_notMem_tsupport (f := fun j ↦ c j • v j) (Finset.mem_univ i)
        fun j _ hj hx ↦ hi' j hj (tsupport_smul_subset_right (fun _ ↦ c j) (v j) hx)), hQ,
      Finset.sum_eq_single i (fun j _ hj ↦ hzero' j (hi' j hj)) (by simp)]
  · push Not at hx
    rw [Finset.sum_eq_zero fun j _ ↦ hzero' j (hx j)]
    refine hzero _ ((Filter.eventually_all.2 fun j ↦
      notMem_tsupport_iff_eventuallyEq.1 (hx j)).mono fun y hy ↦ ?_)
    simp [Finset.sum_apply, hy]

/-- For a continuous scalar function `g` valued in a linearly ordered additive group with an
order-closed topology and a function `f` with compact topological support, there exists a globally
bounded continuous function `g'` (with `0 ≤ C` and `∀ x, |g' x| ≤ C`) such that
`(fun x ↦ g' x • f x) = fun x ↦ g x • f x`, obtained by clamping `g` to `[-C, C]`. -/
theorem exists_continuous_abs_le_fun_smul_eq {X R V : Type*} [TopologicalSpace X]
    [AddGroup R] [LinearOrder R] [AddLeftMono R] [AddRightMono R]
    [TopologicalSpace R] [OrderClosedTopology R] [Zero V] [SMulZeroClass R V]
    {f : X → V} (hf : IsCompact (tsupport f)) {g : X → R} (hg : Continuous g) :
    ∃ C : R, 0 ≤ C ∧ ∃ g' : X → R, Continuous g' ∧ (∀ x, |g' x| ≤ C) ∧
      (fun x ↦ g' x • f x) = fun x ↦ g x • f x := by
  obtain ⟨C₁, hC₁⟩ := hf.bddAbove_image hg.continuousOn
  obtain ⟨C₂, hC₂⟩ := hf.bddBelow_image hg.continuousOn
  set C := max C₁ (max (-C₂) 0)
  have hC0 : 0 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : -C ≤ C := (neg_nonpos.2 hC0).trans hC0
  refine ⟨C, hC0, fun x ↦ max (-C) (min C (g x)), continuous_const.max (continuous_const.min hg),
    fun x ↦ abs_le'.2 ⟨max_le hC (min_le_left _ _), neg_le.2 (le_max_left _ _)⟩, funext fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · have h₁ : g x ≤ C := (hC₁ (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)
    have h₂ : -C ≤ g x := (neg_le.1 ((le_max_left (-C₂) 0).trans (le_max_right _ _))).trans
      (hC₂ (Set.mem_image_of_mem _ hx))
    dsimp only
    rw [min_eq_right h₁, max_eq_right h₂]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end TauCeti
