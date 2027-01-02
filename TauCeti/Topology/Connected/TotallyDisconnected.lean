/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Regular

/-!
# Total disconnectedness of discrete sets and of a universe lift

A discrete set is totally disconnected, since a preconnected discrete set has at most one point.
So is the image of a compact totally disconnected set under a map to a Hausdorff space that is
continuous and injective on it (`IsTotallyDisconnected.image_of_injOn`). A compact totally
disconnected set can be split into a part close to a given point and the rest
(`IsTotallyDisconnected.exists_isCompact_isClosed_disjoint`).
In a `T₁` space every finite set is discrete (`Set.Finite.isDiscrete`), which is how a finite
ω-limit set is shown to be a single point. Likewise a continuous map from a preconnected space to a
discrete space is constant, so it is the constant map at its limit along any nontrivial filter
(`Continuous.eq_const_of_tendsto`). On a locally connected space, a function that is continuous near
a point with values in a totally disconnected space is constant near that point
(`ContinuousOn.eventually_eq_of_locallyConnectedSpace`). So a function on a product `X × Y`, with
`Y` locally connected, that is continuous in the second variable near a point does not depend on
that variable near the point (`Filter.Eventually.eventually_eq_of_continuousAt_prodMk`), and its
continuity is continuity in the first variable
(`Filter.Eventually.eventually_continuousAt_prodMk_iff`). Two functions to a totally disconnected
space, each continuous on one of two open sets covering a preconnected set, are constant there, with
the same value, if they agree on the overlap (`IsPreconnected.exists_eqOn_const_of_eqOn_inter`,
`IsPreconnected.eq_of_eqOn_inter`). So, if the space is a group with continuous subtraction, two
solutions `(a, b)` of the equation `b = a + g` on the overlap, with `a` continuous on the first open
set and `b` continuous on the second, differ by a constant
(`IsPreconnected.exists_eq_add_of_eq_add`). In a totally
disconnected space every connected component is a single point, so the projection to the connected
components is injective (`ConnectedComponents.mk_injective`). A space that acts faithfully on a
totally disconnected space with continuous orbit maps is totally disconnected
(`TotallyDisconnectedSpace.of_continuous_smul`). More generally an injective family of maps
into a totally disconnected space with continuous evaluations has a totally disconnected
parameter space (`TotallyDisconnectedSpace.of_injective_continuous_apply`).

The universe lift `ULift X` of a topological space embeds into `X` via `ULift.down`
(`Topology.IsEmbedding.uliftDown`), so it is totally disconnected when `X` is. Mathlib records the
analogous transport for compactness (`ULift.compactSpace`) and the separation axioms; this instance
completes the profinite instance stack on `ULift X`, which the universal properties of free
pro-`p` groups need when a target group has to be lifted to the universe of the generating set.
-/

public section

universe u v

/-- **A discrete set is totally disconnected.** -/
theorem IsDiscrete.isTotallyDisconnected {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsDiscrete s) : IsTotallyDisconnected s := fun _t hts ht ↦
  ht.isDiscrete_iff_subsingleton.1 (hs.mono hts)

open Set Topology in
/-- The image of a compact totally disconnected set under a map to a Hausdorff space that is
continuous and injective on it is totally disconnected. -/
theorem IsTotallyDisconnected.image_of_injOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} (hKd : IsTotallyDisconnected K)
    (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K) (hinj : InjOn f K) :
    IsTotallyDisconnected (f '' K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.2 hKd
  rw [← range_domRestrict, (((continuousOn_iff_continuous_domRestrict.1 hf).isClosedEmbedding
    hinj.injective).isEmbedding).isTotallyDisconnected_range]
  infer_instance

open Topology in
/-- **Splitting a compact totally disconnected set.** In an `R₁` space, for example in a topological
group, a compact totally disconnected set `K` is covered by two disjoint closed compact sets, one of
which is contained in a given neighbourhood of a given point of `K`. -/
theorem IsTotallyDisconnected.exists_isCompact_isClosed_disjoint {X : Type*} [TopologicalSpace X]
    [R1Space X] {K : Set X} (hKd : IsTotallyDisconnected K) (hK : IsCompact K) {x : X} (hx : x ∈ K)
    {A : Set X} (hA : A ∈ 𝓝 x) :
    ∃ B B' : Set X, (IsCompact B ∧ IsClosed B) ∧ (IsCompact B' ∧ IsClosed B') ∧ Disjoint B B' ∧
      K ⊆ B ∪ B' ∧ x ∈ B ∧ B ⊆ A := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.2 hKd
  obtain ⟨S, hS, hxS, hSA⟩ := exists_isClopen_mem_of_isOpen
    (isOpen_interior.preimage continuous_subtypeVal) (x := (⟨x, hx⟩ : K))
    (mem_interior_iff_mem_nhds.2 hA)
  have hS₁ := hS.isClosed.isCompact.image continuous_subtypeVal
  have hS₂ := hS.compl.isClosed.isCompact.image continuous_subtypeVal
  refine ⟨_, _, ⟨hS₁.closure, isClosed_closure⟩, ⟨hS₂.closure, isClosed_closure⟩,
    Set.disjoint_left.2 fun y hy hy' ↦ ?_, fun y hy ↦ ?_, subset_closure ⟨_, hxS, rfl⟩,
    fun y hy ↦ ?_⟩
  · simp only [hS₁.closure_eq_biUnion_inseparable, hS₂.closure_eq_biUnion_inseparable,
      Set.mem_iUnion₂] at hy hy'
    obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := hy
    obtain ⟨_, ⟨b, hb, rfl⟩, h'⟩ := hy'
    exact hb (Topology.IsInducing.subtypeVal.inseparable_iff.1 (h.trans h'.symm) |>.eq ▸ ha)
  · by_cases h : ⟨y, hy⟩ ∈ S
    exacts [.inl (subset_closure ⟨_, h, rfl⟩), .inr (subset_closure ⟨_, h, rfl⟩)]
  · simp only [hS₁.closure_eq_biUnion_inseparable, Set.mem_iUnion₂] at hy
    obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := hy
    exact interior_subset ((h.mem_open_iff isOpen_interior).1 (hSA ha))

open Filter Topology in
/-- **A continuous map from a preconnected space to a discrete space is constant at its limit.** If
it tends to `x` along a nontrivial filter, then it is the constant map at `x`. -/
theorem Continuous.eq_const_of_tendsto {X Y : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] [DiscreteTopology Y] {f : X → Y} (hf : Continuous f) {l : Filter X}
    [l.NeBot] {y : Y} (h : Tendsto f l (𝓝 y)) : f = Function.const X y :=
  funext fun x => tendsto_const_nhds_iff.1 <|
    h.congr fun x' => hf.isConst_of_preconnectedSpace x' x

open Topology in
/-- On a locally connected space, a function to a totally disconnected space that is continuous on a
neighbourhood of a point is constant near that point. -/
theorem ContinuousOn.eventually_eq_of_locallyConnectedSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyConnectedSpace X] [TotallyDisconnectedSpace Y] {f : X → Y}
    {s : Set X} {x : X} (hf : ContinuousOn f s) (hs : s ∈ 𝓝 x) : ∀ᶠ y in 𝓝 x, f y = f x := by
  filter_upwards [connectedComponentIn_mem_nhds hs] with y hy
  exact (isPreconnected_connectedComponentIn.image f
    (hf.mono (connectedComponentIn_subset s x))).subsingleton (Set.mem_image_of_mem f hy)
      (Set.mem_image_of_mem f (mem_connectedComponentIn (mem_of_mem_nhds hs)))

section Prod

open Set Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [LocallyConnectedSpace Y] [TotallyDisconnectedSpace Z] {f : X × Y → Z} {x : X} {y : Y}

/-- Let `Y` be locally connected and `Z` totally disconnected. If a function `f : X × Y → Z` is
continuous in the second variable at every point near `(x, y)`, then near `(x, y)` it does not
depend on the second variable. -/
theorem Filter.Eventually.eventually_eq_of_continuousAt_prodMk
    (hf : ∀ᶠ p : X × Y in 𝓝 (x, y), ContinuousAt (fun y' ↦ f (p.fst, y')) p.snd) :
    ∀ᶠ p : X × Y in 𝓝 (x, y), f p = f (p.fst, y) := by
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hf
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hf
  filter_upwards [hP.prodMk_nhds (connectedComponentIn_mem_nhds hQ)] with ⟨x', y'⟩ ⟨hx', hy'⟩
  exact (isPreconnected_connectedComponentIn.image (fun w ↦ f (x', w)) fun w hw ↦
    (hPQ hx' (connectedComponentIn_subset _ _ hw)).continuousWithinAt).subsingleton
      (mem_image_of_mem _ hy') (mem_image_of_mem _ (mem_connectedComponentIn hQ.self_of_nhds))

/-- Let `Y` be locally connected and `Z` totally disconnected. If a function `f : X × Y → Z` is
continuous in the second variable at every point near `(x, y)`, then for `y'` near `y` it is
continuous at `(x, y')` if and only if it is continuous in the first variable at `(x, y)`. -/
theorem Filter.Eventually.eventually_continuousAt_prodMk_iff
    (hf : ∀ᶠ p : X × Y in 𝓝 (x, y), ContinuousAt (fun y' ↦ f (p.fst, y')) p.snd) :
    ∀ᶠ y' in 𝓝 y, ContinuousAt f (x, y') ↔ ContinuousAt (fun x' ↦ f (x', y)) x := by
  filter_upwards [(Continuous.prodMk_right x).continuousAt.eventually
    hf.eventually_eq_of_continuousAt_prodMk.eventually_nhds] with y' hy'
  exact (continuousAt_congr hy').trans
    ⟨fun h ↦ h.comp (f := fun x' ↦ (x', y')) (by fun_prop), fun h ↦ h.fst'⟩

end Prod

open Set in
/-- Let two open sets `U` and `V` cover a preconnected set `s`, and let `f` and `g` be functions to
a nonempty totally disconnected space, continuous on `s ∩ U` and on `s ∩ V` respectively, that agree
on `s ∩ (U ∩ V)`. Then `f` on `s ∩ U` and `g` on `s ∩ V` are constant, with the same value. -/
theorem IsPreconnected.exists_eqOn_const_of_eqOn_inter {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TotallyDisconnectedSpace Y] [Nonempty Y] {s U V : Set X}
    (hs : IsPreconnected s) (hU : IsOpen U) (hV : IsOpen V) (hsUV : s ⊆ U ∪ V) {f g : X → Y}
    (hf : ContinuousOn f (s ∩ U)) (hg : ContinuousOn g (s ∩ V)) (hfg : EqOn f g (s ∩ (U ∩ V))) :
    ∃ c, EqOn f (Function.const X c) (s ∩ U) ∧ EqOn g (Function.const X c) (s ∩ V) := by
  classical
  -- The function equal to `f` on `U` and to `g` off `U` is continuous on `s`.
  have hfU : EqOn (U.piecewise f g) f (s ∩ U) := (piecewise_eqOn U f g).mono inter_subset_right
  have hgV : EqOn (U.piecewise f g) g (s ∩ V) :=
    (eqOn_piecewise U).2 ⟨fun z hz ↦ hfg ⟨hz.1.1, hz.2, hz.1.2⟩, eqOn_refl _ _⟩
  have hcont : ContinuousOn (U.piecewise f g) s := continuousOn_of_locally_continuousOn fun z hz ↦
    (hsUV hz).elim (fun hzU ↦ ⟨U, hU, hzU, hf.congr hfU⟩) fun hzV ↦ ⟨V, hV, hzV, hg.congr hgV⟩
  obtain ⟨c, hc⟩ := Function.isConstOn_iff_exists_eqOn_const.1 <|
    subsingleton_image_iff.1 (hs.image _ hcont).subsingleton
  exact ⟨c, hfU.symm.trans (hc.mono inter_subset_left), hgV.symm.trans (hc.mono inter_subset_left)⟩

open Set in
/-- Let two open sets `U` and `V` cover a preconnected set `s`, and let `f` and `g` be functions to
a totally disconnected space, continuous on `s ∩ U` and on `s ∩ V` respectively, that agree on
`s ∩ (U ∩ V)`. Then `f` on `s ∩ U` and `g` on `s ∩ V` take one and the same value. -/
theorem IsPreconnected.eq_of_eqOn_inter {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TotallyDisconnectedSpace Y] {s U V : Set X} (hs : IsPreconnected s) (hU : IsOpen U)
    (hV : IsOpen V) (hsUV : s ⊆ U ∪ V) {f g : X → Y} (hf : ContinuousOn f (s ∩ U))
    (hg : ContinuousOn g (s ∩ V)) (hfg : EqOn f g (s ∩ (U ∩ V))) {x y : X} (hx : x ∈ s ∩ U)
    (hy : y ∈ s ∩ V) : f x = g y :=
  have : Nonempty Y := ⟨f x⟩
  have ⟨_, hfc, hgc⟩ := hs.exists_eqOn_const_of_eqOn_inter hU hV hsUV hf hg hfg
  (hfc hx).trans (hgc hy).symm

open Set in
/-- Let two open sets `U` and `V` cover a preconnected set `s`, and let `g` be a function to a
totally disconnected group with continuous division. If `b = a * g` and `b' = a' * g` on
`s ∩ (U ∩ V)`, where `a` and `a'` are continuous on `s ∩ U` and `b` and `b'` are continuous on
`s ∩ V`, then there is a constant `c` with `a = c * a'` on `s ∩ U` and `b = c * b'` on `s ∩ V`. The
group need not be commutative, and `g` need not be continuous. -/
@[to_additive
/-- **Two solutions of a cocycle on a preconnected set differ by a constant.** Let two open sets `U`
and `V` cover a preconnected set `s`, and let `g` be a function to a totally disconnected group with
continuous subtraction. If `b = a + g` and `b' = a' + g` on `s ∩ (U ∩ V)`, where `a` and `a'` are
continuous on `s ∩ U` and `b` and `b'` are continuous on `s ∩ V`, then there is a constant `c` with
`a = c + a'` on `s ∩ U` and `b = c + b'` on `s ∩ V`. The group need not be commutative, and `g` need
not be continuous. -/]
theorem IsPreconnected.exists_eq_mul_of_eq_mul {X G : Type*} [TopologicalSpace X] [Group G]
    [TopologicalSpace G] [ContinuousDiv G] [TotallyDisconnectedSpace G] {s U V : Set X}
    (hs : IsPreconnected s) (hU : IsOpen U) (hV : IsOpen V) (hsUV : s ⊆ U ∪ V)
    {g a b a' b' : X → G} (ha : ContinuousOn a (s ∩ U)) (hb : ContinuousOn b (s ∩ V))
    (ha' : ContinuousOn a' (s ∩ U)) (hb' : ContinuousOn b' (s ∩ V))
    (hab : ∀ x ∈ s ∩ (U ∩ V), b x = a x * g x) (hab' : ∀ x ∈ s ∩ (U ∩ V), b' x = a' x * g x) :
    ∃ c, (∀ x ∈ s ∩ U, a x = c * a' x) ∧ ∀ x ∈ s ∩ V, b x = c * b' x := by
  obtain ⟨c, hcU, hcV⟩ := hs.exists_eqOn_const_of_eqOn_inter hU hV hsUV (ha.fun_div' ha')
    (hb.fun_div' hb') fun x hx ↦ by rw [hab x hx, hab' x hx, mul_div_mul_right_eq_div]
  exact ⟨c, fun x hx ↦ div_eq_iff_eq_mul.1 (hcU hx), fun x hx ↦ div_eq_iff_eq_mul.1 (hcV hx)⟩

/-- On a totally disconnected space every connected component is a single point, so the projection
to the connected components is injective. -/
theorem ConnectedComponents.mk_injective {X : Type*} [TopologicalSpace X]
    [TotallyDisconnectedSpace X] :
    Function.Injective (ConnectedComponents.mk : X → ConnectedComponents X) := fun x y h ↦ by
  simpa using ConnectedComponents.coe_eq_coe.1 h

/-- An injective family of maps into a totally disconnected space with continuous evaluations
has a totally disconnected parameter space. -/
theorem TotallyDisconnectedSpace.of_injective_continuous_apply {G X M : Type*}
    [TopologicalSpace G] [TopologicalSpace M] [TotallyDisconnectedSpace M]
    (f : G → X → M) (hf : Function.Injective f)
    (hcont : ∀ x : X, Continuous fun g ↦ f g x) : TotallyDisconnectedSpace G :=
  ⟨isTotallyDisconnected_of_image (continuous_pi hcont).continuousOn hf
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

/-- If `G` acts faithfully on a totally disconnected space `M` and every orbit map `g ↦ g • x` is
continuous, then `G` is totally disconnected. -/
theorem TotallyDisconnectedSpace.of_continuous_smul {G M : Type*} [TopologicalSpace G]
    [TopologicalSpace M] [SMul G M] [FaithfulSMul G M] [TotallyDisconnectedSpace M]
    (hcont : ∀ x : M, Continuous fun g : G ↦ g • x) : TotallyDisconnectedSpace G :=
  .of_injective_continuous_apply (fun g x ↦ g • x)
    smul_left_injective' hcont

/-- The universe lift of a totally disconnected space is totally disconnected. -/
instance ULift.totallyDisconnectedSpace {X : Type u} [TopologicalSpace X]
    [TotallyDisconnectedSpace X] : TotallyDisconnectedSpace (ULift.{v} X) :=
  Topology.IsEmbedding.uliftDown.isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
