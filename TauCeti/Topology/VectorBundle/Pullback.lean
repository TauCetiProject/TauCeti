/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Topology.FiberBundle.Pullback.Atlas
public import TauCeti.Topology.FiberBundle.Pullback.Section
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Fibres and linear charts of pullback bundles

The fibres of `f *ᵖ E` inherit their additive group, topological module, normed and inner product
structures, their scalar towers and their finite dimension from `E (f x)`. Mathlib supplies the
additive monoid and module structures. The topological group structures let fibrewise linear
equivalences between pullbacks, such as the pullback `x ↦ e (f x)` of a family of fibrewise linear
equivalences `e`, induce maps of total spaces with continuous inverses. The normed instances and the
completeness of the fibres allow the orthonormal frame bundle and the Grassmann bundle of a pullback
to use exactly the original fibre metrics, with no transport or renorming. The topology of the fibre
norm is Mathlib's pullback fibre topology itself, not merely equal to it after unfolding, so
Mathlib's `FiberBundle.pullback` and `VectorBundle.pullback` apply to statements that take the fibre
topology from the norm, such as those about smooth sections with fibre inner products over an open
subset. A pulled-back linear trivialization also induces the original fibre equivalence at the image
point (`Bundle.Trivialization.linearEquivAt_pullback`, `Bundle.Trivialization.linearMapAt_pullback`,
`Bundle.Trivialization.continuousLinearEquivAt_pullback` and
`Bundle.Trivialization.continuousLinearMapAt_pullback`), and reads coordinates back into the fibre
as the original one does (`Bundle.Trivialization.symm_pullback`,
`Bundle.Trivialization.pullback_symmL_apply`). The continuous linear transition between two
pulled-back charts is the original transition at the image point
(`Bundle.Trivialization.coordChangeL_pullback`). Near a point over the base set of a linear
trivialization `e` of `E`, a section of `f *ᵖ E` is the combination of the pullbacks of the constant
sections of `e` given by a basis of the model fibre
(`Bundle.Trivialization.eventually_eq_sum_repr_smul_sectionPullback`). Restricting a chart whose
source lies in the base set of a trivialization to an open subset gives a chart whose source lies in
the base set of the trivialization pulled back along the inclusion
(`Bundle.Trivialization.subtypeRestr_source_subset_pullback_baseSet`). The pullbacks of
trivializations along the two projections of a product have the product of their base sets as the
intersection of their base sets (`Bundle.Trivialization.prod_baseSet_eq_inter_pullback`). Hom
coordinates between pullbacks by two different base maps, at independent source and target base
points, agree with the original source and target coordinates at the image points, with no base-set
hypotheses (`ContinuousLinearMap.inCoordinates_pullback`). On the common chart domain, so do the
coordinates of a bilinear form on the fibres of two pullbacks along the same map
(`ContinuousLinearMap.inCoordinates_pullback_of_mem₂`).
-/

public section

open Bundle
open scoped Topology

namespace Bundle.Pullback

variable {B B' : Type*} {E : B → Type*} (f : B' → B)

/-- A pullback fibre carries the additive group structure of the original fibre. -/
instance instAddCommGroup [∀ b, AddCommGroup (E b)] (x : B') : AddCommGroup ((f *ᵖ E) x) :=
  inferInstanceAs (AddCommGroup (E (f x)))

/-- Addition and negation on a pullback fibre are continuous when they are on the original
fibre. -/
instance instIsTopologicalAddGroup [∀ b, AddCommGroup (E b)] [∀ b, TopologicalSpace (E b)]
    [∀ b, IsTopologicalAddGroup (E b)] (x : B') : IsTopologicalAddGroup ((f *ᵖ E) x) :=
  inferInstanceAs (IsTopologicalAddGroup (E (f x)))

/-- Scalar multiplication on a pullback fibre is continuous when it is on the original fibre. -/
instance instContinuousSMul {R : Type*} [Semiring R] [TopologicalSpace R]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module R (E b)] [∀ b, TopologicalSpace (E b)]
    [∀ b, ContinuousSMul R (E b)] (x : B') : ContinuousSMul R ((f *ᵖ E) x) :=
  inferInstanceAs (ContinuousSMul R (E (f x)))

/-- Scalar multiplications on a pullback fibre form a tower when they do on the original fibre,
for instance the real and complex scalar multiplications of a complex vector bundle. -/
instance instIsScalarTower {R S : Type*} [Semiring R] [Semiring S] [SMul R S]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module R (E b)] [∀ b, Module S (E b)]
    [∀ b, IsScalarTower R S (E b)] (x : B') : IsScalarTower R S ((f *ᵖ E) x) :=
  inferInstanceAs (IsScalarTower R S (E (f x)))

/-- A pullback fibre is a finite module when the original fibre is. Over a field, this says that the
fibres of the pullback of a bundle with finite-dimensional fibres are finite-dimensional. -/
instance instModuleFinite {R : Type*} [Semiring R] [∀ b, AddCommMonoid (E b)]
    [∀ b, Module R (E b)] (x : B') [Module.Finite R (E (f x))] : Module.Finite R ((f *ᵖ E) x) :=
  inferInstanceAs (Module.Finite R (E (f x)))

/-- A pullback fibre carries the normed additive group structure of the original fibre. Its
topology is Mathlib's pullback fibre topology `instTopologicalSpacePullback`, the one in which
`FiberBundle.pullback` is stated, so that the pullback of a bundle with normed fibres is a fibre
bundle for the topology of the fibre norms. -/
instance instNormedAddCommGroup [∀ b, NormedAddCommGroup (E b)] (x : B') :
    NormedAddCommGroup ((f *ᵖ E) x) :=
  letI : NormedAddCommGroup ((f *ᵖ E) x) := inferInstanceAs (NormedAddCommGroup (E (f x)))
  { this with
    toMetricSpace := @MetricSpace.replaceTopology _ (instTopologicalSpacePullback E f x)
      this.toMetricSpace rfl
    dist_eq := this.dist_eq }

/-- Scalar multiplication on a normed pullback fibre has the original norm bound. -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜]
    [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace 𝕜 (E b)] (x : B') :
    NormedSpace 𝕜 ((f *ᵖ E) x) :=
  inferInstanceAs (NormedSpace 𝕜 (E (f x)))

/-- The inner product on a pullback fibre is the original fibre inner product. -/
instance instInnerProductSpace {𝕜 : Type*} [RCLike 𝕜]
    [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace 𝕜 (E b)] (x : B') :
    InnerProductSpace 𝕜 ((f *ᵖ E) x) :=
  inferInstanceAs (InnerProductSpace 𝕜 (E (f x)))

/-- A pullback fibre is complete when the original fibre is. -/
instance instCompleteSpace [∀ b, NormedAddCommGroup (E b)] [∀ b, CompleteSpace (E b)] (x : B') :
    CompleteSpace ((f *ᵖ E) x) :=
  inferInstanceAs (CompleteSpace (E (f x)))

end Bundle.Pullback

namespace Bundle.Trivialization

variable {𝕜 B B' F : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [TopologicalSpace B'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]
  {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B]

/-- A pulled-back linear chart gives the original fibre equivalence at the image point. -/
@[simp]
theorem linearEquivAt_pullback (e : Trivialization F (π F E)) [e.IsLinear 𝕜]
    (f : K) (b : B') (hb : b ∈ (e.pullback f).baseSet) :
    (e.pullback f).linearEquivAt 𝕜 b hb =
      e.linearEquivAt 𝕜 (f b) (by simpa only [pullback_baseSet, Set.mem_preimage] using hb) := by
  apply LinearEquiv.ext
  intro v
  exact congrArg Prod.snd (e.pullback_apply f ⟨b, v⟩)

/-- The continuous linear transition between two pulled-back trivializations is the original
transition at the image point, and both transitions equal the identity outside the overlap.
On the overlap this bundles the pointwise transition formula from the fiber-bundle pullback
module. -/
@[simp]
theorem coordChangeL_pullback (e e' : Trivialization F (π F E)) [e.IsLinear 𝕜] [e'.IsLinear 𝕜]
    (f : K) (b : B') :
    (e.pullback f).coordChangeL 𝕜 (e'.pullback f) b = e.coordChangeL 𝕜 e' (f b) := by
  have hmem : b ∈ (e.pullback f).baseSet ∩ (e'.pullback f).baseSet ↔
      f b ∈ e.baseSet ∩ e'.baseSet := by
    simp only [pullback_baseSet, Set.mem_inter_iff, Set.mem_preimage]
  by_cases hb : f b ∈ e.baseSet ∩ e'.baseSet
  · apply ContinuousLinearEquiv.toLinearEquiv_injective
    rw [coe_coordChangeL' _ _ (hmem.mpr hb), coe_coordChangeL' _ _ hb]
    rw [linearEquivAt_pullback, linearEquivAt_pullback]
    -- The pullback fibre and its module structure are the ambient ones at `f b`.
    rfl
  · rw [coordChangeL_of_notMem _ _ _ (hb ∘ hmem.mp), coordChangeL_of_notMem _ _ _ hb]

/-- A pulled-back linear chart, extended by zero off the base set, is the original one at the
image point. -/
@[simp]
theorem linearMapAt_pullback (e : Trivialization F (π F E)) [e.IsLinear 𝕜] (f : K) (b : B') :
    (e.pullback f).linearMapAt 𝕜 b = e.linearMapAt 𝕜 (f b) := by
  ext v
  -- `v : (f *ᵖ E) b` is `E (f b)` only after unfolding, so the unfolding of the right side is
  -- applied as a term at type `E (f b)`.
  simp only [linearMapAt_apply, pullback_baseSet, Set.mem_preimage, pullback_apply]
  exact (e.linearMapAt_apply v).symm

/-- A pulled-back chart reads coordinates back into the fibre as the original chart does at the
image point. -/
theorem symm_pullback (e : Trivialization F (π F E)) (f : K) {b : B'}
    (hb : f b ∈ e.baseSet) (y : F) :
    (e.pullback f).symm b y = e.symm (f b) y := by
  simpa only [pullback_apply, Pullback.lift_mk, apply_mk_symm e hb] using
    (e.pullback f).symm_apply_apply_mk hb (e.symm (f b) y)

end Bundle.Trivialization

namespace Bundle.Trivialization

variable {𝕜 B B' F : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [TopologicalSpace B'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module 𝕜 (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B]

/-- A pulled-back continuous linear fibre chart is the original chart at the image point. -/
@[simp]
theorem continuousLinearEquivAt_pullback (e : Trivialization F (π F V)) [e.IsLinear 𝕜]
    (f : K) (x : B') (hx : x ∈ (e.pullback f).baseSet) :
    (e.pullback f).continuousLinearEquivAt 𝕜 x hx =
      e.continuousLinearEquivAt 𝕜 (f x)
        (by simpa only [pullback_baseSet, Set.mem_preimage] using hx) := by
  ext v
  rfl

/-- A pulled-back continuous linear fibre chart, extended by zero off the base set, is the original
one at the image point. -/
@[simp]
theorem continuousLinearMapAt_pullback (e : Trivialization F (π F V)) [e.IsLinear 𝕜]
    (f : K) (x : B') :
    (e.pullback f).continuousLinearMapAt 𝕜 x = e.continuousLinearMapAt 𝕜 (f x) := by
  ext v
  -- Both sides are the chart at `f x` on the base set and zero off it. Here `v : (f *ᵖ V) x`,
  -- which is `V (f x)` only after unfolding, so `rw`/`simp` cannot rewrite the right side; its
  -- `continuousLinearMapAt_apply` unfolding is applied as a term at type `V (f x)` instead.
  simp only [continuousLinearMapAt_apply, linearMapAt_apply, pullback_baseSet, Set.mem_preimage,
    pullback_apply]
  exact ((congrFun (e.continuousLinearMapAt_apply 𝕜 (f x)) v).trans (e.linearMapAt_apply v)).symm

/-- The inverse of a pulled-back continuous linear fibre chart, extended by zero off the base set,
is the inverse of the original one at the image point. -/
@[simp]
theorem pullback_symmL_apply (e : Trivialization F (π F V)) [e.IsLinear 𝕜] (f : K) (x : B')
    (w : F) : (e.pullback f).symmL 𝕜 x w = e.symmL 𝕜 (f x) w := by
  by_cases hx : f x ∈ e.baseSet
  · rw [symmL_apply _ (by rwa [pullback_baseSet]), symmL_apply _ hx]
    exact symm_pullback e f hx w
  · rw [symmL_apply_of_notMem _ (by rwa [pullback_baseSet]), symmL_apply_of_notMem _ hx]
    -- Both sides are zero; the zero of the pullback fibre `(f *ᵖ V) x` is by definition the zero
    -- of `V (f x)`.
    rfl

/-- Near a point over the base set of a linear trivialization `e` of `V`, a section `σ` of the
pullback bundle `f *ᵖ V` expands in the pullbacks of the constant sections `y ↦ e.symm y (b k)`, for
a finite basis `b` of the model fibre. The coefficients are the coordinates in `b` of the reading of
`σ` in `e`. -/
theorem eventually_eq_sum_repr_smul_sectionPullback {ι : Type*} [Fintype ι]
    (e : Trivialization F (π F V)) [e.IsLinear 𝕜] (b : Module.Basis ι 𝕜 F) {f : B' → B}
    (σ : ∀ y, (f *ᵖ V) y) {x : B'} (hf : ContinuousAt f x) (hx : f x ∈ e.baseSet) :
    ∀ᶠ z in 𝓝 x, σ z = ∑ k, b.repr (e ⟨f z, σ z⟩).2 k •
      TauCeti.sectionPullback f (fun y ↦ e.symm y (b k)) z := by
  filter_upwards [hf.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with z hz
  -- The fibre of `f *ᵖ V` over `z` is `V (f z)`, where this is the expansion of `σ z` in the frame.
  have h := e.sum_repr_smul_symmL b hz (σ z)
  have hv : e.continuousLinearMapAt 𝕜 (f z) (σ z) = (e ⟨f z, σ z⟩).2 :=
    e.continuousLinearMapAt_apply_of_mem 𝕜 hz (σ z)
  simp only [e.symmL_apply hz, hv] at h
  simp only [TauCeti.sectionPullback_apply]
  exact h.symm

end Bundle.Trivialization

namespace Bundle.Trivialization

/-- If the source of a chart `c` lies in the base set of a frame `t`, the source of its
restriction `c|_U` lies in the base set of the pullback of `t` along the inclusion `U → M`. -/
theorem subtypeRestr_source_subset_pullback_baseSet {E M F : Type*} [TopologicalSpace E]
    [TopologicalSpace M] [TopologicalSpace F]
    {V : M → Type*} [∀ x, Nonempty (V x)] [TopologicalSpace (TotalSpace F V)]
    (t : Trivialization F (π F V)) {c : OpenPartialHomeomorph M E} {U : TopologicalSpace.Opens M}
    (hU : Nonempty U) (hct : c.source ⊆ t.baseSet) :
    (c.subtypeRestr hU).source ⊆
      (t.pullback (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M))).baseSet := by
  rw [OpenPartialHomeomorph.subtypeRestr_source, pullback_baseSet]
  exact Set.preimage_mono hct

/-- The product of the base sets of trivializations `t` over `B` and `t'` over `B'` is the
intersection of the base sets of their pullbacks along the two projections of `B × B'`. -/
theorem prod_baseSet_eq_inter_pullback {B B' F F' : Type*} [TopologicalSpace B]
    [TopologicalSpace B'] [TopologicalSpace F] [TopologicalSpace F'] {V : B → Type*}
    [∀ x, Nonempty (V x)] [TopologicalSpace (TotalSpace F V)] {W : B' → Type*}
    [∀ y, Nonempty (W y)] [TopologicalSpace (TotalSpace F' W)] (t : Trivialization F (π F V))
    (t' : Trivialization F' (π F' W)) :
    t.baseSet ×ˢ t'.baseSet = (t.pullback (ContinuousMap.fst : C(B × B', B))).baseSet ∩
      (t'.pullback (ContinuousMap.snd : C(B × B', B'))).baseSet := by
  rw [pullback_baseSet, pullback_baseSet, ContinuousMap.fst_apply, ContinuousMap.snd_apply,
    Set.prod_eq]

end Bundle.Trivialization

namespace ContinuousLinearMap

variable {𝕜 B C X F G K L : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace X]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {V : B → Type*} {W : C → Type*}
  [∀ b, AddCommGroup (V b)] [∀ b, Module 𝕜 (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ c, AddCommGroup (W c)] [∀ c, Module 𝕜 (W c)] [∀ c, TopologicalSpace (W c)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  [FunLike K X B] [ContinuousMapClass K X B]
  [FunLike L X C] [ContinuousMapClass L X C]

/-- The hom-bundle coordinates between two pullbacks `f *ᵖ V` and `g *ᵖ W`, at independent source
and target base points, are the original coordinates at the image points. No point needs to lie in
a base set: off the base sets both sides vanish, since the pulled-back trivializations are the
original ones at the image points, extended by zero in the same way. -/
@[simp]
theorem inCoordinates_pullback (f : K) (g : L) (x₀ x y₀ y : X) (A : V (f x) →L[𝕜] W (g y)) :
    inCoordinates F ((f : X → B) *ᵖ V) G ((g : X → C) *ᵖ W) x₀ x y₀ y A =
      inCoordinates F V G W (f x₀) (f x) (g y₀) (g y) A := by
  ext v
  -- The preferred trivialization of a pullback is the pulled-back trivialization at the image
  -- point, whose linear charts are the original ones there.
  simp only [inCoordinates, trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.continuousLinearMapAt_pullback, comp_apply]
  -- The composite on the left is applied at the pullback fibre `(f *ᵖ V) x`, which is `V (f x)`
  -- only after unfolding, so `comp_apply` does not fire there; the inverse charts are compared
  -- as a term instead.
  exact congrArg (fun w ↦ (trivializationAt G W (g y₀)).continuousLinearMapAt 𝕜 (g y) (A w))
    (Trivialization.pullback_symmL_apply _ f x v)

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {𝕜 B X F G K : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [TopologicalSpace X]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {V : B → Type*} {W : B → Type*}
  [∀ b, AddCommGroup (V b)] [∀ b, Module 𝕜 (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, AddCommGroup (W b)] [∀ b, Module 𝕜 (W b)] [∀ b, TopologicalSpace (W b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  [FunLike K X B] [ContinuousMapClass K X B]

/-- The coordinates of a bilinear form on the fibres of two pullbacks along `f` are its
coordinates as a bilinear form on the fibres of the original bundles at the image points, on the
common chart domain. -/
theorem inCoordinates_pullback_of_mem₂ (f : K) (x₀ x : X) (A : V (f x) →L[𝕜] W (f x) →L[𝕜] 𝕜)
    (hV : f x ∈ (trivializationAt F V (f x₀)).baseSet)
    (hW : f x ∈ (trivializationAt G W (f x₀)).baseSet) :
    inCoordinates F ((f : X → B) *ᵖ V) (G →L[𝕜] 𝕜) (fun x ↦ ((f : X → B) *ᵖ W) x →L[𝕜] 𝕜)
        x₀ x x₀ x A =
      inCoordinates F V (G →L[𝕜] 𝕜) (fun b ↦ W b →L[𝕜] 𝕜) (f x₀) (f x) (f x₀) (f x) A := by
  -- The chart of a pullback at `x₀` is the pullback of the chart at `f x₀`, whose base set is the
  -- preimage of the original base set.
  have hV' : x ∈ (trivializationAt F ((f : X → B) *ᵖ V) x₀).baseSet := hV
  have hW' : x ∈ (trivializationAt G ((f : X → B) *ᵖ W) x₀).baseSet := hW
  ext v w
  rw [inCoordinates_apply_eq₂ hV hW (by simp)]
  -- The pullback fibres inherit the original module instances; `erw` resolves these synonyms.
  erw [inCoordinates_apply_eq₂ (E₁ := (f : X → B) *ᵖ V) (E₂ := (f : X → B) *ᵖ W)
    (E₃ := fun _ : X ↦ 𝕜) hV' hW' (by simp)]
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt']
  rw [Trivialization.symm_pullback _ f hV, Trivialization.symm_pullback _ f hW]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  -- Unfolding `trivializationAt` left `FiberBundle.trivializationAt'` on one side only; it is
  -- `trivializationAt` by definition.
  rfl

end ContinuousLinearMap
