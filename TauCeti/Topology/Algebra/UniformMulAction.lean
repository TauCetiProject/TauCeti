/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Topology.Algebra.GroupCompletion
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.UniformRing

import TauCeti.Topology.UniformSpace.Equicontinuity

/-!
# Scalar actions on completions

Let a monoid `G` with a topology act on an additive group `M` whose uniformity is that of the
group, with each `m ↦ g • m` uniformly continuous. Mathlib extends the action to the separated
completion `M̂`, with each `x ↦ g • x` uniformly continuous; for a module this is
`UniformSpace.Completion.instModule`. This file shows that if the action `G × M → M` is jointly
continuous, so is the action `G × M̂ → M̂`. In particular the completion of a topological module is
a topological module; the completed tensor product of topological modules uses this to make its
completion a topological module, the target of the maps induced on completions. Another instance
is a profinite group acting on a union of finite Galois extensions with a nondiscrete topology,
which then acts continuously on its completion.

Closures of neighbourhoods of `0` in `M` are neighbourhoods of `0` in `M̂`, and `g • ·` carries such
a closure into the closure of the image. Joint continuity at `(g₀, 0)` in `M` therefore makes the
maps `x ↦ g • x` of `M̂` equicontinuous at `0` for `g` near `g₀`. The orbit map `g ↦ g • x` of a
point `x ∈ M̂` is continuous by approximating `x` by an element of `M`, and equicontinuity
together with continuity of the orbit maps gives joint continuity.

The file also records two algebraic properties that a uniformly continuous action keeps on the
completion. An action by ring automorphisms of a topological ring extends to an action by ring
automorphisms of its completion, since both sides of `c • (x * y) = (c • x) * (c • y)` are
continuous and agree on the dense image of the ring. A faithful action on a separated space stays
faithful on its completion, which contains the space. For instance a Galois group acting
isometrically on a valued field acts faithfully by ring automorphisms on its completion.

The action of `c` on the completion is the unique continuous extension of `c • ·`. For an
algebra automorphism `σ` acting through `AlgEquiv.applyMulSemiringAction`, this extension is
`UniformSpace.Completion.map σ`.

## Main results

* `UniformSpace.Completion.uniformEquicontinuous_smul`: a uniformly equicontinuous action extends
  to a uniformly equicontinuous action on the completion.
* `UniformSpace.Completion.continuousSMul_of_uniformEquicontinuous`: a uniformly equicontinuous
  action with continuous orbit maps extends to a jointly continuous action on the completion. For
  instance this applies to a profinite group that keeps a basis of neighbourhoods of zero stable.
* `UniformSpace.Completion.continuousSMul`: a jointly continuous action on `M` extends to a jointly
  continuous action on `M̂`; in particular the completion of a topological module is a topological
  module.
* `UniformSpace.Completion.mapsTo_smul_closure_image`: if `g` preserves a set `s ⊆ M`, it preserves
  the closure of its image in `M̂`.
* `UniformSpace.Completion.instMulSemiringAction`: the completion of a topological ring with a
  uniformly continuous action by ring automorphisms carries the extended action by ring
  automorphisms.
* `UniformSpace.Completion.instFaithfulSMul`: the extension of a faithful action on a separated
  space to its completion is faithful.
* `UniformSpace.Completion.eq_smul_of_continuous`: the action of `c` on the completion is the
  unique continuous extension of `c • ·`.
* `UniformSpace.Completion.algEquiv_smul_def`, `UniformSpace.Completion.algEquiv_smul_coe`: an
  algebra automorphism `σ` acts on the completion by its extension `UniformSpace.Completion.map σ`,
  which is `σ` on the image of the algebra. For instance this is the Galois action on `ℂ_p`.
* `UniformSpace.Completion.algEquiv_restrictScalars_smul`: restricting the scalars of an algebra
  automorphism does not change its action on the completion.
-/

public section

open Filter Topology
open scoped SetRel Uniformity

namespace UniformSpace.Completion

/-- If `g` maps a set `s` of `M` into itself, it maps the closure of the image of `s` in `M̂` into
itself. -/
theorem mapsTo_smul_closure_image {G M : Type*} [UniformSpace M] [SMul G M]
    [UniformContinuousConstSMul G M] {g : G} {s : Set M} (h : Set.MapsTo (g • ·) s s) :
    Set.MapsTo (g • ·) (closure (((↑) : M → Completion M) '' s))
      (closure (((↑) : M → Completion M) '' s)) := by
  refine Set.MapsTo.closure ?_ (continuous_const_smul g)
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨g • y, h hy, coe_smul g y⟩

section Action

variable {G M : Type*} [Monoid G] [TopologicalSpace G] [AddGroup M] [UniformSpace M]
  [IsUniformAddGroup M] [DistribMulAction G M] [UniformContinuousConstSMul G M]
  [ContinuousSMul G M]

/-- The maps `x ↦ g • x` of `M̂` are equicontinuous at zero for `g` near any `g₀`. -/
private theorem exists_smul_mem_of_mem_nhds_zero (g₀ : G) {W : Set (Completion M)}
    (hW : W ∈ 𝓝 (0 : Completion M)) :
    ∃ U ∈ 𝓝 g₀, ∃ V ∈ 𝓝 (0 : Completion M), ∀ g ∈ U, ∀ x ∈ V, g • x ∈ W := by
  obtain ⟨C, ⟨hC, hCc⟩, hCW⟩ := (closed_nhds_basis (0 : Completion M)).mem_iff.mp hW
  have hC' : ((↑) : M → Completion M) ⁻¹' C ∈ 𝓝 (0 : M) :=
    (continuous_coe M).continuousAt (by simpa using hC)
  -- the action of `G` on `M` is continuous at `(g₀, 0)`
  have hsmul : Tendsto (fun p : G × M ↦ p.1 • p.2) (𝓝 g₀ ×ˢ 𝓝 0) (𝓝 0) := by
    simpa [← nhds_prod_eq] using (continuous_smul (M := G) (X := M)).tendsto (g₀, (0 : M))
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp (hsmul hC')
  refine ⟨U, hU, _, by simpa using (isDenseInducing_coe (X := M)).closure_image_mem_nhds hV,
    fun g hg x hx ↦ hCW ?_⟩
  -- `{x | g • x ∈ C}` is closed and contains the image of `V`, hence its closure
  refine closure_minimal ?_ (hCc.preimage (continuous_const_smul g)) hx
  rintro _ ⟨v, hv, rfl⟩
  simpa [← coe_smul] using hUV (Set.mk_mem_prod hg hv)

/-- The orbit maps `g ↦ g • x` of `M̂` are continuous. -/
private theorem tendsto_smul_sub_smul (x : Completion M) (g₀ : G) :
    Tendsto (fun g : G ↦ g • x - g₀ • x) (𝓝 g₀) (𝓝 0) := by
  intro W hW
  -- split `W` into three small pieces, and approximate `x` by some `m ∈ M`
  obtain ⟨W₁, hW₁, hW₁W⟩ := exists_nhds_zero_half hW
  obtain ⟨W₂, hW₂, hW₂W₁⟩ := exists_nhds_zero_half hW₁
  obtain ⟨U, hU, V, hV, hUV⟩ := exists_smul_mem_of_mem_nhds_zero g₀ (inter_mem hW₁ hW₂)
  have hx : {y | x - y ∈ V ∧ y - x ∈ V} ∈ 𝓝 x :=
    inter_mem (mem_map.mp ((continuous_sub_left x).tendsto' x 0 (sub_self x) hV))
      (mem_map.mp ((continuous_sub_right x).tendsto' x 0 (sub_self x) hV))
  obtain ⟨m, hxm, hmx⟩ := (denseRange_coe (X := M)).mem_nhds hx
  have hm : Tendsto (fun g : G ↦ ((g • m : M) : Completion M) - ((g₀ • m : M) : Completion M))
      (𝓝 g₀) (𝓝 0) := by
    rw [← sub_self ((g₀ • m : M) : Completion M)]
    exact (((continuous_coe M).comp (continuous_id.smul continuous_const)).tendsto g₀).sub_const _
  refine mem_map.mpr ?_
  filter_upwards [hU, hm.eventually_mem hW₂] with g hg hgm
  -- `g • x - g₀ • x = g • (x - m) + (g • m - g₀ • m) + g₀ • (m - x)`
  have hsplit : g • x - g₀ • x = (g • (x - (m : Completion M)) +
      (((g • m : M) : Completion M) - ((g₀ • m : M) : Completion M))) +
      g₀ • ((m : Completion M) - x) := by
    simp only [smul_sub, coe_smul, sub_add_sub_cancel]
  rw [Set.mem_preimage, hsplit]
  exact hW₁W _ (hW₂W₁ _ (hUV g hg _ hxm).2 _ hgm) _ (hUV g₀ (mem_of_mem_nhds hU) _ hmx).1

/-- **Joint continuity of an action passes to the completion**: if a monoid `G` acts jointly
continuously on `M` by uniformly continuous additive maps, the extended action `G × M̂ → M̂` is
jointly continuous. In particular the completion of a topological module is a topological
module. -/
instance continuousSMul : ContinuousSMul G (Completion M) := by
  refine ⟨continuous_iff_continuousAt.mpr fun ⟨g₀, x₀⟩ ↦ ?_⟩
  -- near `(g₀, x₀)`, `g • x = g • (x - x₀) + g • x₀`, and the first summand is small
  have hzero : Tendsto (fun q : G × Completion M ↦ q.1 • (q.2 - x₀)) (𝓝 (g₀, x₀)) (𝓝 0) := by
    intro W hW
    obtain ⟨U, hU, V, hV, hUV⟩ := exists_smul_mem_of_mem_nhds_zero g₀ hW
    have hsub : Tendsto (fun q : G × Completion M ↦ q.2 - x₀) (𝓝 (g₀, x₀)) (𝓝 0) :=
      (continuous_snd.sub continuous_const).tendsto' _ _ (sub_self x₀)
    refine mem_map.mpr ?_
    filter_upwards [(continuous_fst.tendsto (g₀, x₀)).eventually hU, hsub.eventually_mem hV]
      with q hq hq' using hUV _ hq _ hq'
  have horbit : Tendsto (fun q : G × Completion M ↦ q.1 • x₀) (𝓝 (g₀, x₀)) (𝓝 (g₀ • x₀)) :=
    (tendsto_sub_nhds_zero_iff.mp (tendsto_smul_sub_smul x₀ g₀)).comp
      (continuous_fst.tendsto (g₀, x₀))
  simpa [ContinuousAt, ← smul_add] using hzero.add horbit

end Action

/-- If the maps `x ↦ c • x` of `X`, for `c : M`, are uniformly equicontinuous, so are their
extensions to the completion of `X`. -/
theorem uniformEquicontinuous_smul {M X : Type*} [UniformSpace X] [SMul M X]
    (h : UniformEquicontinuous fun c : M ↦ (c • · : X → X)) :
    UniformEquicontinuous fun c : M ↦ (c • · : Completion X → Completion X) := by
  have : UniformContinuousConstSMul M X := ⟨h.uniformContinuous⟩
  refine uniformity_hasBasis_closed.uniformEquicontinuous_iff_right.2 fun W ⟨hW, hWc⟩ ↦ ?_
  have hW' := h _ (uniformContinuous_coe X hW)
  rw [← comap_coe_eq_uniformity X] at hW'
  obtain ⟨U₀, hU₀, hU₀W⟩ := Filter.mem_comap.mp hW'
  obtain ⟨U, ⟨hU, hUo⟩, hUU₀⟩ := uniformity_hasBasis_open.mem_iff.mp hU₀
  -- the open entourage `U` is in the closure of its pairs from `X`, which `c` sends into `W`
  filter_upwards [hU] with p hp c
  have hd := (denseRange_coe (X := X)).prodMap (denseRange_coe (X := X))
  refine closure_minimal
    (s := U ∩ Set.range (Prod.map ((↑) : X → Completion X) ((↑) : X → Completion X)))
    (t := Prod.map (c • ·) (c • ·) ⁻¹' W) ?_
    (hWc.preimage ((continuous_const_smul c).prodMap (continuous_const_smul c)))
    (hd.open_subset_closure_inter hUo hp)
  rintro _ ⟨hq, ⟨q₁, q₂⟩, rfl⟩
  have hq' : (q₁, q₂) ∈ Prod.map ((↑) : X → Completion X) ((↑) : X → Completion X) ⁻¹' U₀ :=
    hUU₀ hq
  simpa [← coe_smul] using hU₀W hq' c

/-- **A uniformly equicontinuous continuous action stays continuous on the completion.** If
`c ↦ c • x` is continuous for every `x : X` and the maps `x ↦ c • x`, for `c : M`, are uniformly
equicontinuous, then `M × X̂ → X̂` is continuous. -/
theorem continuousSMul_of_uniformEquicontinuous {M X : Type*} [TopologicalSpace M] [UniformSpace X]
    [SMul M X] (hc : ∀ x : X, Continuous fun c : M ↦ c • x)
    (h : UniformEquicontinuous fun c : M ↦ (c • · : X → X)) : ContinuousSMul M (Completion X) := by
  have : UniformContinuousConstSMul M X := ⟨h.uniformContinuous⟩
  have hF := (uniformEquicontinuous_smul h).equicontinuous
  -- the orbit maps are continuous on the dense image of `X`, hence everywhere
  have horb (x : Completion X) : Continuous fun c : M ↦ c • x := by
    refine continuous_iff_continuousAt.2 fun c₀ ↦ ?_
    refine isClosed_property (denseRange_coe (X := X))
      (hF.isClosed_setOfPred_tendsto (l := 𝓝 c₀) (continuous_const_smul c₀)) (fun a ↦ ?_) x
    simpa only [Function.comp_def, coe_smul] using
      ((continuous_coe X).comp (hc a)).tendsto c₀
  refine ⟨continuousOn_univ.1 ?_⟩
  rw [← Set.univ_prod_univ]
  exact Equicontinuous.continuousOn_uncurry (hF.comp _) fun x ↦ (horb x).continuousOn

section Ring

variable {G α : Type*} [Monoid G] [Ring α] [UniformSpace α] [IsUniformAddGroup α]
  [IsTopologicalRing α] [MulSemiringAction G α] [UniformContinuousConstSMul G α]

/-- A uniformly continuous action by ring automorphisms extends to an action by ring
automorphisms of the completion. -/
noncomputable instance instMulSemiringAction : MulSemiringAction G (Completion α) where
  __ := (inferInstance : DistribMulAction G (Completion α))
  smul_one c := by rw [← coe_one, ← coe_smul, smul_one]
  smul_mul c x y := induction_on₂ x y
    (isClosed_eq ((continuous_const_smul c).comp continuous_mul)
      (((continuous_const_smul c).comp continuous_fst).mul
        ((continuous_const_smul c).comp continuous_snd)))
    fun a b ↦ by simp only [← coe_mul, ← coe_smul, smul_mul']

end Ring

/-- The extension of a faithful action on a separated uniform space to its completion is
faithful. -/
@[to_additive /-- The extension of a faithful additive action on a separated uniform space to its
completion is faithful. -/]
instance instFaithfulSMul {G X : Type*} [UniformSpace X] [T0Space X] [SMul G X]
    [UniformContinuousConstSMul G X] [FaithfulSMul G X] : FaithfulSMul G (Completion X) :=
  ⟨fun h ↦ eq_of_smul_eq_smul fun x ↦ coe_injective X <| by rw [coe_smul, coe_smul, h]⟩

/-- **Uniqueness of the extended action.** A continuous map on the completion that agrees with
`c • ·` on the image of `X` is the action of `c`. -/
@[to_additive /-- **Uniqueness of the extended additive action.** A continuous map on the
completion that agrees with `c +ᵥ ·` on the image of `X` is the action of `c`. -/]
theorem eq_smul_of_continuous {M X : Type*} [UniformSpace X] [SMul M X]
    [UniformContinuousConstSMul M X] (c : M) {f : Completion X → Completion X}
    (hf : Continuous f) (h : ∀ x : X, f x = ((c • x : X) : Completion X)) : f = (c • ·) :=
  ext hf (continuous_const_smul c) fun x ↦ by rw [h, coe_smul]

section AlgEquiv

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [UniformSpace A]

/-- An algebra automorphism `σ` acts on the completion by its extension
`UniformSpace.Completion.map σ`. -/
theorem algEquiv_smul_def (σ : A ≃ₐ[R] A) (x : Completion A) : σ • x = Completion.map σ x := by
  simp only [smul_def, AlgEquiv.smul_def]

/-- On the image of `A`, the action of an algebra automorphism `σ` on the completion is `σ`. -/
@[simp]
theorem algEquiv_smul_coe [UniformContinuousConstSMul (A ≃ₐ[R] A) A] (σ : A ≃ₐ[R] A) (x : A) :
    σ • (x : Completion A) = ((σ x : A) : Completion A) := by
  rw [← coe_smul, AlgEquiv.smul_def]

/-- Restricting the scalars of an algebra automorphism `σ` does not change its action on the
completion. -/
@[simp]
theorem algEquiv_restrictScalars_smul {S : Type*} [CommSemiring S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] (σ : A ≃ₐ[S] A) (x : Completion A) :
    σ.restrictScalars R • x = σ • x := by
  rw [algEquiv_smul_def, algEquiv_smul_def, AlgEquiv.coe_restrictScalars]

end AlgEquiv

end UniformSpace.Completion
