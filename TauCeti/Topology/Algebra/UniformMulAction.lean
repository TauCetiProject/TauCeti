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

import TauCeti.Topology.Algebra.GroupAction.InvariantBasis

/-!
# Scalar actions on completions

Let `R` be a topological ring and `M` a topological `R`-module whose uniformity is that of its
additive group, with each `m ↦ a • m` uniformly continuous. Mathlib extends the action to the
separated completion `M̂` (`UniformSpace.Completion.instModule`), with each `x ↦ a • x` uniformly
continuous. This file shows that the action `R × M̂ → M̂` is jointly continuous, so that `M̂` is
again a topological `R`-module. The completed tensor product of topological modules uses it to make
its completion a topological module, the target of the maps induced on completions.

The proof checks the three neighbourhood conditions of `ContinuousSMul.of_nhds_zero`. Closures of
neighbourhoods of `0` in `M` are neighbourhoods of `0` in `M̂`, and `a • ·` carries such a closure
into the closure of the image, which gives continuity at `(0, 0)`. Continuity of `a ↦ a • x` at
`0` for a fixed `x ∈ M̂` follows by approximating `x` by an element of `M`.

Joint continuity of an action of a monoid `G` with a topology on `M` passes to `M̂` when zero
has a basis of `G`-stable neighbourhoods in `M`. Their closures are `G`-stable neighbourhoods of
zero in `M̂`, which makes the maps `x ↦ c • x` equicontinuous, and the orbit map of a point of `M̂`
is then a uniform limit of orbit maps of points of `M`. This is how a profinite group acting on a
union of finite Galois extensions with a nondiscrete topology acts continuously on its completion.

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

* `UniformSpace.Completion.continuousSMul`: the completion of a topological module is a
  topological module.
* `UniformSpace.Completion.continuousSMul_of_hasBasis`: an action jointly continuous on `M`, with a
  basis of stable neighbourhoods of zero, extends to a jointly continuous action on `M̂`;
  `UniformSpace.Completion.continuous_orbitMap_of_hasBasis` is its statement for orbit maps.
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

namespace UniformSpace.Completion

variable {R M : Type*} [Ring R] [TopologicalSpace R] [AddCommGroup M]
  [Module R M] [UniformSpace M] [IsUniformAddGroup M] [ContinuousSMul R M]
  [UniformContinuousConstSMul R M]

/-- The action of `R` on `M̂` is continuous at `(0, 0)`. -/
private theorem tendsto_smul_zero :
    Tendsto (fun p : R × Completion M ↦ p.1 • p.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
  intro U hU
  obtain ⟨C, ⟨hC, hCc⟩, hCU⟩ := (closed_nhds_basis (0 : Completion M)).mem_iff.mp hU
  have hC' : ((↑) : M → Completion M) ⁻¹' C ∈ 𝓝 (0 : M) :=
    (continuous_coe M).continuousAt (by simpa using hC)
  -- the action of `R` on `M` is continuous at `(0, 0)`
  have hsmul : Tendsto (fun p : R × M ↦ p.1 • p.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
    simpa [← nhds_prod_eq] using (continuous_smul (M := R) (X := M)).tendsto ((0 : R), (0 : M))
  obtain ⟨N, hN, V, hV, hNV⟩ := mem_prod_iff.mp (hsmul hC')
  have hV' : closure (((↑) : M → Completion M) '' V) ∈ 𝓝 (0 : Completion M) := by
    simpa using (isDenseInducing_coe (X := M)).closure_image_mem_nhds hV
  refine mem_map.mpr (mem_of_superset (prod_mem_prod hN hV') ?_)
  rintro ⟨a, x⟩ ⟨ha, hx⟩
  -- `{x | a • x ∈ C}` is closed and contains the image of `V`, hence its closure
  have hsub : closure (((↑) : M → Completion M) '' V) ⊆ (fun x ↦ a • x) ⁻¹' C := by
    refine closure_minimal ?_ (hCc.preimage (continuous_const_smul a))
    rintro _ ⟨v, hv, rfl⟩
    simpa [← coe_smul] using hNV (Set.mk_mem_prod ha hv)
  exact hCU (hsub hx)

/-- **The completion of a topological module is a topological module**: the action of `R` on the
separated completion `M̂` is jointly continuous. -/
instance continuousSMul [IsTopologicalRing R] : ContinuousSMul R (Completion M) := by
  refine .of_nhds_zero tendsto_smul_zero (fun x ↦ ?_) fun a ↦ ?_
  · intro U hU
    obtain ⟨U', hU', hU'U⟩ := exists_nhds_zero_half hU
    obtain ⟨N, hN, O, hO, hNO⟩ := mem_prod_iff.mp (tendsto_smul_zero (R := R) (M := M) hU')
    -- approximate `x` by some `m ∈ M` with `x - m ∈ O`
    have hx : (fun y ↦ x - y) ⁻¹' O ∈ 𝓝 x :=
      (continuous_const.sub continuous_id : Continuous fun y : Completion M ↦ x - y).continuousAt
        (by simpa using hO)
    obtain ⟨m, hm⟩ := (denseRange_coe (X := M)).mem_nhds hx
    have hm' : Tendsto (fun a : R ↦ ((a • m : M) : Completion M)) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def] using
        ((continuous_coe M).comp (continuous_id.smul (continuous_const (y := m)))).tendsto (0 : R)
    refine mem_map.mpr ?_
    filter_upwards [hN, hm'.eventually_mem hU'] with a haN ham
    have h : a • x = ((a • m : M) : Completion M) + a • (x - m) := by
      rw [coe_smul, ← smul_add, add_sub_cancel]
    rw [Set.mem_preimage, h]
    have hmem := hNO (Set.mk_mem_prod haN hm)
    exact hU'U _ ham _ hmem
  · simpa using (continuous_const_smul a).tendsto (0 : Completion M)

section InvariantBasis

variable {G M : Type*} [Monoid G] [TopologicalSpace G] [AddGroup M] [UniformSpace M]
  [IsUniformAddGroup M] [DistribMulAction G M] [UniformContinuousConstSMul G M]
  {ι : Type*} {p : ι → Prop} {s : ι → Set M}

omit [TopologicalSpace G] in
/-- If zero has a basis of `G`-stable neighbourhoods in `M`, the closures of their images are a
basis of `G`-stable neighbourhoods of zero in `M̂`. -/
private theorem hasBasis_closure_image (hs : (𝓝 (0 : M)).HasBasis p s)
    (hinv : ∀ i, p i → ∀ (g : G), ∀ x ∈ s i, g • x ∈ s i) :
    (𝓝 (0 : Completion M)).HasBasis p (fun i ↦ closure (((↑) : M → Completion M) '' s i)) ∧
      ∀ i, p i → ∀ (g : G), ∀ x ∈ closure (((↑) : M → Completion M) '' s i),
        g • x ∈ closure (((↑) : M → Completion M) '' s i) := by
  refine ⟨by simpa using hs.hasBasis_of_isDenseInducing isDenseInducing_coe,
    fun i hi g ↦ Set.MapsTo.closure ?_ (continuous_const_smul g)⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨g • y, hinv i hi g y hy, coe_smul g y⟩

/-- **Orbit maps on the completion.** If the action of `G` on `M` is jointly continuous and zero has
a basis of `G`-stable neighbourhoods, the orbit maps `g ↦ g • x` of `M̂` are continuous. -/
theorem continuous_orbitMap_of_hasBasis [ContinuousSMul G M]
    (hs : (𝓝 (0 : M)).HasBasis p s) (hinv : ∀ i, p i → ∀ (g : G), ∀ x ∈ s i, g • x ∈ s i)
    (x : Completion M) : Continuous fun g : G ↦ g • x := by
  obtain ⟨hs', hinv'⟩ := hasBasis_closure_image hs hinv
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
  refine tendsto_sub_nhds_zero_iff.mp ?_
  refine (nhds_basis_opens (0 : Completion M)).tendsto_right_iff.mpr fun V ⟨hV0, hV⟩ ↦ ?_
  -- split `V` into three small pieces, and approximate `x` by some `m ∈ M`
  obtain ⟨V₁, hV₁, hV₁V⟩ := exists_nhds_zero_half (hV.mem_nhds hV0)
  obtain ⟨V₂, hV₂, hV₂V₁⟩ := exists_nhds_zero_half hV₁
  obtain ⟨i, hi, hiV⟩ := hs'.mem_iff.mp (Filter.inter_mem hV₁ hV₂)
  have hW := hs'.mem_of_mem hi
  have hx : {y | x - y ∈ closure (((↑) : M → Completion M) '' s i) ∧
      y - x ∈ closure (((↑) : M → Completion M) '' s i)} ∈ 𝓝 x :=
    Filter.inter_mem (Filter.mem_map.mp ((continuous_sub_left x).tendsto' x 0 (sub_self x) hW))
      (Filter.mem_map.mp ((continuous_sub_right x).tendsto' x 0 (sub_self x) hW))
  obtain ⟨m, hmx, hxm⟩ := (denseRange_coe (X := M)).mem_nhds hx
  have hm : Tendsto (fun g : G ↦ ((g • m : M) : Completion M) - ((g₀ • m : M) : Completion M))
      (𝓝 g₀) (𝓝 0) := by
    rw [← sub_self ((g₀ • m : M) : Completion M)]
    exact (((continuous_coe M).comp (continuous_id.smul continuous_const)).tendsto g₀).sub_const _
  filter_upwards [hm hV₂] with g hg
  -- `g • x - g₀ • x = g • (x - m) + (g • m - g₀ • m) + g₀ • (m - x)`
  have hsplit : g • x - g₀ • x = (g • (x - (m : Completion M)) +
      (((g • m : M) : Completion M) - ((g₀ • m : M) : Completion M))) +
      g₀ • ((m : Completion M) - x) := by
    simp only [smul_sub, coe_smul, sub_add_sub_cancel]
  rw [hsplit]
  exact hV₁V _ (hV₂V₁ _ (hiV (hinv' i hi g _ hmx)).2 _ hg) _ (hiV (hinv' i hi g₀ _ hxm)).1

/-- **Joint continuity of an action passes to the completion** when zero has a basis of
`G`-stable neighbourhoods: the extended action `G × M̂ → M̂` is then jointly continuous. -/
theorem continuousSMul_of_hasBasis [ContinuousSMul G M] (hs : (𝓝 (0 : M)).HasBasis p s)
    (hinv : ∀ i, p i → ∀ (g : G), ∀ x ∈ s i, g • x ∈ s i) : ContinuousSMul G (Completion M) :=
  have ⟨hs', hinv'⟩ := hasBasis_closure_image hs hinv
  TauCeti.continuousSMul_of_continuous_orbitMap_of_hasBasis
    (continuous_orbitMap_of_hasBasis hs hinv) hs' hinv'

end InvariantBasis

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
