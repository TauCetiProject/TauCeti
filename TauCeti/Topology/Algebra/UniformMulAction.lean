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
* `UniformSpace.Completion.continuousSMul_of_uniformEquicontinuous`: a jointly continuous,
  uniformly equicontinuous action extends to a jointly continuous action on the completion. For
  instance this applies to a profinite group that keeps a basis of neighbourhoods of zero stable.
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

/-- **A uniformly equicontinuous continuous action stays continuous on the completion.** If
`M × X → X` is continuous and the maps `x ↦ c • x`, for `c : M`, are uniformly equicontinuous, then
`M × X̂ → X̂` is continuous. -/
theorem continuousSMul_of_uniformEquicontinuous {M X : Type*} [TopologicalSpace M] [UniformSpace X]
    [SMul M X] [ContinuousSMul M X]
    (h : UniformEquicontinuous fun c : M ↦ (c • · : X → X)) : ContinuousSMul M (Completion X) := by
  have : UniformContinuousConstSMul M X := ⟨h.uniformContinuous⟩
  refine ⟨continuous_iff_continuousAt.mpr fun ⟨c₀, x₀⟩ ↦ Uniform.tendsto_nhds_right.mpr ?_⟩
  intro V hV
  obtain ⟨W, ⟨hW, hWc⟩, hWV⟩ : ∃ W : SetRel (Completion X) (Completion X),
      (W ∈ 𝓤 (Completion X) ∧ IsClosed W) ∧ W ○ W ○ W ⊆ V := by
    obtain ⟨W₁, hW₁, -, hW₁V⟩ := comp_comp_symm_mem_uniformity_sets hV
    obtain ⟨W, hW, hWW₁⟩ := uniformity_hasBasis_closed.mem_iff.mp hW₁
    exact ⟨W, hW,
      (SetRel.comp_subset_comp (SetRel.comp_subset_comp hWW₁ hWW₁) hWW₁).trans hW₁V⟩
  -- an open entourage of `X̂` that every extended map sends into `W`
  obtain ⟨U, hU, hUo, hUW⟩ : ∃ U ∈ 𝓤 (Completion X), IsOpen U ∧
      ∀ p ∈ U, ∀ c : M, (c • p.1, c • p.2) ∈ W := by
    have hW' := h _ (uniformContinuous_coe X hW)
    rw [← comap_coe_eq_uniformity X] at hW'
    obtain ⟨U₀, hU₀, hU₀W⟩ := Filter.mem_comap.mp hW'
    obtain ⟨U, ⟨hU, hUo⟩, hUU₀⟩ := uniformity_hasBasis_open.mem_iff.mp hU₀
    refine ⟨U, hU, hUo, fun p hp c ↦ ?_⟩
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
  -- approximate `x₀` by an element of `X`
  have h₁ : ∀ᶠ y in 𝓝 x₀, (x₀, y) ∈ U :=
    (hUo.preimage (Continuous.prodMk_right x₀)).mem_nhds (refl_mem_uniformity hU)
  have h₂ : ∀ᶠ y in 𝓝 x₀, (y, x₀) ∈ U :=
    (hUo.preimage (Continuous.prodMk_left x₀)).mem_nhds (refl_mem_uniformity hU)
  obtain ⟨a, ha, ha'⟩ := (denseRange_coe (X := X)).mem_nhds (h₁.and h₂)
  have horb : Tendsto (fun c : M ↦ c • (a : Completion X)) (𝓝 c₀)
      (𝓝 (c₀ • (a : Completion X))) := by
    simp only [← coe_smul]
    exact ((continuous_coe X).comp (continuous_id.smul continuous_const)).tendsto c₀
  have hx : ∀ᶠ x in 𝓝 x₀, ((a : Completion X), x) ∈ U :=
    (hUo.preimage (Continuous.prodMk_right (a : Completion X))).mem_nhds ha'
  rw [nhds_prod_eq]
  have horb' : ∀ᶠ c : M in 𝓝 c₀, (c₀ • (a : Completion X), c • (a : Completion X)) ∈ W :=
    Uniform.tendsto_nhds_right.mp horb hW
  refine mem_map.mpr ?_
  filter_upwards [horb'.prod_mk hx] with p hp
  exact hWV ⟨_, ⟨_, hUW _ ha c₀, hp.1⟩, hUW _ hp.2 p.1⟩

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
