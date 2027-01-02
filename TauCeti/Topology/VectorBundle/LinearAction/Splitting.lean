/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.LinearAction.HomAverage
public import TauCeti.Topology.VectorBundle.Splitting

import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.Topology.VectorBundle.Hom

/-!
# Equivariant splitting of exact sequences of `G`-vector bundles

Let a compact topological group `G` act on vector bundles of finite rank over a normal paracompact
space `M`, by linear isomorphisms of the fibres covering one action on `M`
(`TauCeti.LinearBundleAction`). A bundle map `p : E₂ → E₃` is *equivariant* when
`p y (Φ₂ g y u) = Φ₃ g y (p (g⁻¹ • y) u)` for all `g`. This file shows that one-sided inverses of
continuous equivariant bundle maps can be chosen continuous and equivariant:

* a fibrewise surjective `p : E₂ → E₃` has a continuous equivariant right inverse
  (`TauCeti.LinearBundleAction.exists_equivariant_continuous_clm_bundle_rightInverse`);
* a fibrewise injective `i : E₁ → E₂` has a continuous equivariant left inverse
  (`TauCeti.LinearBundleAction.exists_equivariant_continuous_clm_bundle_leftInverse`).

Consequently a short exact sequence `0 → E₁ → E₂ → E₃ → 0` of continuous bundle maps, with `p`
equivariant, splits equivariantly: `p` has a continuous equivariant right inverse `s`, and
`(v, w) ↦ i v + s w` is a homeomorphism from the Whitney sum `E₁ ×ᵇ E₃` onto `E₂`, linear on
fibres (`TauCeti.LinearBundleAction.exists_bundleHomeomorph_prod_of_exact_of_equivariant`).
When `i` is equivariant as well, this homeomorphism carries the actions on the two summands to the
action on `E₂`, because `i` and `s` both commute with the actions.

The proof averages a continuous one-sided inverse, which exists over a normal paracompact base
(`Continuous.exists_continuous_clm_bundle_rightInverse`), over the normalized Haar measure of `G`
(`TauCeti.LinearBundleAction.averageHom`). The average is continuous and equivariant, and since
averaging respects composition with the equivariant map `p` and fixes the identity, it is still a
right inverse of `p`. The scalars are `ℝ` or `ℂ`, or any `RCLike` field acting on fibres which are
also real normed spaces.

## Main results

* `TauCeti.LinearBundleAction.exists_equivariant_continuous_clm_bundle_rightInverse`: continuous
  equivariant right inverses of fibrewise surjective equivariant bundle maps.
* `TauCeti.LinearBundleAction.exists_equivariant_continuous_clm_bundle_leftInverse`: continuous
  equivariant left inverses of fibrewise injective equivariant bundle maps.
* `TauCeti.LinearBundleAction.exists_bundleHomeomorph_prod_of_exact_of_equivariant`: every short
  exact sequence of `G`-vector bundles of finite rank over a normal paracompact base splits
  equivariantly.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 (`G`-vector bundles over a
  compact group and averaging over it).
* M. F. Atiyah, *K-theory*, Benjamin, 1967, §1.6.
-/

public section

noncomputable section

open Bundle Function MeasureTheory

namespace TauCeti

namespace LinearBundleAction

variable {𝕜 M F₁ F₂ F₃ : Type*} [RCLike 𝕜] [TopologicalSpace M] [NormalSpace M]
  [ParacompactSpace M]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] [FiniteDimensional 𝕜 F₃]
  {E₁ E₂ E₃ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, NormedSpace 𝕜 (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, NormedSpace 𝕜 (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [TopologicalSpace (TotalSpace F₃ E₃)] [∀ x, NormedAddCommGroup (E₃ x)]
  [∀ x, NormedSpace 𝕜 (E₃ x)] [FiberBundle F₃ E₃] [VectorBundle 𝕜 F₃ E₃]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MulAction G M]

/-- **Equivariant right inverses.** Let a compact group `G` act on vector bundles `E₂` and `E₃` of
finite rank over a normal paracompact space. A continuous equivariant bundle map `p : E₂ → E₃`
which is surjective on every fibre has a right inverse `s : E₃ → E₂` which is again continuous and
equivariant. -/
theorem exists_equivariant_continuous_clm_bundle_rightInverse [NormedSpace ℝ F₂]
    [∀ x, NormedSpace ℝ (E₂ x)] [∀ x, NormedSpace ℝ (E₃ x)]
    (Φ₂ : LinearBundleAction 𝕜 F₂ E₂ G) (Φ₃ : LinearBundleAction 𝕜 F₃ E₃ G)
    {p : ∀ x, E₂ x →L[𝕜] E₃ x}
    (hp : Continuous fun x ↦ TotalSpace.mk' (F₂ →L[𝕜] F₃)
      (E := fun x ↦ E₂ x →L[𝕜] E₃ x) x (p x))
    (hsurj : ∀ x, Surjective (p x))
    (hpΦ : ∀ (g : G) (y : M) (u : E₂ (g⁻¹ • y)), p y (Φ₂ g y u) = Φ₃ g y (p (g⁻¹ • y) u)) :
    ∃ s : ∀ x, E₃ x →L[𝕜] E₂ x,
      Continuous (fun x ↦ TotalSpace.mk' (F₃ →L[𝕜] F₂) (E := fun x ↦ E₃ x →L[𝕜] E₂ x) x (s x)) ∧
      (∀ x, (p x).comp (s x) = ContinuousLinearMap.id 𝕜 (E₃ x)) ∧
      ∀ (g : G) (y : M) (w : E₃ (g⁻¹ • y)), s y (Φ₃ g y w) = Φ₂ g y (s (g⁻¹ • y) w) := by
  have := FiniteDimensional.completeSpace 𝕜 F₃
  -- Some continuous right inverse `s₀` exists; average it over the normalized Haar measure.
  obtain ⟨s₀, hs₀, hps₀⟩ := hp.exists_continuous_clm_bundle_rightInverse fun x ↦
    have := VectorBundle.finiteDimensional 𝕜 F₃ E₃ x
    .of_surjective_of_finiteDimensional (hsurj x)
  have := fun x ↦ VectorBundle.finiteDimensional 𝕜 F₂ E₂ x
  have := fun x ↦ VectorBundle.finiteDimensional 𝕜 F₃ E₃ x
  have hs₀' := (continuous_hom_bundle_iff s₀).1 hs₀
  have hE₂ := FiberBundle.totalSpaceMk_isInducing F₂ E₂
  borelize G
  refine ⟨Φ₃.averageHom Φ₂ (haarProb G) s₀, Φ₃.continuous_averageHom Φ₂ _ hs₀, fun x ↦ ?_,
    Φ₃.averageHom_equivariant Φ₂ _ hs₀' hE₂⟩
  -- Averaging commutes with `p`, and the average of the identity is the identity.
  rw [Φ₃.comp_averageHom Φ₂ Φ₃ _ hs₀' ((continuous_hom_bundle_iff p).1 hp) hpΦ (hE₂ x)
    (FiberBundle.totalSpaceMk_isInducing F₃ E₃ x), funext hps₀,
    Φ₃.averageHom_of_forall Φ₃ _ fun _ _ ↦ rfl]

/-- **Equivariant left inverses.** Let a compact group `G` act on vector bundles `E₁` and `E₂` of
finite rank over a normal paracompact space. A continuous equivariant bundle map `i : E₁ → E₂`
which is injective on every fibre has a left inverse `t : E₂ → E₁` which is again continuous and
equivariant. -/
theorem exists_equivariant_continuous_clm_bundle_leftInverse [NormedSpace ℝ F₁]
    [∀ x, NormedSpace ℝ (E₁ x)]
    (Φ₁ : LinearBundleAction 𝕜 F₁ E₁ G) (Φ₂ : LinearBundleAction 𝕜 F₂ E₂ G)
    {i : ∀ x, E₁ x →L[𝕜] E₂ x}
    (hi : Continuous fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun x ↦ E₁ x →L[𝕜] E₂ x) x (i x))
    (hinj : ∀ x, Injective (i x))
    (hiΦ : ∀ (g : G) (y : M) (u : E₁ (g⁻¹ • y)), i y (Φ₁ g y u) = Φ₂ g y (i (g⁻¹ • y) u)) :
    ∃ t : ∀ x, E₂ x →L[𝕜] E₁ x,
      Continuous (fun x ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun x ↦ E₂ x →L[𝕜] E₁ x) x (t x)) ∧
      (∀ x, (t x).comp (i x) = ContinuousLinearMap.id 𝕜 (E₁ x)) ∧
      ∀ (g : G) (y : M) (u : E₂ (g⁻¹ • y)), t y (Φ₂ g y u) = Φ₁ g y (t (g⁻¹ • y) u) := by
  have := FiniteDimensional.completeSpace 𝕜 F₁
  -- Some continuous left inverse `t₀` exists; average it over the normalized Haar measure.
  obtain ⟨t₀, ht₀, ht₀i⟩ := hi.exists_continuous_clm_bundle_leftInverse fun x ↦
    have := VectorBundle.finiteDimensional 𝕜 F₂ E₂ x
    .of_injective_of_finiteDimensional (hinj x)
  have := fun x ↦ VectorBundle.finiteDimensional 𝕜 F₁ E₁ x
  have := fun x ↦ VectorBundle.finiteDimensional 𝕜 F₂ E₂ x
  have ht₀' := (continuous_hom_bundle_iff t₀).1 ht₀
  have hE₁ := FiberBundle.totalSpaceMk_isInducing F₁ E₁
  borelize G
  refine ⟨Φ₂.averageHom Φ₁ (haarProb G) t₀, Φ₂.continuous_averageHom Φ₁ _ ht₀, fun x ↦ ?_,
    Φ₂.averageHom_equivariant Φ₁ _ ht₀' hE₁⟩
  -- Averaging commutes with `i`, and the average of the identity is the identity.
  rw [averageHom_comp Φ₁ Φ₂ Φ₁ _ ht₀' ((continuous_hom_bundle_iff i).1 hi) hiΦ (hE₁ x),
    funext ht₀i, Φ₁.averageHom_of_forall Φ₁ _ fun _ _ ↦ rfl]

/-- **Exact sequences of `G`-vector bundles split equivariantly.** Let a compact group `G` act on
vector bundles `E₁`, `E₂`, `E₃` of finite rank over a normal paracompact space, and let
`0 → E₁ → E₂ → E₃ → 0` be a fibrewise exact sequence of continuous bundle maps `i` and `p`, with
`p` equivariant. Then `p` has a continuous equivariant right inverse `s`, and
`(v, w) ↦ i v + s w` is a homeomorphism from the Whitney sum `E₁ ×ᵇ E₃` onto `E₂`, linear on
fibres. -/
theorem exists_bundleHomeomorph_prod_of_exact_of_equivariant [NormedSpace ℝ F₂]
    [∀ x, NormedSpace ℝ (E₂ x)] [∀ x, NormedSpace ℝ (E₃ x)]
    (Φ₂ : LinearBundleAction 𝕜 F₂ E₂ G) (Φ₃ : LinearBundleAction 𝕜 F₃ E₃ G)
    {i : ∀ x, E₁ x →L[𝕜] E₂ x} {p : ∀ x, E₂ x →L[𝕜] E₃ x}
    (hi : Continuous fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun x ↦ E₁ x →L[𝕜] E₂ x) x (i x))
    (hp : Continuous fun x ↦ TotalSpace.mk' (F₂ →L[𝕜] F₃)
      (E := fun x ↦ E₂ x →L[𝕜] E₃ x) x (p x))
    (hinj : ∀ x, Injective (i x)) (hexact : ∀ x, (i x).range = (p x).ker)
    (hsurj : ∀ x, Surjective (p x))
    (hpΦ : ∀ (g : G) (y : M) (u : E₂ (g⁻¹ • y)), p y (Φ₂ g y u) = Φ₃ g y (p (g⁻¹ • y) u)) :
    ∃ s : ∀ x, E₃ x →L[𝕜] E₂ x,
      Continuous (fun x ↦ TotalSpace.mk' (F₃ →L[𝕜] F₂) (E := fun x ↦ E₃ x →L[𝕜] E₂ x) x (s x)) ∧
      (∀ x, (p x).comp (s x) = ContinuousLinearMap.id 𝕜 (E₃ x)) ∧
      (∀ (g : G) (y : M) (w : E₃ (g⁻¹ • y)), s y (Φ₃ g y w) = Φ₂ g y (s (g⁻¹ • y) w)) ∧
      ∃ h : TotalSpace (F₁ × F₃) (E₁ ×ᵇ E₃) ≃ₜ TotalSpace F₂ E₂,
        ∀ (x : M) (v : E₁ x) (w : E₃ x), h ⟨x, (v, w)⟩ = ⟨x, i x v + s x w⟩ := by
  obtain ⟨s, hs, hps, hsΦ⟩ :=
    exists_equivariant_continuous_clm_bundle_rightInverse Φ₂ Φ₃ hp hsurj hpΦ
  exact ⟨s, hs, hps, hsΦ, exists_bundleHomeomorph_prod_of_rightInverse hi hs hinj hexact hps⟩

end LinearBundleAction

end TauCeti
