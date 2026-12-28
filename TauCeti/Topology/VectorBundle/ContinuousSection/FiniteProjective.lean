/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.ContinuousSection
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.Atlas
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.SerreSwan
import TauCeti.Topology.VectorBundle.ModelFiber

/-!
# The sections of a vector bundle form a finitely generated projective module

Let `E` be a real or complex vector bundle with finite-dimensional model fibre `F` over a compact
normal space `B`, for instance a compact Hausdorff space. The module
`TauCeti.ContinuousSection 𝕜 F E` of its continuous sections is a finitely generated projective
module over the ring `C(B, 𝕜)` of continuous functions.

This is the part of Swan's theorem (`TauCeti.FiniteRankAtlas.serreSwanEquivalence`) which concerns
a single bundle, read for a bundle presented by a Mathlib `VectorBundle`. The two presentations are
compared by `TauCeti.ContinuousSection.equivAtlasSection`: a bundle with model fibre `Fin n → 𝕜` has
the same sections as its atlas in `TauCeti.FiniteRankAtlas 𝕜 B`.

## Main definitions

* `TauCeti.ContinuousSection.equivAtlasSection`: the sections of a bundle of rank `n` are the
  sections of its atlas.

## Main results

* `TauCeti.ContinuousSection.finite_of_compactSpace` and
  `TauCeti.ContinuousSection.projective_of_compactSpace`: over a compact normal base the sections of
  a finite-dimensional real or complex vector bundle form a finitely generated projective module.

## References

* R. G. Swan, *Vector bundles and projective modules*, Trans. Amer. Math. Soc. 105 (1962), 264–277.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter I, §4.
-/

public section

open Bundle Module

namespace TauCeti.ContinuousSection

section Homeomorph

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] {A : FiniteRankAtlas 𝕜 B} (e : ∀ x, E x ≃ₗ[𝕜] A.Fiber x)
  (h : TotalSpace F E ≃ₜ TotalSpace Unit A.Fiber) (he : ∀ p, h p = ⟨p.proj, e p.proj p.snd⟩)

/-- Fibrewise linear equivalences forming a homeomorphism of total spaces identify the continuous
sections. -/
private def equivOfHomeomorph : ContinuousSection 𝕜 F E ≃ₗ[C(B, 𝕜)] A.Section where
  toFun s := ⟨fun x ↦ e x (s x), (h.continuous.comp s.continuous).congr fun _ ↦ he _⟩
  invFun s := .mk 𝕜 (fun x ↦ (e x).symm (s x)) <|
    (h.symm.continuous.comp s.continuous).congr fun x ↦ by
      rw [Function.comp_apply, Homeomorph.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
  map_add' s t := by ext; simp
  map_smul' c s := by ext; simp
  left_inv s := by ext; simp
  right_inv s := by ext; simp

private theorem equivOfHomeomorph_apply (s : ContinuousSection 𝕜 F E) (x : B) :
    equivOfHomeomorph e h he s x = e x (s x) := rfl

private theorem equivOfHomeomorph_symm_apply (s : A.Section) (x : B) :
    (equivOfHomeomorph e h he).symm s x = (e x).symm (s x) := by
  rw [LinearEquiv.eq_symm_apply, ← equivOfHomeomorph_apply e h he, LinearEquiv.apply_symm_apply]

end Homeomorph

section Atlas

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {B : Type*} [TopologicalSpace B] (n : ℕ)
  (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace (Fin n → 𝕜) E)] [FiberBundle (Fin n → 𝕜) E]
  [VectorBundle 𝕜 (Fin n → 𝕜) E]

/-- The continuous sections of a vector bundle with model fibre `Fin n → 𝕜` are the continuous
sections of its atlas, by the preferred chart `FiniteRankBundle.fiberContinuousLinearEquiv` on each
fibre. -/
noncomputable def equivAtlasSection : ContinuousSection 𝕜 (Fin n → 𝕜) E ≃ₗ[C(B, 𝕜)]
    (FiniteRankBundle.ofBundle 𝕜 n E).toAtlas.Section :=
  equivOfHomeomorph
    (fun x ↦ ((FiniteRankBundle.ofBundle 𝕜 n E).fiberContinuousLinearEquiv x).toLinearEquiv)
    ((FiniteRankBundle.ofBundleHomeomorph 𝕜 n E).symm.trans
      (FiniteRankBundle.ofBundle 𝕜 n E).toAtlasHomeomorph) fun p ↦ by
    rw [Homeomorph.trans_apply, FiniteRankBundle.toAtlasHomeomorph_apply,
      FiniteRankBundle.ofBundleHomeomorph_symm_apply]
    -- Both sides are `⟨p.proj, _⟩` with the same chart applied to `p.snd`.
    rfl

@[simp]
theorem equivAtlasSection_apply (s : ContinuousSection 𝕜 (Fin n → 𝕜) E) (x : B) :
    equivAtlasSection 𝕜 n E s x =
      (FiniteRankBundle.ofBundle 𝕜 n E).fiberContinuousLinearEquiv x (s x) :=
  equivOfHomeomorph_apply _ _ _ s x

@[simp]
theorem equivAtlasSection_symm_apply (s : (FiniteRankBundle.ofBundle 𝕜 n E).toAtlas.Section)
    (x : B) : (equivAtlasSection 𝕜 n E).symm s x =
      ((FiniteRankBundle.ofBundle 𝕜 n E).fiberContinuousLinearEquiv x).symm (s x) :=
  equivOfHomeomorph_symm_apply _ _ _ s x

end Atlas

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [CompactSpace B] [NormalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

omit [CompactSpace B] [NormalSpace B] in
variable (𝕜 F E) in
private theorem exists_equiv_atlasSection :
    ∃ A : FiniteRankAtlas 𝕜 B, Nonempty (ContinuousSection 𝕜 F E ≃ₗ[C(B, 𝕜)] A.Section) := by
  obtain ⟨_, h_ind, _, _⟩ := VectorBundle.exists_modelFiber_of_continuousLinearEquiv (E := E) F
    (ContinuousLinearEquiv.ofFinrankEq (by simp) : F ≃L[𝕜] (Fin (finrank 𝕜 F) → 𝕜))
  exact ⟨_, ⟨(modelFiberEquiv h_ind).trans (equivAtlasSection 𝕜 (finrank 𝕜 F) E)⟩⟩

/-- Over a compact normal base the continuous sections of a finite-dimensional real or complex
vector bundle form a finitely generated module over the continuous functions. -/
instance finite_of_compactSpace : Module.Finite C(B, 𝕜) (ContinuousSection 𝕜 F E) :=
  have ⟨_, ⟨e⟩⟩ := exists_equiv_atlasSection 𝕜 F E
  .equiv e.symm

/-- Over a compact normal base the continuous sections of a finite-dimensional real or complex
vector bundle form a projective module over the continuous functions. -/
instance projective_of_compactSpace : Module.Projective C(B, 𝕜) (ContinuousSection 𝕜 F E) :=
  have ⟨_, ⟨e⟩⟩ := exists_equiv_atlasSection 𝕜 F E
  .of_equiv e.symm

end TauCeti.ContinuousSection
