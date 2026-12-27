/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
public import TauCeti.Topology.VectorBundle.Subbundle
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.InnerProductSpace.Projection.Nested
import TauCeti.Topology.VectorBundle.ConstantRank
import TauCeti.Topology.VectorBundle.GramSchmidt
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.Section.Basic

/-!
# Orthogonal complements of subbundles

Let `E → B` be a vector bundle over `𝕜 = ℝ` or `ℂ` with fibre inner products whose norms vary
continuously, and let `W` be a subbundle of `E`: a family of subspaces of the fibres with continuous
local frames (`TauCeti.HasLocalSubbundleFrames`). This file shows that the fibrewise orthogonal
projection onto `W` is continuous on the total space of `E`
(`TauCeti.HasLocalSubbundleFrames.continuous_starProjection`), and that for a second subbundle `L`
contained in `W` the orthogonal complements `Lᗮ ⊓ W` of `L` in `W` form a subbundle of rank
`rank W - rank L` (`TauCeti.HasLocalSubbundleFrames.orthogonal_inf`). For `W` the whole bundle these
are the orthogonal complements `Lᗮ` (`TauCeti.HasLocalSubbundleFrames.orthogonal`).

Near a point the Gram–Schmidt process turns a local frame of `W` into an orthonormal one `u`
(`TauCeti.IsSubbundleFrameOn.gramSchmidtNormed`), and the projection of `v` onto `W` is
`∑ i, ⟪u i, v⟫ • u i`, which is continuous. The complement `Lᗮ ⊓ W` is the range of the difference
of the projections onto `W` and `L`, a continuous bundle map of constant rank, so it has local
frames by `TauCeti.hasLocalSubbundleFrames_range`.

## Main results

* `TauCeti.continuousFiberNorm_subbundle`: the fibre norms of a family of subspaces are continuous.
* `TauCeti.IsSubbundleFrameOn.gramSchmidtNormed`: Gram–Schmidt turns a continuous local frame of a
  subbundle into another one, which is orthonormal at each point by
  `InnerProductSpace.gramSchmidtNormed_orthonormal`.
* `TauCeti.HasLocalSubbundleFrames.continuous_starProjection`: the orthogonal projection onto a
  subbundle is continuous.
* `TauCeti.HasLocalSubbundleFrames.orthogonal_inf`: the orthogonal complement of a subbundle in a
  larger one is a subbundle.
* `TauCeti.HasLocalSubbundleFrames.orthogonal`: the orthogonal complement of a subbundle is a
  subbundle.
* `TauCeti.hasLocalSubbundleFrames_orthogonal_span_singleton`: the orthogonal complement of a
  nowhere vanishing section is a subbundle of corank one.
-/

public section

open Bundle Filter Function InnerProductSpace Module Set Topology

namespace TauCeti

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)]

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace 𝕜 F] in
variable (F) in
/-- The fibre norms of a family of subspaces are continuous for the subspace topology on its total
space. -/
theorem continuousFiberNorm_subbundle (F' : Type*) [ContinuousFiberNorm F E]
    (W : Π x, Submodule 𝕜 (E x)) :
    letI := subbundleTopology F (F' := F') W
    ContinuousFiberNorm F' fun x ↦ W x :=
  letI := subbundleTopology F (F' := F') W
  ⟨continuous_norm_subbundle (ContinuousFiberNorm.continuous_norm (F := F) (E := E)) F' W⟩

namespace IsSubbundleFrameOn

variable {ι : Type*} {W : Π x, Submodule 𝕜 (E x)} {X : ι → Π x, E x} {U : Set B}

/-- **Gram–Schmidt for local frames of a subbundle.** Normalized Gram–Schmidt applied in each fibre
turns a continuous local frame of `W` into a continuous local frame of `W`, orthonormal at each
point by `gramSchmidtNormed_orthonormal`. -/
theorem gramSchmidtNormed [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
    [LinearOrder ι] [LocallyFiniteOrderBot ι] (hX : IsSubbundleFrameOn F W X U) :
    IsSubbundleFrameOn F W (fun i x ↦ InnerProductSpace.gramSchmidtNormed 𝕜 (X · x) i) U where
  continuousOn i := ContinuousOn.gramSchmidtNormed_bundle (b := id) i
    (fun j _ ↦ hX.continuousOn j) fun _ hx ↦ (hX.linearIndependent hx).linearIndepOn _
  linearIndependent hx := gramSchmidtNormed_linearIndependent (hX.linearIndependent hx)
  span_eq hx := by rw [span_gramSchmidtNormed_range, span_gramSchmidt, hX.span_eq hx]

end IsSubbundleFrameOn

namespace HasLocalSubbundleFrames

variable [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  {m n : ℕ} {L W : Π x, Submodule 𝕜 (E x)}

/-- **The orthogonal projection onto a subbundle is continuous** on the total space. -/
theorem continuous_starProjection (hW : HasLocalSubbundleFrames F (Fin n) W)
    [∀ x, (W x).HasOrthogonalProjection] :
    Continuous fun p : TotalSpace F E ↦
      TotalSpace.mk' F p.proj ((W p.proj).starProjection p.snd) := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  obtain ⟨U, hU, hp₀, X, hX⟩ := hasLocalSubbundleFrames_iff.1 hW p₀.proj
  set u : Fin n → Π x, E x := fun i x ↦ InnerProductSpace.gramSchmidtNormed 𝕜 (X · x) i
  have hu' : IsSubbundleFrameOn F W u U := hX.gramSchmidtNormed
  have hproj : ContinuousAt (TotalSpace.proj : TotalSpace F E → B) p₀ :=
    (FiberBundle.continuous_proj F E).continuousAt
  refine (FiberBundle.continuousAt_totalSpace F _).2 ⟨hproj, ?_⟩
  -- Near `p₀` the projection is the frame `u`, read in the trivialization at `p₀.proj`, applied to
  -- the coefficients `⟪u i, v⟫`.
  have hcoef : ContinuousAt (fun p : TotalSpace F E ↦ fun i ↦ inner 𝕜 (u i p.proj) p.snd) p₀ :=
    continuousAt_pi.2 fun i ↦ ContinuousAt.inner_bundle_of_continuousFiberNorm
      (((hu'.continuousOn i).continuousAt (hU.mem_nhds hp₀)).comp hproj) continuousAt_id
  have hframe : ContinuousAt (fun p : TotalSpace F E ↦
      IsSubbundleFrameOn.trivOperator 𝕜 F u p₀.proj p.proj) p₀ :=
    (IsSubbundleFrameOn.continuousAt_trivOperator fun i ↦
      (hu'.continuousOn i).continuousAt (hU.mem_nhds hp₀)).comp hproj
  refine (hframe.clm_apply hcoef).congr ?_
  filter_upwards [hproj.eventually (hU.mem_nhds hp₀), hproj.eventually
    ((trivializationAt F E p₀.proj).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' p₀.proj))] with p hp hpb
  have hon : Orthonormal 𝕜 (u · p.proj) :=
    gramSchmidtNormed_orthonormal (hX.linearIndependent hp)
  rw [IsSubbundleFrameOn.trivOperator_apply hpb, hon.starProjection_apply_eq_sum (hu'.span_eq hp)]

/-- **The orthogonal complement of a subbundle in a larger one is a subbundle.** For subbundles
`L ≤ W` of ranks `m` and `n`, the orthogonal complements `Lᗮ ⊓ W` have continuous local frames with
`n - m` members. -/
theorem orthogonal_inf [FiniteDimensional 𝕜 F] (hL : HasLocalSubbundleFrames F (Fin m) L)
    (hW : HasLocalSubbundleFrames F (Fin n) W) (hLW : ∀ x, L x ≤ W x) :
    HasLocalSubbundleFrames F (Fin (n - m)) fun x ↦ (L x)ᗮ ⊓ W x := by
  have (x : B) : FiniteDimensional 𝕜 (E x) := VectorBundle.finiteDimensional 𝕜 F E x
  have hrange (x : B) : ((W x).starProjection - (L x).starProjection).range = (L x)ᗮ ⊓ W x := by
    rw [Submodule.starProjection_sub_starProjection_of_le (hLW x), Submodule.range_starProjection]
  simp only [← hrange]
  refine hasLocalSubbundleFrames_range (F₁ := F) (E₁ := E)
    (φ := fun x ↦ (W x).starProjection - (L x).starProjection)
    ((continuous_hom_bundle_iff _).2 ?_) fun x ↦ ?_
  · exact hW.continuous_starProjection.sub_totalSpace 𝕜 hL.continuous_starProjection
  · have h := Submodule.finrank_add_inf_finrank_orthogonal (hLW x)
    rw [hL.finrank_eq, hW.finrank_eq, Fintype.card_fin, Fintype.card_fin] at h
    rw [hrange]
    omega

/-- **The orthogonal complement of a subbundle is a subbundle.** For a subbundle `L` of rank `m` of
a bundle with model fibre `F`, the orthogonal complements `Lᗮ` have continuous local frames with
`finrank 𝕜 F - m` members. -/
theorem orthogonal [FiniteDimensional 𝕜 F] (hL : HasLocalSubbundleFrames F (Fin m) L) :
    HasLocalSubbundleFrames F (Fin (finrank 𝕜 F - m)) fun x ↦ (L x)ᗮ := by
  simpa only [inf_top_eq] using hL.orthogonal_inf hasLocalSubbundleFrames_top fun _ ↦ le_top

end HasLocalSubbundleFrames

section Section

variable {V : Π x, E x}

omit [NormedAddCommGroup F] [NormedSpace 𝕜 F] in
/-- **The lines spanned by a nowhere vanishing section form a subbundle**: the section itself is a
continuous frame. -/
theorem hasLocalSubbundleFrames_span_singleton
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0) :
    HasLocalSubbundleFrames F (Fin 1) fun x ↦ 𝕜 ∙ V x :=
  hasLocalSubbundleFrames_iff.2 fun x ↦ ⟨univ, isOpen_univ, mem_univ x, fun _ ↦ V,
    { continuousOn _ := hV.continuousOn
      linearIndependent {x} _ := linearIndependent_unique_iff.2 (hV₀ x)
      span_eq _ := by rw [range_const] }⟩

/-- **The orthogonal complement of a nowhere vanishing section is a subbundle** of corank one. -/
theorem hasLocalSubbundleFrames_orthogonal_span_singleton [FiberBundle F E] [VectorBundle 𝕜 F E]
    [ContinuousFiberNorm F E] {k : ℕ}
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0)
    (hF : finrank 𝕜 F = k + 1) :
    HasLocalSubbundleFrames F (Fin k) fun x ↦ (𝕜 ∙ V x)ᗮ := by
  have : FiniteDimensional 𝕜 F := .of_finrank_eq_succ hF
  simpa [hF] using (hasLocalSubbundleFrames_span_singleton (𝕜 := 𝕜) hV hV₀).orthogonal

end Section

end TauCeti
