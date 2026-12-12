/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.ContinuousSection
public import TauCeti.Topology.VectorBundle.Extension

/-!
# Finitely many continuous sections spanning every fibre

Over a normal paracompact base in which points are closed, for instance a compact Hausdorff space,
every vector of a fibre of a real or complex vector bundle of finite rank is the value of a
continuous section (`TauCeti.ContinuousSection.exists_apply_eq`): this is the Tietze extension of
sections from the closed set `{x}` (`TauCeti.exists_continuous_section_extension`).

Over a compact Hausdorff base the continuous sections form a Banach space for the sup norm, and
every vector of a fibre is also the value of a section in any dense submodule `S` of it, for
instance the `G`-finite sections of an equivariant bundle: the values at `x` of the sections in `S`
form a subspace of the finite-dimensional fibre, which is closed and so contains the values of the
closure of `S` (`TauCeti.ContinuousSection.exists_mem_apply_eq_of_dense`). Spanning a fibre is an
open condition on the base point, since in a trivialization it is the linear independence of a basis
of coordinate vectors, so over a compact base finitely many sections of any submodule `S` whose
values fill every fibre span every fibre
(`TauCeti.ContinuousSection.exists_finite_span_apply_eq_top`). For the `G`-finite sections
of an equivariant bundle this gives a finite-dimensional subrepresentation of the continuous
sections whose values fill every fibre
(`TauCeti.IsometricBundleAction.exists_finiteDimensional_subrepresentation_forall_exists_apply_eq`).

## Main results

* `TauCeti.ContinuousSection.exists_apply_eq`: every vector is the value of a continuous section.
* `TauCeti.ContinuousSection.exists_mem_apply_eq_of_dense`: every vector is the value of a section
  in a given dense submodule.
* `TauCeti.ContinuousSection.exists_finite_span_apply_eq_top`: finitely many sections of a
  submodule whose values fill every fibre span every fibre.

## References

* M. F. Atiyah, *K-Theory*, Benjamin, 1967, §1.4 (finitely many sections spanning every fibre over
  a compact Hausdorff base).
* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2 (the same with `G`-finite
  sections, through their density).
-/

public section

noncomputable section

open Bundle Filter Set Topology

namespace TauCeti

namespace ContinuousSection

section Extension

universe u w

variable {𝕜 : Type*} {B : Type u} {F : Type w} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B] [T1Space B] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [TietzeExtension.{u, w} F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E]

variable (𝕜) in
/-- **Every vector is the value of a continuous section.** Over a normal paracompact base in which
points are closed, for a model fibre with the Tietze extension property (for instance a
finite-dimensional real or complex normed space), every vector `v` of the fibre over `x` is the
value at `x` of a continuous section. -/
theorem exists_apply_eq {x : B} (v : E x) : ∃ s : ContinuousSection 𝕜 F E, s x = v := by
  classical
  obtain ⟨τ, hτ, hτx⟩ := exists_continuous_section_extension (F := F) 𝕜 isClosed_singleton
    (σ := fun y ↦ if h : y = x then h ▸ v else 0) (continuousOn_singleton _ _)
  exact ⟨mk 𝕜 τ hτ, by simpa using hτx x rfl⟩

end Extension

section Dense

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [CompactSpace B] [T2Space B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  {S : Submodule 𝕜 (ContinuousSection 𝕜 F E)}

/-- **Values of a dense submodule.** Over a compact Hausdorff base, every vector of a fibre of a
real or complex vector bundle of finite rank is the value of a section in any submodule `S` of the
continuous sections which is dense for the sup norm. -/
theorem exists_mem_apply_eq_of_dense (hS : Dense (S : Set (ContinuousSection 𝕜 F E))) {x : B}
    (v : E x) : ∃ s ∈ S, s x = v := by
  -- Read the fibre over `x` in the model fibre, where the values of `S` form a closed subspace.
  let L : E x ≃L[𝕜] F := (trivializationAt F E x).continuousLinearEquivAt 𝕜 x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  let P : Submodule 𝕜 F := S.map ((L : E x →L[𝕜] F).comp (evalCLM 𝕜 x)).toLinearMap
  -- The sections whose value at `x` reads in `P` form a closed set containing `S`.
  have hclosed : IsClosed {s : ContinuousSection 𝕜 F E | L (s x) ∈ P} := by
    simpa [preimage, Function.comp_def] using P.isClosed_of_finiteDimensional.preimage
      (L.continuous.comp (evalCLM (F := F) (E := E) 𝕜 x).continuous)
  have hsub : (S : Set (ContinuousSection 𝕜 F E)) ⊆ {s : ContinuousSection 𝕜 F E | L (s x) ∈ P} :=
    fun s hs ↦ ⟨s, hs, by simp⟩
  obtain ⟨t, htv⟩ := exists_apply_eq (F := F) 𝕜 v
  obtain ⟨s, hs, hst⟩ : L (t x) ∈ P := closure_minimal hsub hclosed (hS.closure_eq ▸ mem_univ t)
  exact ⟨s, hs, L.injective (by simpa [htv] using hst)⟩

end Dense

section Spanning

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {S : Submodule 𝕜 (ContinuousSection 𝕜 F E)}

/-- **Local spanning.** For a submodule `S` of the continuous sections of a vector bundle of finite
rank whose values at `x₀` fill the fibre, `x₀` has a neighbourhood on which the values of finitely
many sections of `S` span the fibres. -/
private theorem exists_finite_eventually_span_apply_eq_top {x₀ : B}
    (hS : ∀ v : E x₀, ∃ s ∈ S, s x₀ = v) :
    ∃ T : Set (ContinuousSection 𝕜 F E), T.Finite ∧ T ⊆ S ∧
      ∀ᶠ x in 𝓝 x₀, Submodule.span 𝕜 ((fun s : ContinuousSection 𝕜 F E ↦ s x) '' T) = ⊤ := by
  let e := trivializationAt F E x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let b := Module.finBasis 𝕜 F
  -- Choose sections of `S` whose values at `x₀` read as the basis `b` in the chart `e`.
  choose s hsS hsx₀ using fun i ↦ hS (e.symm x₀ (b i))
  -- Their coordinates are continuous at `x₀`, and linear independence is an open condition.
  have hcoord : ContinuousAt (fun x i ↦ (e ⟨x, s i x⟩).2) x₀ :=
    continuousAt_pi.2 fun i ↦ ((e.continuousOn_section_iff subset_rfl).1
      (s i).continuous.continuousOn).continuousAt (e.open_baseSet.mem_nhds hx₀)
  have hb : (fun i ↦ (e ⟨x₀, s i x₀⟩).2) = b := funext fun i ↦ by
    rw [hsx₀, e.apply_mk_symm hx₀]
  have hind : ∀ᶠ x in 𝓝 x₀, LinearIndependent 𝕜 fun i ↦ (e ⟨x, s i x⟩).2 :=
    hcoord.eventually (hb ▸ b.linearIndependent.eventually)
  refine ⟨range s, finite_range s, range_subset_iff.2 hsS, ?_⟩
  filter_upwards [hind, e.open_baseSet.mem_nhds hx₀] with x hx hxe
  -- At such a point the coordinates are the values read in the chart, so the values are
  -- linearly independent, and as many as the rank: they span the fibre.
  let L : E x ≃L[𝕜] F := e.continuousLinearEquivAt 𝕜 x hxe
  have : FiniteDimensional 𝕜 (E x) := L.symm.toLinearEquiv.finiteDimensional
  rw [← range_comp]
  exact (hx.of_comp (L : E x →ₗ[𝕜] F)).span_eq_top_of_card_eq_finrank'
    (by simp [L.toLinearEquiv.finrank_eq])

/-- **Finitely many sections span every fibre.** Over a compact base, for a submodule `S` of the
continuous sections of a vector bundle of finite rank whose values fill every fibre, there are
finitely many sections of `S` whose values span the fibre over every point. For instance `S` may be
any submodule which is dense for the sup norm, over a compact Hausdorff base and over `ℝ` or `ℂ`
(`TauCeti.ContinuousSection.exists_mem_apply_eq_of_dense`). -/
theorem exists_finite_span_apply_eq_top [CompactSpace B] (hS : ∀ x (v : E x), ∃ s ∈ S, s x = v) :
    ∃ T : Set (ContinuousSection 𝕜 F E), T.Finite ∧ T ⊆ S ∧
      ∀ x, Submodule.span 𝕜 ((fun s : ContinuousSection 𝕜 F E ↦ s x) '' T) = ⊤ := by
  choose T hTfin hTS hT using fun x₀ ↦ exists_finite_eventually_span_apply_eq_top (hS x₀)
  -- Finitely many of the neighbourhoods on which the chosen sections span cover the base.
  obtain ⟨I, hI⟩ := CompactSpace.elim_nhds_subcover _ hT
  refine ⟨⋃ x₀ ∈ I, T x₀, I.finite_toSet.biUnion fun x₀ _ ↦ hTfin x₀,
    iUnion₂_subset fun x₀ _ ↦ hTS x₀, fun x ↦ ?_⟩
  obtain ⟨x₀, hx₀I, hx⟩ := mem_iUnion₂.1 (hI.ge (mem_univ x))
  exact eq_top_mono (Submodule.span_mono (image_mono (subset_biUnion_of_mem hx₀I))) hx

end Spanning

end ContinuousSection

end TauCeti
