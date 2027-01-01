/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.Topology.VectorBundle.BundleMap
public import TauCeti.Topology.VectorBundle.ContinuousSection
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Topology.VectorBundle.FiniteDimensional
import TauCeti.Analysis.Normed.Algebra.RealField
import TauCeti.Topology.FiberBundle.Trivial
import TauCeti.Topology.VectorBundle.Section.Basic
import TauCeti.Topology.VectorBundle.Splitting
import TauCeti.Topology.VectorBundle.Trivial
import TauCeti.Topology.VectorBundle.TrivialEmbedding

/-!
# Finitely many continuous sections spanning every fibre

Over a completely regular base, for instance a compact Hausdorff space, every continuous section
defined near a point `x` agrees near `x` with a continuous section on the whole base, by
multiplication with a function supported near `x`
(`TauCeti.ContinuousSection.exists_eventually_apply_eq`). So every vector of a fibre is the value of
a continuous section (`TauCeti.ContinuousSection.exists_apply_eq`), and a bundle map which carries
continuous sections to continuous sections is continuous in charts
(`TauCeti.isContinuousBundleMap_of_forall_continuousSection`).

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

Over a compact normal base there are moreover finitely many continuous sections `sᵢ` of a real or
complex bundle `E` of finite rank and continuous sections `φᵢ` of its dual with
`∑ i, φᵢ(x)(v) • sᵢ(x) = v` for every vector `v` of every fibre
(`TauCeti.ContinuousSection.exists_sum_smul_apply_eq`). They are read off from an embedding of `E`
in a trivial bundle `B × 𝕜ᴺ` and a continuous retraction of it.

## Main results

* `TauCeti.ContinuousSection.exists_eventually_apply_eq`: every germ of a continuous section extends
  to a continuous section.
* `TauCeti.ContinuousSection.exists_apply_eq`: every vector is the value of a continuous section.
* `TauCeti.isContinuousBundleMap_of_forall_continuousSection`: continuity of a bundle map is
  detected by its action on continuous sections.
* `TauCeti.ContinuousSection.exists_mem_apply_eq_of_dense`: every vector is the value of a section
  in a given dense submodule.
* `TauCeti.ContinuousSection.exists_finite_span_apply_eq_top`: finitely many sections of a
  submodule whose values fill every fibre span every fibre.
* `TauCeti.ContinuousSection.exists_sum_smul_apply_eq`: finitely many sections of the bundle and of
  its dual which expand every vector of every fibre.

## References

* M. F. Atiyah, *K-Theory*, Benjamin, 1967, §1.4 (finitely many sections spanning every fibre over
  a compact Hausdorff base; every bundle over it is a direct summand of a trivial one).
* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2 (the same with `G`-finite
  sections, through their density).
-/

public section

noncomputable section

open Bundle Filter Set Topology

namespace TauCeti

namespace ContinuousSection

section Extension

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [TopologicalSpace B] [CompletelyRegularSpace B] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]

variable (𝕜) in
/-- **Every germ of a continuous section extends.** Over a completely regular base, a section which
is continuous on a neighbourhood of `x₀` agrees near `x₀` with a continuous section, its product
with a function which is `1` near `x₀` and is supported in the neighbourhood. -/
theorem exists_eventually_apply_eq {x₀ : B} {U : Set B} (hU : U ∈ 𝓝 x₀) {σ : ∀ x, E x}
    (hσ : ContinuousOn (fun x ↦ TotalSpace.mk' F x (σ x)) U) :
    ∃ s : ContinuousSection 𝕜 F E, ∀ᶠ x in 𝓝 x₀, s x = σ x := by
  obtain ⟨C, hC, hCclosed, hCU⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hU)
  obtain ⟨f, hf, hf₀, hfC⟩ := CompletelyRegularSpace.completely_regular x₀ (interior C)ᶜ
    isOpen_interior.isClosed_compl (by simpa using mem_interior_iff_mem_nhds.2 hC)
  -- The function `χ = min 1 (2 (1 - f))` is `1` where `f ≤ 1 / 2`, and is `0` off `C`.
  let χ : B → ℝ := fun x ↦ min 1 (2 * (1 - f x))
  have hχ : Continuous fun x ↦ algebraMap ℝ 𝕜 (χ x) := by fun_prop
  have hsupp : tsupport (fun x ↦ algebraMap ℝ 𝕜 (χ x)) ⊆ interior U :=
    (closure_minimal (fun x hx ↦ by
      by_contra hxC
      exact hx (by simp [χ, hfC fun h ↦ hxC (interior_subset h)])) hCclosed).trans hCU
  refine ⟨mk 𝕜 (fun x ↦ algebraMap ℝ 𝕜 (χ x) • σ x)
    ((hσ.mono interior_subset).smul_section_of_tsupport hχ isOpen_interior hsupp), ?_⟩
  have hlt : ∀ᶠ x in 𝓝 x₀, (f x : ℝ) < 1 / 2 :=
    (continuous_subtypeVal.comp hf).continuousAt.eventually_lt continuousAt_const (by simp [hf₀])
  filter_upwards [hlt] with x hx
  have : χ x = 1 := min_eq_left (by linarith)
  simp [this]

variable (𝕜) in
/-- **Every vector is the value of a continuous section.** Over a completely regular base, for
instance a compact Hausdorff space, every vector `v` of the fibre over `x` is the value at `x` of a
continuous section. -/
theorem exists_apply_eq {x : B} (v : E x) : ∃ s : ContinuousSection 𝕜 F E, s x = v := by
  have hx := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) x
  obtain ⟨s, hs⟩ := exists_eventually_apply_eq 𝕜
    ((trivializationAt F E x).open_baseSet.mem_nhds hx)
    ((trivializationAt F E x).continuousOn_mk_symmL (𝕜 := 𝕜)
      ((trivializationAt F E x).continuousLinearMapAt 𝕜 x v))
  exact ⟨s, hs.self_of_nhds.trans
    ((trivializationAt F E x).symmL_continuousLinearMapAt hx v)⟩

/-- **Continuity of a bundle map is detected by continuous sections.** Over a completely regular
base, a bundle map `A y : E (ψ y) →L[𝕜] E' y` covering a continuous map `ψ` is continuous in charts
as soon as it carries every continuous section `s` of `E` to a continuous section
`y ↦ A y (s (ψ y))`. For a finite-dimensional model fibre the converse is
`TauCeti.IsContinuousBundleMap.continuous_section`. -/
theorem _root_.TauCeti.isContinuousBundleMap_of_forall_continuousSection {N F' : Type*}
    [TopologicalSpace N] [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {E' : N → Type*}
    [TopologicalSpace (TotalSpace F' E')] [∀ y, NormedAddCommGroup (E' y)]
    [∀ y, NormedSpace 𝕜 (E' y)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E'] {ψ : N → B}
    (hψ : Continuous ψ) {A : ∀ y, E (ψ y) →L[𝕜] E' y}
    (hA : ∀ s : ContinuousSection 𝕜 F E, Continuous fun y ↦ TotalSpace.mk' F' y (A y (s (ψ y)))) :
    IsContinuousBundleMap 𝕜 F F' ψ A := by
  refine isContinuousBundleMap_iff.2 fun e _ e' _ v y₀ hy₀ ↦ ContinuousAt.continuousWithinAt ?_
  -- Near `ψ y₀`, the section with constant coordinates `v` is a global continuous section `s`.
  obtain ⟨s, hs⟩ := exists_eventually_apply_eq 𝕜 (e.open_baseSet.mem_nhds hy₀.1)
    (e.continuousOn_mk_symmL (𝕜 := 𝕜) v)
  refine ((e'.continuousAt_section_iff hy₀.2).1 (hA s).continuousAt).congr ?_
  filter_upwards [hψ.continuousAt.eventually hs, e'.open_baseSet.mem_nhds hy₀.2] with y hy hy'
  simp [e'.continuousLinearMapAt_apply_of_mem 𝕜 hy', hy]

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

section Expansion

variable (𝕜 : Type*) {B : Type*} (F : Type*) [NontriviallyNormedField 𝕜]
  [NormedAlgebra ℝ 𝕜] [TopologicalSpace B] [CompactSpace B] [NormalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- **Finitely many sections expand every vector.** Over a compact normal base, a real or complex
vector bundle `E` of finite rank has finitely many continuous sections `s i`, and its dual bundle as
many continuous sections `φ i`, such that every vector `v` of every fibre `E x` is
`∑ i, φ i x v • s i x`. The sections `s i` need not be linearly independent in the fibres. -/
theorem exists_sum_smul_apply_eq : ∃ (N : ℕ) (s : Fin N → ContinuousSection 𝕜 F E)
    (φ : Fin N → ContinuousSection 𝕜 (StrongDual 𝕜 F) fun x ↦ StrongDual 𝕜 (E x)),
    ∀ x (v : E x), ∑ i, φ i x v • s i x = v := by
  have := NormedAlgebra.Real.completeSpace 𝕜
  have := FiniteDimensional.completeSpace 𝕜 F
  have := VectorBundle.isTopologicalAddGroup 𝕜 F E
  have := VectorBundle.continuousSMul 𝕜 F E
  obtain ⟨N, j, hj, hinj⟩ := exists_continuous_injective_fin_of_compactSpace (𝕜 := 𝕜) (F := F)
    (E := E)
  -- The embedding `j` in the trivial bundle has a continuous retraction `t`.
  have hj' := continuous_hom_trivial_iff.2 hj
  obtain ⟨t, ht, htj⟩ := hj'.exists_continuous_clm_bundle_leftInverse fun x ↦ by
    have := VectorBundle.finiteDimensional 𝕜 F E x
    have := FiberBundle.t2Space F E x
    exact ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional (hinj x)
  -- Take the images under `t` of the standard basis, and the coordinates of `j`.
  refine ⟨N, fun i ↦ mk 𝕜 (fun x ↦ t x (Pi.single i 1)) ?_, fun i ↦
    mk 𝕜 (fun x ↦ (ContinuousLinearMap.proj i).comp (j x))
      (continuous_hom_trivial_iff.2 ((continuous_apply i).comp hj)), fun x v ↦ ?_⟩
  · have he : Continuous fun _ : B ↦ (Pi.single i 1 : Fin N → 𝕜) := continuous_const
    exact ht.clm_bundle_apply (Trivial.continuous_section_iff.2 he)
  · calc _ = t x (∑ i, j x v i • Pi.single i 1) := by simp [map_sum, map_smul]
      _ = v := by rw [← pi_eq_sum_univ' (j x v)]; exact congr($(htj x) v)

end Expansion

end ContinuousSection

end TauCeti
