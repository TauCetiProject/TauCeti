/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import TauCeti.Topology.VectorBundle.Pullback
public import TauCeti.Topology.VectorBundle.Subbundle.Map
import Mathlib.Topology.VectorBundle.FiniteDimensional
import TauCeti.Order.CompleteLattice.Basic

/-!
# Orthogonal splittings of vector bundles into line subbundles

Let `E → B` be a vector bundle over `𝕜 = ℝ` or `ℂ` with fibre inner products. An orthogonal
splitting of `E` into `n` lines is a family `L 0, …, L (n - 1)` of line subbundles that are pairwise
orthogonal and span every fibre (`TauCeti.IsOrthogonalLineSplitting`). The lines are families of
subspaces of the fibres with continuous local frames, so no isomorphism of `E` with an external
direct sum is chosen.

Splittings pull back along continuous maps, and they are built and taken apart one line at a time: a
line subbundle and a splitting of its orthogonal complement give a splitting
(`TauCeti.IsOrthogonalLineSplitting.cons`), and conversely the lines `L 1, …, L n` split the
orthogonal complement of `L 0` (`TauCeti.IsOrthogonalLineSplitting.tail`). The splitting principle,
`TauCeti.exists_isOrthogonalLineSplitting` in
`TauCeti.Topology.VectorBundle.Projectivization.Splitting`, provides splittings after a pullback.

## Main definitions

* `TauCeti.IsOrthogonalLineSplitting F L`: the line subbundles `L 0, …, L (n - 1)` of a bundle with
  fibre inner products are orthogonal and span it.

## Main results

* `TauCeti.IsOrthogonalLineSplitting.isInternal`: each fibre is the internal direct sum of the
  lines.
* `TauCeti.IsOrthogonalLineSplitting.eq_finrank`: the number of lines is the rank of the bundle.
* `TauCeti.IsOrthogonalLineSplitting.pullback`: splittings pull back.
* `TauCeti.IsOrthogonalLineSplitting.cons`: a line subbundle and a splitting of its orthogonal
  complement give a splitting.
* `TauCeti.IsOrthogonalLineSplitting.tail`: the other lines split the orthogonal complement of the
  first one.
-/

public section

open Bundle Function Module

namespace TauCeti

variable {𝕜 B : Type*} [RCLike 𝕜] [TopologicalSpace B] (F : Type*) {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)] {n : ℕ}

/-- An **orthogonal splitting** of a bundle `E` into `n` line subbundles `L 0, …, L (n - 1)`: each
`L i` is a family of lines of the fibres of `E` with continuous local frames, different ones are
orthogonal in every fibre, and together they span every fibre. -/
structure IsOrthogonalLineSplitting (L : Fin n → Π x, Submodule 𝕜 (E x)) : Prop where
  /-- Each summand is a line subbundle. -/
  hasLocalSubbundleFrames (i : Fin n) : HasLocalSubbundleFrames F (Fin 1) (L i)
  /-- Different summands are orthogonal. -/
  pairwise_isOrtho (x : B) : Pairwise fun i j ↦ L i x ⟂ L j x
  /-- The summands span the bundle. -/
  iSup_eq_top (x : B) : ⨆ i, L i x = ⊤

namespace IsOrthogonalLineSplitting

variable {F} {L : Fin n → Π x, Submodule 𝕜 (E x)}

/-- The summands of a splitting into line subbundles are lines. -/
theorem finrank_eq_one (hL : IsOrthogonalLineSplitting F L) (i : Fin n) (x : B) :
    finrank 𝕜 (L i x) = 1 := by
  simpa using (hL.hasLocalSubbundleFrames i).finrank_eq x

/-- The lines of a splitting form an orthogonal family in every fibre. -/
theorem orthogonalFamily (hL : IsOrthogonalLineSplitting F L) (x : B) :
    OrthogonalFamily 𝕜 (fun i ↦ L i x) fun i ↦ (L i x).subtypeₗᵢ :=
  OrthogonalFamily.of_pairwise (hL.pairwise_isOrtho x)

/-- Every fibre is the internal direct sum of the lines of a splitting. -/
theorem isInternal (hL : IsOrthogonalLineSplitting F L) (x : B) :
    DirectSum.IsInternal fun i ↦ L i x :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (hL.orthogonalFamily x).independent (hL.iSup_eq_top x)

/-- A splitting into line subbundles has as many summands as the rank of the bundle. -/
theorem eq_finrank [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiberBundle F E] [VectorBundle 𝕜 F E]
    [FiniteDimensional 𝕜 F] [Nonempty B] (hL : IsOrthogonalLineSplitting F L) :
    n = finrank 𝕜 F := by
  obtain ⟨x⟩ := ‹Nonempty B›
  have := VectorBundle.finiteDimensional 𝕜 F E x
  have h := (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i ↦ L i x)
    (hL.isInternal x)).finrank_eq
  rw [Module.finrank_directSum] at h
  simpa [hL.finrank_eq_one, (VectorBundle.continuousLinearEquivAt 𝕜 F E x).finrank_eq] using h

/-- The pullback of an orthogonal splitting into line subbundles is one of the pullback bundle. -/
theorem pullback {B' : Type*} [TopologicalSpace B']
    (hL : IsOrthogonalLineSplitting F L) (f : C(B', B)) :
    IsOrthogonalLineSplitting F (E := (f : B' → B) *ᵖ E) fun i y ↦ L i (f y) where
  hasLocalSubbundleFrames i := (hL.hasLocalSubbundleFrames i).pullback f
  pairwise_isOrtho y := hL.pairwise_isOrtho (f y)
  iSup_eq_top y := hL.iSup_eq_top (f y)

/-- The empty family is an orthogonal splitting of a bundle with zero fibres. -/
theorem of_subsingleton [∀ x, Subsingleton (E x)] (L : Fin 0 → Π x, Submodule 𝕜 (E x)) :
    IsOrthogonalLineSplitting F L where
  hasLocalSubbundleFrames i := i.elim0
  pairwise_isOrtho _ i := i.elim0
  iSup_eq_top _ := Subsingleton.elim _ _

/-- **Splitting off one line.** Let `L₀` be a line subbundle of `E`, and `φ` a continuous fibrewise
isometric embedding of a bundle `E'` into `E` whose range is the orthogonal complement of `L₀`. Then
`L₀` and the images of the lines of an orthogonal splitting of `E'` form an orthogonal splitting
of `E`. -/
theorem cons {F' : Type*} {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')]
    [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace 𝕜 (E' x)]
    {L' : Fin n → Π x, Submodule 𝕜 (E' x)} (hL' : IsOrthogonalLineSplitting F' L')
    {L₀ : Π x, Submodule 𝕜 (E x)} [∀ x, (L₀ x).HasOrthogonalProjection]
    (hL₀ : HasLocalSubbundleFrames F (Fin 1) L₀) (φ : Π x, E' x →ₗᵢ[𝕜] E x)
    (hφ : Continuous fun p : TotalSpace F' E' ↦ TotalSpace.mk' F p.proj (φ p.proj p.snd))
    (hrange : ∀ x, (φ x).toLinearMap.range = (L₀ x)ᗮ) :
    IsOrthogonalLineSplitting F (Fin.cons (α := fun _ ↦ Π x, Submodule 𝕜 (E x)) L₀
      fun i x ↦ (L' i x).map (φ x).toLinearMap) where
  hasLocalSubbundleFrames i := by
    cases i using Fin.cases with
    | zero => exact hL₀
    | succ i =>
      exact (hL'.hasLocalSubbundleFrames i).map (φ := fun x ↦ (φ x).toLinearMap) hφ
        fun x ↦ (φ x).injective
  pairwise_isOrtho x i j hij := by
    have h (i) : (L' i x).map (φ x).toLinearMap ⟂ L₀ x :=
      Submodule.isOrtho_iff_le.2 (LinearMap.map_le_range.trans (hrange x).le)
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact (h j).symm
    | succ i =>
      cases j using Fin.cases with
      | zero => exact h i
      | succ j =>
        exact (hL'.pairwise_isOrtho x fun hij' ↦ hij (congrArg Fin.succ hij')).map (φ x)
  iSup_eq_top x := by
    rw [TauCeti.iSup_fin_succ, ← (L₀ x).sup_orthogonal_of_hasOrthogonalProjection, ← hrange x,
      LinearMap.range_eq_map, ← hL'.iSup_eq_top x, Submodule.map_iSup]
    simp only [Fin.cons_zero, Fin.cons_succ]

/-- **Restricting to the complement of the first line.** If `L 0, …, L n` is an orthogonal splitting
of `E` into line subbundles, then `L 1, …, L n` is one of the orthogonal complement of `L 0`, for
the subspace topology on the total space of the complement. -/
theorem tail {L : Fin (n + 1) → Π x, Submodule 𝕜 (E x)} (hL : IsOrthogonalLineSplitting F L)
    (F' : Type*) :
    letI := subbundleTopology F (F' := F') fun x ↦ (L 0 x)ᗮ
    IsOrthogonalLineSplitting F' (E := fun x ↦ (L 0 x)ᗮ)
      fun i x ↦ (L i.succ x).comap (L 0 x)ᗮ.subtype := by
  let := subbundleTopology F (F' := F') fun x ↦ (L 0 x)ᗮ
  have hle (i : Fin n) (x : B) : L i.succ x ≤ (L 0 x)ᗮ :=
    (hL.pairwise_isOrtho x (Fin.succ_ne_zero i)).le
  refine ⟨fun i ↦ (hL.hasLocalSubbundleFrames i.succ).comap_subtype (hle i), fun x i j hij ↦ ?_,
    fun x ↦ Submodule.map_injective_of_injective (L 0 x)ᗮ.subtype_injective ?_⟩
  · refine Submodule.isOrtho_iff_inner_eq.2 fun u hu v hv ↦ ?_
    exact Submodule.isOrtho_iff_inner_eq.1
      (hL.pairwise_isOrtho x fun h ↦ hij (Fin.succ_injective n h)) u hu v hv
  · -- By modularity the other lines span the complement of `L 0`.
    have hsup : L 0 x ⊔ ⨆ i : Fin n, L i.succ x = ⊤ :=
      (TauCeti.iSup_fin_succ fun i ↦ L i x).symm.trans (hL.iSup_eq_top x)
    have hmod := sup_inf_assoc_of_le (L 0 x) (iSup_le fun i ↦ hle i x)
    rw [sup_comm, hsup, top_inf_eq, (L 0 x).inf_orthogonal_eq_bot, sup_bot_eq] at hmod
    have hinf (i : Fin n) : (L 0 x)ᗮ ⊓ L i.succ x = L i.succ x := inf_eq_right.2 (hle i x)
    simp only [Submodule.map_iSup, Submodule.map_comap_subtype, Submodule.map_subtype_top, hinf]
    exact hmod.symm

end IsOrthogonalLineSplitting

end TauCeti
