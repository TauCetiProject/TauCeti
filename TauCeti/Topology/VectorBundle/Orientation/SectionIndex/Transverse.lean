/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree

/-!
# The local index at a transverse zero is `±1`

Let `s` be a continuous section of an oriented real vector bundle `E` of rank `n + 1` over a
manifold `M` of dimension `n + 1` with a homological orientation `oM`, and let `z` be a zero of
`s`. Suppose that in some chart `φ` of `M` with values in the model fibre `F` and some linear
trivialization `e` of `E` at `z`, the section read as `y ↦ (e (s (φ⁻¹ y))).2` is differentiable at
`φ z` with derivative of nonzero determinant. Then the local index of `s` at `z`
(`TauCeti.VectorBundleOrientation.sectionIndex`) is `1` or `-1`
(`TauCeti.VectorBundleOrientation.isUnit_sectionIndex_of_hasFDerivAt`).

Unlike `TauCeti.VectorBundleOrientation.sectionIndex_eq_sign_det_of_hasFDerivAt`, which computes
the sign, nothing is assumed here about how the chart and the trivialization compare with the
orientations. The trivialization reads the orientation of the fibres near `z` as one orientation
`ω` of `F` (`TauCeti.VectorBundleOrientation.exists_isolating_nhds_of_hasFDerivAt`), and the
centred chart `x ↦ φ x - φ z` carries the local orientation `oM z` to the local orientation of `F`
at the origin selected by `ω` or by `-ω`
(`OpenPartialHomeomorph.exists_localHomologyMap_eq_localOrientation`, in the library of local
orientations of vector spaces), since it is an open embedding of the source of `φ`. In the first
case the local index is the sign of the determinant; in the second it is the sign of the
determinant for the opposite orientation `-oM` of `M`, whose local index is the negative.

This is the form in which transversality enters an Euler number computed as a count of zeros: on
a compact manifold whose Euler class evaluates to the sum of the local indices
(`TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex`), a
section with a single zero, transverse in some chart, has Euler number `±1`
(`TauCeti.VectorBundleOrientation.isUnit_evalFundamentalClass_eulerClass_of_hasFDerivAt`).

## Main results

* `TauCeti.VectorBundleOrientation.isUnit_sectionIndex_of_hasFDerivAt`: the local index at a
  transverse zero is a unit of `ℤ`.
* `TauCeti.VectorBundleOrientation.isUnit_evalFundamentalClass_eulerClass_of_hasFDerivAt`: a
  section with a single zero, transverse in some chart, has Euler number `±1`.
-/

public section

noncomputable section

open Bundle CategoryTheory Module Set

namespace TauCeti

namespace VectorBundleOrientation

variable {M E' : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' M] {n : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : M → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
  (oM : HomologicalOrientation M E' (n + 1)) {s : ∀ x, E x}
  (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
  (e : Trivialization F (π F E)) [MemTrivializationAtlas e] [e.IsLinear ℝ]

/-- **The local index at a transverse zero is `±1`.** Let `e` be a linear trivialization of `E`
and `φ` a chart of `M` with values in the model fibre `F`, both at a zero `z` of `s`. If the
section, read in these coordinates as `y ↦ (e (s (φ⁻¹ y))).2`, is differentiable at `φ z` with
derivative `A` of nonzero determinant, then the local index of `s` at `z` is `1` or `-1`, whatever
the orientations of `M` and of `E`. -/
theorem isUnit_sectionIndex_of_hasFDerivAt (φ : OpenPartialHomeomorph M F) {z : M}
    (hze : z ∈ e.baseSet) (hzφ : z ∈ φ.source) (hz : s z = 0) {A : F →L[ℝ] F}
    (hA : HasFDerivAt (fun y ↦ (e (TotalSpace.mk' F (φ.symm y) (s (φ.symm y)))).2) A (φ z))
    (hdet : A.det ≠ 0) :
    IsUnit (o.sectionIndex hF oM hs z) := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  -- `A` is injective, hence antilipschitz, so `z` is an isolated zero.
  have hker : LinearMap.ker (A : F →ₗ[ℝ] F) = ⊥ := (LinearMap.isUnit_iff_ker_eq_bot _).1
    ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))
  obtain ⟨K, -, hK⟩ := (A : F →ₗ[ℝ] F).exists_antilipschitzWith hker
  obtain ⟨U, hUo, hzU, hUz, hUe, hUφ, ho⟩ :=
    o.exists_isolating_nhds_of_hasFDerivAt hF e φ hze hzφ hz hA ⟨K, hK⟩
  have hsign : IsUnit ((SignType.sign A.det : SignType) : ℤ) := by
    rcases hdet.lt_or_gt with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]
  -- The centred chart carries `oM z` to the local orientation selected by `ω` or by `-ω`, where
  -- `ω` is the orientation that `e` reads on the fibres near `z`.
  set ω := e.mapOrientation (Fin (n + 1)) hze (o z)
  obtain ⟨ω', hω'⟩ := φ.exists_localHomologyMap_eq_localOrientation hzφ (oM z) hF
  rcases ω'.eq_or_eq_neg ω (by rw [Nat.card_fin, hF]) with rfl | rfl
  · rw [o.sectionIndex_eq_sign_det_of_hasFDerivAt hF oM hs e φ hUo hzU hUz hz hUe hUφ ho hω' hA
      hdet]
    exact hsign
  · -- For the opposite orientation of `M` the chart is compatible with `ω`.
    have hω'' := φ.localHomologyMap_localOrientationEquiv_symm_neg hzφ (oM z) (-ω) hF hω'
    rw [Orientation.localOrientation_neg, Orientation.localOrientation_neg,
      LocalOrientation.coe_neg, LocalOrientation.coe_neg, neg_neg,
      ← HomologicalOrientation.neg_apply] at hω''
    have h := o.sectionIndex_eq_sign_det_of_hasFDerivAt hF (-oM) hs e φ hUo hzU hUz hz hUe hUφ ho
      hω'' hA hdet
    rw [sectionIndex_neg_manifold] at h
    rw [← neg_neg (o.sectionIndex hF oM hs z), h]
    exact hsign.neg

include hs in
/-- **A section with one transverse zero has Euler number `±1`.** Let `M` be a compact manifold of
dimension `n + 1` with a homological orientation, and `s` a continuous section whose only zero is
`z`. If, in a chart `φ` of `M` with values in the model fibre `F` and a linear trivialization `e` of
`E` at `z`, the section read as `y ↦ (e (s (φ⁻¹ y))).2` is differentiable at `φ z` with derivative
of nonzero determinant, then the Euler class of `E` takes the value `1` or `-1` on the fundamental
class of `M`. -/
theorem isUnit_evalFundamentalClass_eulerClass_of_hasFDerivAt [CompactSpace M]
    (hE : finrank ℝ E' = n + 1) {z : M} (hZ : ∀ x, s x = 0 ↔ x = z)
    (φ : OpenPartialHomeomorph M F) (hze : z ∈ e.baseSet) (hzφ : z ∈ φ.source) {A : F →L[ℝ] F}
    (hA : HasFDerivAt (fun y ↦ (e (TotalSpace.mk' F (φ.symm y) (s (φ.symm y)))).2) A (φ z))
    (hdet : A.det ≠ 0) :
    IsUnit (oM.evalFundamentalClass hE (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
      (o.eulerClass hF)).down := by
  have hzero : {x | s x = 0} = {z} := Set.ext hZ
  have hfin : {x | s x = 0}.Finite := hzero ▸ Set.finite_singleton z
  -- The Euler number is the local index of the section at its only zero.
  rw [o.evalFundamentalClass_eulerClass_eq_sum_sectionIndex hF oM hs hE hfin,
    show hfin.toFinset = {z} by simp [hzero], Finset.sum_singleton]
  exact o.isUnit_sectionIndex_of_hasFDerivAt hF oM hs e φ hze hzφ ((hZ z).2 rfl) hA hdet

end VectorBundleOrientation

end TauCeti
