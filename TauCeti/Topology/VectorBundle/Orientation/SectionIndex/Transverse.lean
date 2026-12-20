/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Whitney.Pi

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
(`OpenPartialHomeomorph.exists_localHomologyMap_eq_localOrientation`), since it is an open
embedding of the source of `φ`. In the first case the local index is the sign of the determinant;
in the second it is the sign of the determinant for the opposite orientation `-oM` of `M`, whose
local index is the negative.

This is the form in which transversality enters an Euler number computed as a count of zeros: on
a compact manifold whose Euler class evaluates to the sum of the local indices
(`TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex`), a
section with a single zero, transverse in some chart, has Euler number `±1`.

## Main results

* `OpenPartialHomeomorph.exists_localHomologyMap_eq_localOrientation`: a centred chart carries
  every local orientation to the local orientation selected by some orientation of the model.
* `TauCeti.VectorBundleOrientation.isUnit_sectionIndex_of_hasFDerivAt`: the local index at a
  transverse zero is a unit of `ℤ`.
* `TauCeti.isUnit_evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass`: the product of
  the first Chern classes of complex lines with sections having a single common zero, transverse
  in some chart, takes the value `±1` on the fundamental class.
-/

public section

noncomputable section

open Bundle CategoryTheory Module Set

namespace TauCeti

section ChartCentring

variable {M F : Type} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ}

/-- **A centred chart carries local orientations to oriented ones.** Let `φ` be a chart of `M` with
values in a real vector space `F` of dimension `n + 1`, and `o` a local orientation of `M` at a
point `z` of its source. The centred chart `x ↦ φ x - φ z` on the source of `φ`, an open embedding
into `F`, carries `o`, read in the source through excision, to the local orientation of `F` at the
origin selected by some orientation `ω` of `F`. -/
theorem _root_.OpenPartialHomeomorph.exists_localHomologyMap_eq_localOrientation
    (φ : OpenPartialHomeomorph M F) {z : M} (hz : z ∈ φ.source)
    (o : LocalOrientation M z (n + 1)) (hF : finrank ℝ F = n + 1) :
    ∃ ω : Orientation ℝ F (Fin (n + 1)),
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
            C(φ.source, F)) (S := {⟨z, hz⟩}) (T := {0})
          (φ.preimage_sub_zero_subset hz) (n + 1)
          ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩
            (n + 1)).symm o).val =
        (ω.localOrientation hF).val := by
  set g : C(φ.source, F) :=
    ⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩
  -- The centred chart is an open embedding of the source of `φ` whose image contains `0`.
  have hg : Topology.IsOpenEmbedding g :=
    (Homeomorph.subRight (φ z)).isOpenEmbedding.comp φ.isOpenEmbedding_restrict
  have hpre : g ⁻¹' {0} = {⟨z, hz⟩} :=
    Subset.antisymm (φ.preimage_sub_zero_subset hz) (singleton_subset_iff.2 (sub_self (φ z)))
  have hrange : ({0} : Set F) ⊆ range g :=
    singleton_subset_iff.2 ⟨⟨z, hz⟩, sub_self (φ z)⟩
  have := isIso_localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hg hpre isClosed_singleton
    hrange (n + 1)
  -- So it carries a local orientation to a local orientation, which an orientation selects.
  obtain ⟨ω, hω⟩ := Orientation.localOrientation_surjective hF
    (⟨_, ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩
      (n + 1)).symm o).property.map
      (asIso (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hpre.subset (n + 1)))⟩ :
      LocalOrientation F (0 : F) (n + 1))
  exact ⟨ω, (congrArg Subtype.val hω).symm⟩

end ChartCentring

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

end VectorBundleOrientation

section LineSum

variable {M E' : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' M] {r : ℕ}
  {F : Fin (r + 1) → Type} [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℝ (F k)]
  [∀ k, NormedSpace ℂ (F k)] [∀ k, IsScalarTower ℝ ℂ (F k)] [∀ k, FiniteDimensional ℂ (F k)]
  {L : Fin (r + 1) → M → Type} [∀ k, TopologicalSpace (TotalSpace (F k) (L k))]
  [∀ k x, AddCommGroup (L k x)] [∀ k x, Module ℝ (L k x)] [∀ k x, Module ℂ (L k x)]
  [∀ k x, IsScalarTower ℝ ℂ (L k x)] [∀ k x, TopologicalSpace (L k x)]
  [∀ k, FiberBundle (F k) (L k)] [∀ k, VectorBundle ℂ (F k) (L k)]

/-- The underlying real vector bundle of the direct sum of the lines. -/
local instance : VectorBundle ℝ (∀ k, F k) (fun x ↦ ∀ k, L k x) :=
  VectorBundle.restrictScalars ℝ ℂ _ _

/-- **A product of first Chern classes with one transverse common zero.** Let `L₀, …, L_r` be
complex line bundles over a compact manifold `M` of dimension `2r + 2` with a homological
orientation, and `σ₀, …, σ_r` continuous sections vanishing simultaneously only at a point `z`.
Suppose that in a chart `φ` of `M`, with values in the sum of the model fibres, and trivializations
`eₖ` of the lines in their atlases at `z`, the map `y ↦ ((eₖ (σₖ (φ⁻¹ y))).2)ₖ` is differentiable at
`φ z` with derivative of nonzero determinant. Then the product `c₁(L₀) ⌣ ⋯ ⌣ c₁(L_r)` takes the
value `1` or `-1` on the fundamental class of `M`. -/
theorem isUnit_evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass
    (oM : HomologicalOrientation M E' (2 * r + 2)) (hE : finrank ℝ E' = 2 * r + 2)
    (hF : ∀ k, finrank ℂ (F k) = 1) {σ : ∀ k x, L k x}
    (hσ : ∀ k, Continuous fun x ↦ TotalSpace.mk' (F k) x (σ k x)) {z : M}
    (hZ : ∀ x, (∀ k, σ k x = 0) ↔ x = z) (e : ∀ k, Trivialization (F k) (π (F k) (L k)))
    [∀ k, MemTrivializationAtlas (e k)] (hze : ∀ k, z ∈ (e k).baseSet)
    (φ : OpenPartialHomeomorph M (∀ k, F k)) (hzφ : z ∈ φ.source)
    {A : (∀ k, F k) →L[ℝ] ∀ k, F k}
    (hA : HasFDerivAt (fun y k ↦ (e k ⟨φ.symm y, σ k (φ.symm y)⟩).2) A (φ z))
    (hdet : A.det ≠ 0) :
    IsUnit (oM.evalFundamentalClass hE (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
      ((TopCat.of M).degreeTwoCupMultilinear r fun k ↦ firstChernClass (F k) (L k))).down := by
  have h : finrank ℂ (∀ k, F k) = r + 1 := by simp [Module.finrank_pi_fintype, hF]
  have hR : finrank ℝ (∀ k, F k) = 2 * r + 2 := by
    rw [finrank_real_eq_two_mul_finrank_complex, h]
    ring
  -- The sections form one section of the direct sum, whose only zero is `z`.
  have hs : Continuous fun x ↦ TotalSpace.mk' (∀ k, F k) (E := fun x ↦ ∀ k, L k x) x
      (fun k ↦ σ k x) :=
    FiberBundle.Pi.continuous_iff.2 ⟨continuous_id, hσ⟩
  have hzero : {x | (fun k ↦ σ k x) = 0} = {z} :=
    Set.ext fun x ↦ (funext_iff.trans (hZ x))
  have hfin : {x | (fun k ↦ σ k x) = 0}.Finite := hzero ▸ Set.finite_singleton z
  set o := VectorBundleOrientation.reindex (finCongr (by rw [h]))
    (VectorBundleOrientation.complex (∀ k, F k) fun x ↦ ∀ k, L k x)
  -- The product of the first Chern classes is the Euler class of the direct sum, whose value on
  -- the fundamental class is the local index of the section at its only zero.
  rw [← complexEulerClass_pi_of_finrank_eq_one hF h, complexEulerClass_def,
    VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex o hR oM hs hE hfin]
  have hfs : hfin.toFinset = {z} := by
    ext x
    simp [funext_iff, hZ x]
  rw [hfs, Finset.sum_singleton]
  -- In the trivialization `(eₖ)ₖ` of the direct sum, the section reads as the given map.
  have (k : Fin (r + 1)) : (e k).IsLinear ℝ := Trivialization.isLinear_restrictScalars ℝ ℂ (e k)
  exact o.isUnit_sectionIndex_of_hasFDerivAt hR oM hs (Trivialization.pi e) φ
    ((Trivialization.mem_pi_baseSet e).2 hze) hzφ (funext fun k ↦ (hZ z).2 rfl k) hA hdet

end LineSum

end TauCeti
