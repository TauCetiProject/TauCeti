/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactSupport.OpenClosed
public import TauCeti.RepresentationTheory.Smooth.EquivariantDistribution.Basic

/-!
# Localization of equivariant distributions along an invariant map

Let a group `H` act on a space `X` by homeomorphisms, and let `χ : H →* kˣ` be a character. The
`χ`-equivariant distributions on `X` are the linear forms which vanish on the subspace
`TauCeti.eigendistributionKer X χ` of the test functions.

Let `q : X → Y` be a continuous `H`-invariant map to a zero-dimensional Hausdorff space. The main
result says that membership of `f` in this subspace may be checked one fibre of `q` at a time. In
terms of distributions, it reduces questions on `X` to questions on the fibres.

## Main results

* `TauCeti.smulLocallyConstant_mem_eigendistributionKer`: this subspace is stable under
  multiplication by invariant locally constant functions.
* `TauCeti.mem_eigendistributionKer_of_forall_fiber`: a test function which agrees on each fibre of
  `q` with some element of the subspace belongs to it.
* `TauCeti.mem_eigendistributionKer_of_forall_restrict`: if `X` is an l-space, then a test function
  belongs to the subspace as soon as its restriction to each fibre of `q` belongs to the
  corresponding subspace of the fibre.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n,F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys 31 (1976), no. 3, 1–68, §§1 and 6.
-/

public section

open Function LocallyConstant Representation Set TopologicalSpace

namespace TauCeti

variable {k H X : Type*} [CommRing k] [Group H] [TopologicalSpace X] [MulAction H X]
  [ContinuousConstSMul H X] {χ : H →* kˣ}

/-- The eigendistribution kernel is stable under multiplication by `H`-invariant locally constant
functions. -/
theorem smulLocallyConstant_mem_eigendistributionKer {w : LocallyConstant X k}
    (hw : ∀ (h : H) x, w (h • x) = w x) {f : compactlySupported k X k}
    (hf : f ∈ eigendistributionKer X χ) :
    compactlySupported.smulLocallyConstant f w ∈ eigendistributionKer X χ := by
  let m : compactlySupported k X k →ₗ[k] compactlySupported k X k :=
    { toFun f := compactlySupported.smulLocallyConstant f w
      map_add' f g := compactlySupported.ext fun x ↦ by simp [add_mul]
      map_smul' c f := compactlySupported.ext fun x ↦ by simp [mul_assoc] }
  exact map_mem_eigendistributionKer (L := m) (θ := id)
    (fun h f ↦ compactlySupported.ext fun x ↦ by simp [m, hw]) (fun _ ↦ rfl) hf

/-- **Localization along an invariant map.** Let `q : X → Y` be a continuous `H`-invariant map to a
zero-dimensional Hausdorff space. If a test function `f` agrees on each fibre of `q` with an element
of the eigendistribution kernel, then it belongs to that kernel. -/
theorem mem_eigendistributionKer_of_forall_fiber {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ZeroDimensionalSpace Y] {q : X → Y} (hq : Continuous q) (hqH : ∀ (h : H) x, q (h • x) = q x)
    {f : compactlySupported k X k}
    (hf : ∀ y, ∃ d ∈ eigendistributionKer X χ, ∀ x, q x = y → f.val x = d.val x) :
    f ∈ eigendistributionKer X χ := by
  classical
  -- `c V` is the characteristic function of `q⁻¹(V)`, for a clopen subset `V` of `Y`.
  let c (V : Clopens Y) : LocallyConstant X k :=
    LocallyConstant.charFn k (V.isClopen.preimage hq)
  have hc (V : Clopens Y) (x : X) : c V x = if q x ∈ (V : Set Y) then 1 else 0 := by
    simp [c, LocallyConstant.charFn, Set.indicator_apply]
  have hcH (V : Clopens Y) (h : H) (x : X) : c V (h • x) = c V x := by rw [hc, hc, hqH]
  have key : ∃ V : Clopens Y, q '' tsupport f.val ⊆ V ∧
      compactlySupported.smulLocallyConstant f (c V) ∈ eigendistributionKer X χ := by
    refine ((mem_compactlySupported.1 f.property).isCompact.image hq).induction_on
      (p := fun s ↦ ∃ V : Clopens Y, s ⊆ V ∧
        compactlySupported.smulLocallyConstant f (c V) ∈ eigendistributionKer X χ) ?_ ?_ ?_ ?_
    · refine ⟨⊥, empty_subset _, ?_⟩
      convert Submodule.zero_mem _
      exact compactlySupported.ext fun x ↦ by simp [hc]
    · exact fun s t hst ⟨V, hV, hVf⟩ ↦ ⟨V, hst.trans hV, hVf⟩
    · rintro s t ⟨V, hV, hVf⟩ ⟨W, hW, hWf⟩
      refine ⟨V ⊔ W, union_subset_union hV hW, ?_⟩
      convert sub_mem (add_mem hVf hWf) (smulLocallyConstant_mem_eigendistributionKer (hcH V) hWf)
      refine compactlySupported.ext fun x ↦ ?_
      by_cases h₁ : q x ∈ (V : Set Y) <;> by_cases h₂ : q x ∈ (W : Set Y) <;> simp [hc, h₁, h₂]
    · rintro y -
      obtain ⟨d, hd, hfd⟩ := hf y
      have hC : IsClosed (q '' tsupport (f - d).val) :=
        ((mem_compactlySupported.1 (f - d).property).isCompact.image hq).isClosed
      have hy : y ∉ q '' tsupport (f - d).val := by
        rintro ⟨x, hx, rfl⟩
        rw [tsupport_eq_support, mem_support] at hx
        exact hx (by simp [hfd x rfl])
      obtain ⟨V, ⟨hV, hyV⟩, hVC⟩ := (nhds_basis_isClopen y).mem_iff.1 (hC.isOpen_compl.mem_nhds hy)
      refine ⟨V, mem_nhdsWithin_of_mem_nhds (hV.isOpen.mem_nhds hyV), ⟨V, hV⟩, subset_rfl, ?_⟩
      convert smulLocallyConstant_mem_eigendistributionKer (hcH ⟨V, hV⟩) hd using 1
      refine compactlySupported.ext fun x ↦ ?_
      by_cases hx : q x ∈ V
      · have : x ∉ tsupport (f - d).val := fun h ↦ hVC hx ⟨x, h, rfl⟩
        have := image_eq_zero_of_notMem_tsupport this
        simpa [hc, hx, sub_eq_zero] using this
      · simp [hc, hx]
  obtain ⟨V, hV, hVf⟩ := key
  convert hVf
  refine compactlySupported.ext fun x ↦ ?_
  by_cases hx : x ∈ tsupport f.val
  · have : q x ∈ (V : Set Y) := hV ⟨x, hx, rfl⟩
    simp [hc, this]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Localization along an invariant map**, on the fibres. Let `q : X → Y` be a continuous
`H`-invariant map from an l-space to a zero-dimensional Hausdorff space. If the restriction of a
test function `f` to each fibre `F` of `q` lies in the eigendistribution kernel of `F`, then `f`
lies in that of `X`. The fibres are given as the `H`-stable subsets `F` with `x ∈ F ↔ q x = y`. -/
theorem mem_eigendistributionKer_of_forall_restrict [T2Space X] [WeaklyLocallyCompactSpace X]
    [TotallyDisconnectedSpace X] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ZeroDimensionalSpace Y] {q : X → Y} (hq : Continuous q) (hqH : ∀ (h : H) x, q (h • x) = q x)
    {f : compactlySupported k X k}
    (hf : ∀ (y : Y) (F : SubMulAction H X) (hF : IsClosed (F : Set X)), (∀ x, x ∈ F ↔ q x = y) →
      compactlySupportedRestrict F hF f ∈ eigendistributionKer F χ) :
    f ∈ eigendistributionKer X χ := by
  refine mem_eigendistributionKer_of_forall_fiber hq hqH fun y ↦ ?_
  let F : SubMulAction H X := ⟨q ⁻¹' {y}, fun h x hx ↦ (hqH h x).trans hx⟩
  have hF : IsClosed (F : Set X) := isClosed_singleton.preimage hq
  obtain ⟨d, hd, h⟩ := (map_coinvariantsKer_charTwist_inv_eq_eigendistributionKer
    (compactlySupportedRestrict_surjective F hF)).ge (hf y F hF fun x ↦ Iff.rfl)
  refine ⟨d, eigendistributionKer_def X χ ▸ hd, fun x hx ↦ ?_⟩
  simpa [compactlySupported.restrict_apply hF] using
    congrArg (fun g ↦ g.val (⟨x, hx⟩ : F)) h.symm

end TauCeti
