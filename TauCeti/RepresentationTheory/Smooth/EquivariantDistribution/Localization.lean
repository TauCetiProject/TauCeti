/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants.CharTwist
public import TauCeti.RepresentationTheory.Smooth.CompactSupport

/-!
# Localization of equivariant distributions along an invariant map

Let a group `H` act on a space `X` by homeomorphisms, and let `χ : H →* kˣ` be a character. A
distribution `T` on `X`, that is, a linear form on the compactly supported locally constant
functions, is *`χ`-equivariant* if `T (h • f) = χ h • T f` for all `h` and `f`. The equivariant
distributions are the linear forms which vanish on the span of the functions `h • f - χ h • f`, here
called `TauCeti.eigendistributionKer X χ`. A statement about all equivariant distributions is thus a
statement about this subspace, in which no distribution appears.

Let `q : X → Y` be a continuous `H`-invariant map to a zero-dimensional Hausdorff space. The main
result says that membership of `f` in this subspace may be checked one fibre of `q` at a time. In
terms of distributions, it reduces questions on `X` to questions on the fibres.

## Main definitions

* `TauCeti.eigendistributionKer`: the span of the functions `h • f - χ h • f`.

## Main results

* `TauCeti.eigendistributionKer_le_ker_iff`: a linear map vanishes on this subspace if and only if
  it is `χ`-equivariant.
* `TauCeti.smulLocallyConstant_mem_eigendistributionKer`: this subspace is stable under
  multiplication by invariant locally constant functions.
* `TauCeti.mem_eigendistributionKer_of_forall_fiber`: a test function which agrees on each fibre of
  `q` with some element of the subspace belongs to it.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n,F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys 31 (1976), no. 3, 1–68, §§1 and 6.
-/

public section

open Function LocallyConstant Representation Set TopologicalSpace

namespace TauCeti

variable {k H X : Type*} [CommRing k] [Group H] [TopologicalSpace X] [MulAction H X]
  [ContinuousConstSMul H X]

variable (X) in
/-- The subspace of the test functions on `X` spanned by the functions `h • f - χ h • f`. A linear
map `T` on the test functions vanishes on it if and only if `T (h • f) = χ h • T f` for all `h` and
`f`; see `TauCeti.eigendistributionKer_le_ker_iff`. -/
abbrev eigendistributionKer (χ : H →* kˣ) : Submodule k (compactlySupported k X k) :=
  Coinvariants.ker (charTwist χ⁻¹ (compactlySupportedRep k H X k))

variable {χ : H →* kˣ}

variable (χ) in
/-- The functions `h • f - χ h • f` lie in the eigendistribution kernel. -/
theorem apply_sub_smul_mem_eigendistributionKer (h : H) (f : compactlySupported k X k) :
    compactlySupportedRep k H X k h f - (χ h : k) • f ∈ eigendistributionKer X χ :=
  apply_sub_smul_mem_coinvariantsKer_charTwist_inv h f

/-- A linear map `T` on the test functions vanishes on the eigendistribution kernel if and only if
it is `χ`-equivariant, that is, `T (h • f) = χ h • T f` for all `h` and `f`. -/
theorem eigendistributionKer_le_ker_iff {M : Type*} [AddCommGroup M] [Module k M]
    {T : compactlySupported k X k →ₗ[k] M} :
    eigendistributionKer X χ ≤ LinearMap.ker T ↔
      ∀ h f, T (compactlySupportedRep k H X k h f) = χ h • T f := by
  simp [coinvariantsKer_charTwist_inv_le_iff, sub_eq_zero, Units.smul_def]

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
  exact coinvariantsKer_map_le _ (ρ' := charTwist χ⁻¹ (compactlySupportedRep k H X k)) id m
    (fun h f ↦ compactlySupported.ext fun x ↦ by simp [m, hw]) ⟨f, hf, rfl⟩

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

end TauCeti
