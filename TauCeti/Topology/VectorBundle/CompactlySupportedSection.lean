/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.VectorBundle.Basic
public import TauCeti.Topology.VectorBundle.Section
public import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.ContinuousMap.CompactlySupported
import TauCeti.Topology.VectorBundle.OrthonormalTrivialization

/-!
# Compactly supported continuous sections of a vector bundle

The compactly supported continuous sections of a real vector bundle `E` with normed fibres form a
submodule `TauCeti.compactlySupportedSections F E` of all sections: the sections `X` with
`x ↦ (x, X x)` continuous into the total space and with fibre norm `x ↦ ‖X x‖` of compact support.
It is stable under multiplication by continuous functions
(`TauCeti.smul_mem_compactlySupportedSections`).

Locally, such sections are compactly supported continuous maps into the model fibre. For a linear
trivialization `e` and a map `ι : Ω → B` into its base set, `Bundle.Trivialization.localSection`
is the section with coordinates `f : Ω → F` in `e` read through `ι`, extended by zero off the range
of `ι`, and `Bundle.Trivialization.localCoord` reads the coordinates of a section through `ι`. When
`ι` is an open embedding into a Hausdorff base, the two are mutually inverse between `C_c(Ω, F)`
and the compactly supported continuous sections supported in the range of `ι`
(`Bundle.Trivialization.localSectionₗ`, `Bundle.Trivialization.localCoordCompactlySupported`); when
the fibre maps of `e` are isometries, they preserve norms.
-/

public section

noncomputable section

open Bundle Set Function Topology
open scoped CompactlySupported

namespace TauCeti

section Sections

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Multiplying a continuous section with compactly supported fibre norm by a continuous function
gives a continuous section with compactly supported fibre norm. -/
private theorem continuous_smul_and_hasCompactSupport {c : B → ℝ} (hc : Continuous c)
    {X : ∀ x, E x}
    (hX : Continuous (fun x ↦ TotalSpace.mk' F x (X x)) ∧ HasCompactSupport fun x ↦ ‖X x‖) :
    Continuous (fun x ↦ TotalSpace.mk' F x (c x • X x)) ∧
      HasCompactSupport fun x ↦ ‖c x • X x‖ :=
  ⟨continuous_iff_continuousAt.2 fun x ↦ hc.continuousAt.smul_section hX.1.continuousAt,
    hX.2.mono fun x hx ↦ by
    simp only [mem_support, ne_eq, norm_smul, mul_eq_zero, not_or] at hx ⊢
    exact hx.2⟩

variable (F E) in
/-- The compactly supported continuous sections of a real vector bundle `E` with normed fibres:
the sections `X` with `x ↦ (x, X x)` continuous into the total space and with fibre norm
`x ↦ ‖X x‖` of compact support. -/
def compactlySupportedSections : Submodule ℝ (∀ x, E x) where
  carrier := {X | Continuous (fun x ↦ TotalSpace.mk' F x (X x)) ∧
    HasCompactSupport fun x ↦ ‖X x‖}
  add_mem' {X Y} hX hY := by
    refine ⟨hX.1.add_section ℝ hY.1, (hX.2.add hY.2).mono' fun x hx ↦ subset_tsupport _ ?_⟩
    intro h
    simp only [Pi.add_apply] at h
    rw [add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _), norm_eq_zero,
      norm_eq_zero] at h
    exact hx (by simp [h.1, h.2])
  zero_mem' := ⟨Trivialization.continuous_zeroSection ℝ (F := F) (E := E), by
    simp [HasCompactSupport]⟩
  smul_mem' c _ hX := continuous_smul_and_hasCompactSupport continuous_const hX

/-- A section is compactly supported and continuous when `x ↦ (x, X x)` is continuous into the
total space and its fibre norm has compact support. -/
@[simp]
theorem mem_compactlySupportedSections_iff {X : ∀ x, E x} :
    X ∈ compactlySupportedSections F E ↔
      Continuous (fun x ↦ TotalSpace.mk' F x (X x)) ∧ HasCompactSupport fun x ↦ ‖X x‖ :=
  Iff.rfl

/-- A compactly supported continuous section is continuous into the total space. -/
theorem continuous_of_mem_compactlySupportedSections {X : ∀ x, E x}
    (hX : X ∈ compactlySupportedSections F E) : Continuous fun x ↦ TotalSpace.mk' F x (X x) :=
  hX.1

/-- The fibre norm of a compactly supported continuous section has compact support. -/
theorem hasCompactSupport_of_mem_compactlySupportedSections {X : ∀ x, E x}
    (hX : X ∈ compactlySupportedSections F E) : HasCompactSupport fun x ↦ ‖X x‖ :=
  hX.2

/-- The product of a compactly supported continuous section by a continuous function is a
compactly supported continuous section. -/
theorem smul_mem_compactlySupportedSections {c : B → ℝ} (hc : Continuous c) {X : ∀ x, E x}
    (hX : X ∈ compactlySupportedSections F E) :
    (fun x ↦ c x • X x) ∈ compactlySupportedSections F E :=
  continuous_smul_and_hasCompactSupport hc hX

omit [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The closed support of the fibre norm of `c • X` lies in the closed support of `c`. -/
theorem tsupport_norm_smul_subset_left (c : B → ℝ) (X : ∀ x, E x) :
    tsupport (fun x ↦ ‖c x • X x‖) ⊆ tsupport c :=
  closure_mono fun x hx ↦ by
    simp only [mem_support, ne_eq, norm_smul, mul_eq_zero, not_or, norm_eq_zero] at hx ⊢
    exact hx.1

end Sections

/-- A section vanishes off the closed support of its fibre norm. -/
theorem eq_zero_of_notMem_tsupport_norm {B : Type*} [TopologicalSpace B] {E : B → Type*}
    [∀ x, NormedAddCommGroup (E x)] {X : ∀ x, E x} {x : B}
    (hx : x ∉ tsupport fun x ↦ ‖X x‖) : X x = 0 :=
  norm_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun x ↦ ‖X x‖) hx)

end TauCeti

namespace Bundle.Trivialization

open TauCeti

variable {Ω B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E]
  (e : Trivialization F (π F E)) [e.IsLinear ℝ] {ι : Ω → B}

variable (ι) in
/-- The section of `E` with coordinates `f` in the trivialization `e`, read through `ι`: its value
at `ι y` is `e.symm (ι y) (f y)`, and it vanishes off the range of `ι`. -/
def localSection (f : Ω → F) : ∀ x, E x :=
  e.sectionFromCoordinates (𝕜 := ℝ) (extend ι f 0)

/-- The local section is the section with coordinates `f` extended by zero along `ι`. -/
theorem localSection_def (f : Ω → F) :
    e.localSection ι f = e.sectionFromCoordinates (𝕜 := ℝ) (extend ι f 0) :=
  (rfl)

/-- At a point `ι y`, the local section is `e.symm (ι y) (f y)`. -/
theorem localSection_apply (hι : Injective ι) (hιe : range ι ⊆ e.baseSet) (f : Ω → F) (y : Ω) :
    e.localSection ι f (ι y) = e.symm (ι y) (f y) := by
  simp [localSection, hι.extend_apply, e.symmL_apply (hιe (mem_range_self y))]

/-- The local section vanishes off the range of `ι`. -/
theorem localSection_of_notMem (f : Ω → F) {x : B} (hx : x ∉ range ι) :
    e.localSection ι f x = 0 := by
  rw [localSection, sectionFromCoordinates_apply, extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx ⟨y, hy⟩,
    Pi.zero_apply, map_zero]

/-- The local section is additive in its coordinates. -/
theorem localSection_add (f g : Ω → F) :
    e.localSection ι (f + g) = e.localSection ι f + e.localSection ι g := by
  have h : extend ι (f + g) 0 = extend ι f 0 + extend ι g 0 := by rw [← extend_add, add_zero]
  ext x
  simp only [localSection, sectionFromCoordinates_apply, h, Pi.add_apply, map_add]

/-- The local section is homogeneous in its coordinates. -/
theorem localSection_smul (c : ℝ) (f : Ω → F) :
    e.localSection ι (c • f) = c • e.localSection ι f := by
  have h : extend ι (c • f) 0 = c • extend ι f 0 := by rw [← extend_smul, smul_zero]
  ext x
  simp only [localSection, sectionFromCoordinates_apply, h, Pi.smul_apply, map_smul]

/-- For an isometric trivialization, the fibre norm of the local section is the norm of its
coordinates extended by zero. -/
theorem norm_localSection (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    (hιe : range ι ⊆ e.baseSet) (f : Ω → F) (x : B) :
    ‖e.localSection ι f x‖ = ‖extend ι f 0 x‖ := by
  by_cases hx : x ∈ range ι
  · rw [localSection, sectionFromCoordinates_apply, e.symmL_apply (hιe hx),
      e.norm_symm_apply he (hιe hx)]
  · rw [localSection_of_notMem e f hx, extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx ⟨y, hy⟩]
    simp

/-- For an isometric trivialization, a bound on the norms of the coordinates bounds the fibre norm
of the local section. -/
theorem norm_localSection_le (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    (hι : Injective ι) (hιe : range ι ⊆ e.baseSet) {f : Ω → F} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ y, ‖f y‖ ≤ C) (x : B) : ‖e.localSection ι f x‖ ≤ C := by
  rw [norm_localSection e he hιe]
  by_cases hx : ∃ y, ι y = x
  · obtain ⟨y, rfl⟩ := hx
    rw [hι.extend_apply]
    exact hf y
  · simpa [extend_apply' _ _ _ hx] using hC

variable [TopologicalSpace Ω] [T2Space B]

/-- The closed support of the fibre norm of the local section lies in the image of the closed
support of its coordinates. -/
theorem tsupport_norm_localSection_subset
    (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖) (hι : Continuous ι)
    (hιe : range ι ⊆ e.baseSet) {f : Ω → F} (hfs : HasCompactSupport f) :
    tsupport (fun x ↦ ‖e.localSection ι f x‖) ⊆ ι '' tsupport f := by
  rw [show (fun x ↦ ‖e.localSection ι f x‖) = norm ∘ extend ι f 0 from
    funext (norm_localSection e he hιe f), tsupport, support_comp_eq norm fun {_} ↦ norm_eq_zero]
  exact hfs.tsupport_extend_zero_subset hι

variable [VectorBundle ℝ F E]

/-- The local section with continuous, compactly supported coordinates is continuous. -/
theorem continuous_localSection (hι : IsOpenEmbedding ι) (hιe : range ι ⊆ e.baseSet)
    (f : C_c(Ω, F)) : Continuous fun x ↦ TotalSpace.mk' F x (e.localSection ι f x) := by
  have hg : Continuous (extend ι f 0) := by
    rw [← CompactlySupportedContinuousMap.coe_extendZero hι]
    exact (f.extendZero hι).continuous
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x ∈ e.baseSet
  · rw [e.continuousAt_section_iff hx]
    refine hg.continuousAt.congr ?_
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    simp [localSection, e.symmL_apply hy, e.apply_mk_symm hy]
  · have hx' : x ∉ tsupport (extend ι f 0) := fun h ↦ hx (hιe
      (image_subset_range _ _ (f.hasCompactSupport.tsupport_extend_zero_subset hι.continuous h)))
    refine (Trivialization.continuousAt_zeroSection ℝ (F := F) (E := E) x).congr ?_
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx'] with y hy
    simp [zeroSection, localSection, image_eq_zero_of_notMem_tsupport hy]

variable (ι) in
/-- The local section of a compactly supported continuous coordinate field, for an isometric
trivialization and an open embedding into its base set, as a linear map into the compactly
supported continuous sections. -/
def localSectionₗ (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    (hι : IsOpenEmbedding ι) (hιe : range ι ⊆ e.baseSet) :
    C_c(Ω, F) →ₗ[ℝ] compactlySupportedSections F E where
  toFun f := ⟨e.localSection ι f, continuous_localSection e hι hιe f, by
    simpa only [norm_localSection e he hιe] using
      (f.hasCompactSupport.extend_zero hι.continuous).norm⟩
  map_add' f g := Subtype.ext (localSection_add e f g)
  map_smul' c f := Subtype.ext (localSection_smul e c f)

/-- The linear map `localSectionₗ` sends a coordinate field to its local section. -/
@[simp]
theorem coe_localSectionₗ_apply (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    (hι : IsOpenEmbedding ι) (hιe : range ι ⊆ e.baseSet) (f : C_c(Ω, F)) :
    (e.localSectionₗ ι he hι hιe f : ∀ x, E x) = e.localSection ι f :=
  (rfl)

end Bundle.Trivialization

namespace Bundle.Trivialization

open TauCeti

variable {Ω B F : Type*} [TopologicalSpace Ω] [TopologicalSpace B] [TopologicalSpace F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] (e : Trivialization F (π F E)) {ι : Ω → B}

variable (ι) in
/-- The coordinates in the trivialization `e` of a section, read through `ι`. -/
def localCoord (X : ∀ x, E x) : Ω → F :=
  fun y ↦ (e ⟨ι y, X (ι y)⟩).2

omit [TopologicalSpace Ω] in
/-- The coordinates of a section read through `ι` are its coordinates in `e` at the points of the
range of `ι`. -/
theorem localCoord_apply (X : ∀ x, E x) (y : Ω) : e.localCoord ι X y = (e ⟨ι y, X (ι y)⟩).2 :=
  (rfl)

/-- The coordinates of a continuous section are continuous. -/
theorem continuous_localCoord (hι : Continuous ι) (hιe : range ι ⊆ e.baseSet) {X : ∀ x, E x}
    (hX : Continuous fun x ↦ TotalSpace.mk' F x (X x)) : Continuous (e.localCoord ι X) :=
  continuous_snd.comp (e.continuousOn.comp_continuous (hX.comp hι) fun y ↦
    e.mem_source.2 (hιe ⟨y, rfl⟩))

end Bundle.Trivialization

namespace Bundle.Trivialization

open TauCeti

variable {Ω B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  (e : Trivialization F (π F E)) {ι : Ω → B}

/-- For an isometric trivialization, the coordinates of a section have the norm of the section. -/
theorem norm_localCoord (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    (hιe : range ι ⊆ e.baseSet) (X : ∀ x, E x) (y : Ω) :
    ‖e.localCoord ι X y‖ = ‖X (ι y)‖ :=
  he _ (hιe ⟨y, rfl⟩) _

variable [TopologicalSpace Ω]

/-- The closed support of the coordinates of a section lies over the closed support of its fibre
norm. -/
theorem tsupport_localCoord_subset (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    (hι : Continuous ι) (hιe : range ι ⊆ e.baseSet) (X : ∀ x, E x) :
    tsupport (e.localCoord ι X) ⊆ ι ⁻¹' tsupport fun x ↦ ‖X x‖ :=
  closure_minimal (fun y hy ↦ subset_tsupport _ (by
    simpa [mem_support, ← norm_localCoord e he hιe X y] using hy))
    ((isClosed_tsupport _).preimage hι)

/-- The coordinates of a section with compact support in the range of `ι` have compact
support. -/
theorem hasCompactSupport_localCoord (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    (hι : IsOpenEmbedding ι) (hιe : range ι ⊆ e.baseSet) {X : ∀ x, E x}
    (hX : HasCompactSupport fun x ↦ ‖X x‖) (hXι : tsupport (fun x ↦ ‖X x‖) ⊆ range ι) :
    HasCompactSupport (e.localCoord ι X) :=
  IsCompact.of_isClosed_subset (hι.isInducing.isCompact_preimage' hX hXι) (isClosed_tsupport _)
    (tsupport_localCoord_subset e he hι.continuous hιe X)

variable [NormedSpace ℝ F] [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [e.IsLinear ℝ]

omit [TopologicalSpace Ω] in
/-- A section supported in the range of `ι` is the local section of its coordinates. -/
theorem localSection_localCoord (hι : Injective ι) (hιe : range ι ⊆ e.baseSet)
    {X : ∀ x, E x} (hXι : tsupport (fun x ↦ ‖X x‖) ⊆ range ι) :
    e.localSection ι (e.localCoord ι X) = X := by
  ext x
  by_cases hx : x ∈ range ι
  · obtain ⟨y, rfl⟩ := hx
    rw [localSection_apply e hι hιe, localCoord, e.symm_apply_apply_mk (hιe ⟨y, rfl⟩)]
  · rw [localSection_of_notMem e _ hx, eq_zero_of_notMem_tsupport_norm fun h ↦ hx (hXι h)]

omit [TopologicalSpace Ω] in
/-- The coordinates of a local section are its coordinate function. -/
theorem localCoord_localSection (hι : Injective ι) (hιe : range ι ⊆ e.baseSet) (f : Ω → F) :
    e.localCoord ι (e.localSection ι f) = f := by
  ext y
  rw [localCoord, localSection_apply e hι hιe, e.apply_mk_symm (hιe ⟨y, rfl⟩)]

end Bundle.Trivialization

namespace Bundle.Trivialization

open TauCeti

variable {Ω B F : Type*} [TopologicalSpace Ω] [TopologicalSpace B] [T2Space B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] (e : Trivialization F (π F E)) [e.IsLinear ℝ] {ι : Ω → B}

variable (ι) in
/-- The coordinates in an isometric trivialization `e`, read through an open embedding `ι` into its
base set, of a compactly supported continuous section supported in the range of `ι`, as a compactly
supported continuous map. -/
def localCoordCompactlySupported (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    (hι : IsOpenEmbedding ι) (hιe : range ι ⊆ e.baseSet) (X : compactlySupportedSections F E)
    (hX : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ range ι) : C_c(Ω, F) where
  toFun := e.localCoord ι X
  continuous_toFun := e.continuous_localCoord hι.continuous hιe
    (continuous_of_mem_compactlySupportedSections X.property)
  hasCompactSupport' := e.hasCompactSupport_localCoord he hι hιe
    (hasCompactSupport_of_mem_compactlySupportedSections X.property) hX

omit [T2Space B] [e.IsLinear ℝ] in
/-- The compactly supported coordinates of a section are its coordinates `localCoord`. -/
@[simp]
theorem coe_localCoordCompactlySupported (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    (hι : IsOpenEmbedding ι) (hιe : range ι ⊆ e.baseSet) (X : compactlySupportedSections F E)
    (hX : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ range ι) :
    ⇑(e.localCoordCompactlySupported ι he hι hιe X hX) = e.localCoord ι X :=
  (rfl)

/-- A compactly supported continuous section supported in the range of `ι` is the local section of
its compactly supported coordinates. -/
theorem localSectionₗ_localCoordCompactlySupported
    (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖) (hι : IsOpenEmbedding ι)
    (hιe : range ι ⊆ e.baseSet) (X : compactlySupportedSections F E)
    (hX : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ range ι) :
    e.localSectionₗ ι he hι hιe (e.localCoordCompactlySupported ι he hι hιe X hX) = X :=
  Subtype.ext (by rw [coe_localSectionₗ_apply, coe_localCoordCompactlySupported,
    localSection_localCoord e hι.injective hιe hX])

end Bundle.Trivialization
