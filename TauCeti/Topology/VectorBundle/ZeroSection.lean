/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.FiberBundle.LocallyCompact

/-!
# The zero section and the zeros of a section

The zero section `Bundle.zeroSection F E : B → TotalSpace F E` of a bundle whose fibres have a
zero is injective (`Bundle.zeroSection_injective`). The image of a section `s` meets the image of
the zero section exactly over the zeros of `s` (`Bundle.range_mk_inter_range_zeroSection`): two
sections of a bundle meet only over the points where they agree. No topology or linear structure
is used for these.

The nonzero vectors form the complement of the zero section (`TauCeti.zeroSectionCompl`,
`TauCeti.zeroSectionCompl_eq_compl_range`). In a topological vector bundle over any nontrivially
normed field they form an open set (`TauCeti.isOpen_zeroSectionCompl`), so a continuous section is
nonzero on an open set (`Continuous.isOpen_setOf_ne_zero`), a section continuous at a point and
nonzero there stays nonzero nearby (`ContinuousAt.eventually_section_ne_zero`), and a continuous
map to the total space meets the zero section in a closed set
(`Continuous.isClosed_setOf_snd_eq_zero`). The nonzero vectors are
σ-compact when the base and the model fibre are locally compact and second countable
(`TauCeti.isSigmaCompact_zeroSectionCompl`). The base and the fibres may lie in different
universes.

A fibrewise linear equivalence carrying one section to another, over an equivalence of subsets
containing all zeros of both sections, identifies their zero sets
(`TauCeti.sectionZeroEquivOfEquiv`, via `TauCeti.sectionZero_iff_of_fiberEquiv`).
-/

public section

open Bundle Set Topology

namespace Bundle

variable {B F : Type*} {E : B → Type*} [∀ x, Zero (E x)]

variable (F E) in
/-- The zero section of a bundle is injective, since the projection is a left inverse of it. -/
theorem zeroSection_injective : Function.Injective (zeroSection F E) :=
  Function.LeftInverse.injective (g := TotalSpace.proj) fun _ ↦ rfl

/-- **A section meets the zero section over its zeros.** The image of a section `s` of a bundle
meets the image of the zero section exactly in the zero vectors over the points where `s`
vanishes. -/
theorem range_mk_inter_range_zeroSection (s : ∀ x, E x) :
    range (fun x ↦ TotalSpace.mk' F x (s x)) ∩ range (zeroSection F E) =
      zeroSection F E '' {x | s x = 0} := by
  ext v
  simp only [mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x, rfl⟩, y, hy⟩
    -- Both sections pass through `v`, so they lie over the same point and agree there.
    obtain rfl : y = x := congrArg TotalSpace.proj hy
    exact ⟨y, (TotalSpace.mk_inj.mp hy).symm, hy⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, by rw [zeroSection, hx]⟩, x, rfl⟩

end Bundle

namespace TauCeti

section Compl

variable {B : Type*} (F : Type*) (E : B → Type*) [∀ b, Zero (E b)]

/-- The complement `E₀` of the zero section in the total space of a bundle: its nonzero
vectors. -/
def zeroSectionCompl : Set (TotalSpace F E) :=
  {v | v.snd ≠ 0}

variable {F E} in
@[simp]
theorem mem_zeroSectionCompl {v : TotalSpace F E} : v ∈ zeroSectionCompl F E ↔ v.snd ≠ 0 :=
  Iff.rfl

/-- The nonzero vectors are the complement of the range of the zero section. -/
theorem zeroSectionCompl_eq_compl_range :
    zeroSectionCompl F E = (range (zeroSection F E))ᶜ := by
  ext ⟨b, x⟩
  simp only [mem_zeroSectionCompl, mem_compl_iff, mem_range, not_exists]
  constructor
  · rintro hx b' h
    cases h
    exact hx rfl
  · intro h hx
    exact h b (by rw [hx]; rfl)

end Compl

section Open

variable {B : Type*} [TopologicalSpace B] (𝕜 : Type*) [NontriviallyNormedField 𝕜] (F : Type*)
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] (E : B → Type*) [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle 𝕜 F E]

include 𝕜

/-- The nonzero vectors of a vector bundle form an open set. -/
theorem isOpen_zeroSectionCompl : IsOpen (zeroSectionCompl F E) := by
  refine isOpen_iff_forall_mem_open.2 fun v hv ↦ ?_
  let e := trivializationAt F E v.proj
  -- Over the base set of `e`, a vector is nonzero exactly when its coordinate in `F` is.
  have key (w : TotalSpace F E) (hw : w ∈ e.source) : (e w).2 ≠ 0 ↔ w.snd ≠ 0 := by
    rw [← e.continuousLinearEquivAt_apply' (R := 𝕜) w hw]
    exact map_ne_zero_iff _ (e.continuousLinearEquivAt 𝕜 _ _).injective
  refine ⟨e.source ∩ e ⁻¹' (univ ×ˢ {0}ᶜ), fun w ⟨hw, hw'⟩ ↦
    mem_zeroSectionCompl.2 ((key w hw).1 hw'.2),
    e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_univ.prod isOpen_compl_singleton),
    FiberBundle.mem_trivializationAt_proj_source,
    mem_univ _, (key v FiberBundle.mem_trivializationAt_proj_source).2 (mem_zeroSectionCompl.1 hv)⟩

variable {F E} in
/-- The points where a continuous section of a vector bundle does not vanish form an open set:
they are the preimage of the nonzero vectors. -/
theorem _root_.Continuous.isOpen_setOf_ne_zero {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) : IsOpen {b | s b ≠ 0} :=
  (isOpen_zeroSectionCompl 𝕜 F E).preimage hs

variable {F E} in
/-- A section of a vector bundle that is continuous at a point and nonzero there is nonzero near
that point: it is eventually in the open set of nonzero vectors. -/
theorem _root_.ContinuousAt.eventually_section_ne_zero {s : ∀ b, E b} {b₀ : B}
    (hs : ContinuousAt (fun b ↦ TotalSpace.mk' F b (s b)) b₀) (hs₀ : s b₀ ≠ 0) :
    ∀ᶠ b in 𝓝 b₀, s b ≠ 0 :=
  hs ((isOpen_zeroSectionCompl 𝕜 F E).mem_nhds hs₀)

variable {F E} in
/-- The points where a continuous map to the total space of a vector bundle meets the zero section
form a closed set: they are the complement of the preimage of the nonzero vectors. -/
theorem _root_.Continuous.isClosed_setOf_snd_eq_zero {X : Type*} [TopologicalSpace X]
    {f : X → TotalSpace F E} (hf : Continuous f) : IsClosed {x | (f x).snd = 0} :=
  isOpen_compl_iff.1 ((isOpen_zeroSectionCompl 𝕜 F E).preimage hf)

/-- The nonzero vectors of a vector bundle with locally compact second-countable base and
model fibre form a σ-compact set: they are open in the total space, which is locally compact and
second countable. -/
theorem isSigmaCompact_zeroSectionCompl [LocallyCompactSpace B] [SecondCountableTopology B]
    [LocallyCompactSpace F] [SecondCountableTopology F] :
    IsSigmaCompact (zeroSectionCompl F E) := by
  have := (isOpen_zeroSectionCompl 𝕜 F E).locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance

end Open

section SectionZeros

variable {M N : Type*} {E : M → Type*} {W : N → Type*}
  {U : Set M} {V : Set N} {s : ∀ x, E x} {t : ∀ x, W x}

/-- If a fibrewise linear equivalence carries one section to the other, corresponding points
are zeros of the two sections simultaneously. -/
theorem sectionZero_iff_of_fiberEquiv {R : Type*} [Semiring R]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)]
    [∀ x, AddCommMonoid (W x)] [∀ x, Module R (W x)] (e : U ≃ V)
    (A : ∀ x : U, E x.val ≃ₗ[R] W (e x).val)
    (h : ∀ x : U, A x (s x.val) = t (e x).val) (x : U) :
    t (e x).val = 0 ↔ s x.val = 0 := by
  rw [← h x]
  exact (A x).map_eq_zero_iff

variable [∀ x, Zero (E x)] [∀ x, Zero (W x)]
  (e : U ≃ V) (hst : ∀ x : U, t (e x).val = 0 ↔ s x.val = 0)
  (hU : ∀ x, s x = 0 → x ∈ U) (hV : ∀ x, t x = 0 → x ∈ V)

/-- An equivalence between sets containing the zeros gives an equivalence of the actual zero
sets when it preserves the zero predicate. -/
def sectionZeroEquivOfEquiv : {x | s x = 0} ≃ {x | t x = 0} :=
  (Equiv.subtypeSubtypeEquivSubtype (p := (· ∈ U)) (fun hx ↦ hU _ hx)).symm.trans
    ((e.subtypeEquiv fun x ↦ (hst x).symm).trans
      (Equiv.subtypeSubtypeEquivSubtype (p := (· ∈ V)) (fun hy ↦ hV _ hy)))

/-- The forward map on the zero sets has the same base value as the underlying equivalence. -/
@[simp]
theorem sectionZeroEquivOfEquiv_apply_coe (x : {x | s x = 0}) :
    (sectionZeroEquivOfEquiv e hst hU hV x : N) = (e ⟨x, hU x x.property⟩ : N) :=
  (rfl)

/-- The inverse map on the zero sets has the same base value as the inverse equivalence. -/
@[simp]
theorem sectionZeroEquivOfEquiv_symm_apply_coe (y : {x | t x = 0}) :
    ((sectionZeroEquivOfEquiv e hst hU hV).symm y : M) = (e.symm ⟨y, hV y y.property⟩ : M) :=
  (rfl)

end SectionZeros

end TauCeti
