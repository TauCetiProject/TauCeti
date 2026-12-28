/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Ray
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.VectorBundle.Constructions
import TauCeti.Topology.ContinuousOn.Prod
import TauCeti.Topology.VectorBundle.Section.Basic
import TauCeti.Topology.VectorBundle.Smul

/-!
# Homotopies of sections without zeros

Let `E → X` be a real vector bundle, `A ⊆ X`, and let `V` and `W` be sections of `E`, given as
functions `∀ x, E x`. They are **homotopic through sections without zeros over `A`**,
`TauCeti.NonvanishingHomotopicOn F A V W`, if there is a family of sections `H x t`, for `t` in the
unit interval, jointly continuous over `A × I` and nowhere zero there, with `H x 0 = V x` and
`H x 1 = W x` for `x ∈ A`. The values outside `A` play no role. For the tangent bundle of a manifold
and `A = univ` this is homotopy of nowhere vanishing vector fields.

This is an equivalence relation on the sections which are continuous and nowhere zero on `A`
(`TauCeti.NonvanishingHomotopicOn.refl`, `TauCeti.NonvanishingHomotopicOn.symm`,
`TauCeti.NonvanishingHomotopicOn.trans`), it restricts to subsets
(`TauCeti.NonvanishingHomotopicOn.mono`), and sections which are nowhere opposite are related, by
the straight-line homotopy (`TauCeti.NonvanishingHomotopicOn.of_forall_not_sameRay_neg`).

## Main definitions

* `TauCeti.NonvanishingHomotopicOn`: homotopy of sections through sections without zeros on a set.

## Main results

* `TauCeti.nonvanishingHomotopicOn_iff_homotopicWith`: for sections continuous on `A`, this is
  Mathlib's `ContinuousMap.HomotopicWith` for maps from `A` to the total space.
* `TauCeti.NonvanishingHomotopicOn.trans`: homotopies of sections without zeros compose.
* `TauCeti.NonvanishingHomotopicOn.of_forall_not_sameRay_neg`: nowhere opposite sections are
  homotopic through sections without zeros.
* `Continuous.one_sub_smul_add_smul_totalSpace`: fibrewise affine combinations of two continuous
  maps into the total space over the same base map, with continuous coefficients `1 - c` and `c`,
  are continuous.
-/

public section

open Bundle Set Topology
open scoped unitInterval

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] (F : Type*) {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)]

/-- Two sections `V` and `W` of a bundle `E` are **homotopic through sections without zeros over
`A`** if a family of sections `H x t`, `t ∈ [0, 1]`, continuous in `(x, t) ∈ A × [0, 1]` and
nonzero there, starts at `V` and ends at `W` over `A`. -/
def NonvanishingHomotopicOn (A : Set X) (V W : ∀ x, E x) : Prop :=
  ∃ H : ∀ x, I → E x,
    ContinuousOn (fun q : X × I ↦ (⟨q.1, H q.1 q.2⟩ : TotalSpace F E)) (A ×ˢ univ) ∧
      (∀ x ∈ A, ∀ t, H x t ≠ 0) ∧ (∀ x ∈ A, H x 0 = V x) ∧ ∀ x ∈ A, H x 1 = W x

variable {F} {A B : Set X} {U V W : ∀ x, E x}

theorem nonvanishingHomotopicOn_iff :
    NonvanishingHomotopicOn F A V W ↔ ∃ H : ∀ x, I → E x,
      ContinuousOn (fun q : X × I ↦ (⟨q.1, H q.1 q.2⟩ : TotalSpace F E)) (A ×ˢ univ) ∧
        (∀ x ∈ A, ∀ t, H x t ≠ 0) ∧ (∀ x ∈ A, H x 0 = V x) ∧ ∀ x ∈ A, H x 1 = W x :=
  Iff.rfl

namespace NonvanishingHomotopicOn

/-- Sections homotopic over `A` are homotopic over every subset of `A`. -/
theorem mono (h : NonvanishingHomotopicOn F A V W) (hBA : B ⊆ A) :
    NonvanishingHomotopicOn F B V W := by
  obtain ⟨H, hH, hne, h₀, h₁⟩ := h
  exact ⟨H, hH.mono (prod_mono_left hBA), fun x hx ↦ hne x (hBA hx), fun x hx ↦ h₀ x (hBA hx),
    fun x hx ↦ h₁ x (hBA hx)⟩

/-- The first of two homotopic sections has no zeros on `A`. -/
theorem ne_zero_left (h : NonvanishingHomotopicOn F A V W) {x : X} (hx : x ∈ A) : V x ≠ 0 := by
  obtain ⟨H, -, hne, h₀, -⟩ := h
  exact h₀ x hx ▸ hne x hx 0

/-- The first of two homotopic sections is continuous on `A`. -/
theorem continuousOn_left (h : NonvanishingHomotopicOn F A V W) :
    ContinuousOn (fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) A := by
  obtain ⟨H, hH, -, h₀, -⟩ := h
  exact (hH.comp (continuous_id.prodMk (continuous_const (y := (0 : I)))).continuousOn
    fun x hx ↦ ⟨hx, mem_univ _⟩).congr fun x hx ↦ congrArg (TotalSpace.mk x) (h₀ x hx).symm

/-- The second of two homotopic sections has no zeros on `A`. -/
theorem ne_zero_right (h : NonvanishingHomotopicOn F A V W) {x : X} (hx : x ∈ A) : W x ≠ 0 := by
  obtain ⟨H, -, hne, -, h₁⟩ := h
  exact h₁ x hx ▸ hne x hx 1

/-- The second of two homotopic sections is continuous on `A`. -/
theorem continuousOn_right (h : NonvanishingHomotopicOn F A V W) :
    ContinuousOn (fun x ↦ (⟨x, W x⟩ : TotalSpace F E)) A := by
  obtain ⟨H, hH, -, -, h₁⟩ := h
  exact (hH.comp (continuous_id.prodMk (continuous_const (y := (1 : I)))).continuousOn
    fun x hx ↦ ⟨hx, mem_univ _⟩).congr fun x hx ↦ congrArg (TotalSpace.mk x) (h₁ x hx).symm

end NonvanishingHomotopicOn

/-- Two sections which are continuous on `A` are homotopic through sections without zeros over `A`
exactly when the maps from `A` to the total space which they define are homotopic, in the sense of
`ContinuousMap.HomotopicWith`, through maps which are sections without zeros. -/
theorem nonvanishingHomotopicOn_iff_homotopicWith
    (hV : ContinuousOn (fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) A)
    (hW : ContinuousOn (fun x ↦ (⟨x, W x⟩ : TotalSpace F E)) A) :
    NonvanishingHomotopicOn F A V W ↔
      ContinuousMap.HomotopicWith
        (⟨fun x ↦ ⟨x, V x⟩, continuousOn_iff_continuous_domRestrict.1 hV⟩ : C(A, TotalSpace F E))
        ⟨fun x ↦ ⟨x, W x⟩, continuousOn_iff_continuous_domRestrict.1 hW⟩
        fun f ↦ ∀ x : A, ∃ v : E x, v ≠ 0 ∧ f x = ⟨x, v⟩ := by
  classical
  constructor
  · rintro ⟨H, hH, hne, h₀, h₁⟩
    exact ⟨{
      toFun q := ⟨q.2, H q.2 q.1⟩
      continuous_toFun := (continuousOn_prod_univ_iff.1 hH).comp continuous_swap
      map_zero_left x := congrArg (TotalSpace.mk (x : X)) (h₀ x x.property)
      map_one_left x := congrArg (TotalSpace.mk (x : X)) (h₁ x x.property)
      prop' t x := ⟨H x t, hne x x.property t, rfl⟩ }⟩
  · rintro ⟨K⟩
    choose v hv hKv using K.prop
    -- The values outside `A` are irrelevant.
    refine ⟨fun x t ↦ if hx : x ∈ A then v t ⟨x, hx⟩ else V x, continuousOn_prod_univ_iff.2 ?_,
      fun x hx t ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · refine (K.continuous.comp continuous_swap).congr fun q ↦ (hKv q.2 q.1).trans ?_
      simp
    · simpa [hx] using hv t ⟨x, hx⟩
    · simpa [hx] using TotalSpace.mk_injective x
        ((hKv 0 ⟨x, hx⟩).symm.trans (K.apply_zero ⟨x, hx⟩))
    · simpa [hx] using TotalSpace.mk_injective x
        ((hKv 1 ⟨x, hx⟩).symm.trans (K.apply_one ⟨x, hx⟩))

namespace NonvanishingHomotopicOn

/-- A section which is continuous and nowhere zero on `A` is homotopic to itself. -/
theorem refl (hV : ContinuousOn (fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) A)
    (hV₀ : ∀ x ∈ A, V x ≠ 0) : NonvanishingHomotopicOn F A V V :=
  (nonvanishingHomotopicOn_iff_homotopicWith hV hV).2 <|
    .refl _ fun x ↦ ⟨V x, hV₀ x x.property, rfl⟩

/-- Homotopy through sections without zeros is symmetric. -/
theorem symm (h : NonvanishingHomotopicOn F A V W) : NonvanishingHomotopicOn F A W V :=
  (nonvanishingHomotopicOn_iff_homotopicWith h.continuousOn_right h.continuousOn_left).2
    ((nonvanishingHomotopicOn_iff_homotopicWith h.continuousOn_left h.continuousOn_right).1 h).symm

/-- Homotopy through sections without zeros is transitive. -/
theorem trans (h : NonvanishingHomotopicOn F A U V) (h' : NonvanishingHomotopicOn F A V W) :
    NonvanishingHomotopicOn F A U W :=
  (nonvanishingHomotopicOn_iff_homotopicWith h.continuousOn_left h'.continuousOn_right).2 <|
    ((nonvanishingHomotopicOn_iff_homotopicWith h.continuousOn_left h.continuousOn_right).1 h).trans
      ((nonvanishingHomotopicOn_iff_homotopicWith h.continuousOn_right h'.continuousOn_right).1 h')

/-- Homotopy over `A` only depends on the values over `A`. -/
theorem congr (h : NonvanishingHomotopicOn F A V W) {V' W' : ∀ x, E x} (hV : ∀ x ∈ A, V x = V' x)
    (hW : ∀ x ∈ A, W x = W' x) : NonvanishingHomotopicOn F A V' W' := by
  obtain ⟨H, hH, hne, h₀, h₁⟩ := h
  exact ⟨H, hH, hne, fun x hx ↦ (h₀ x hx).trans (hV x hx), fun x hx ↦ (h₁ x hx).trans (hW x hx)⟩

/-- Homotopy through sections without zeros is preserved by pullback along a continuous map. -/
theorem pullback (h : NonvanishingHomotopicOn F A V W) {Y : Type*} [TopologicalSpace Y]
    {f : Y → X} (hf : Continuous f) :
    NonvanishingHomotopicOn F (E := f *ᵖ E) (f ⁻¹' A) (fun y ↦ V (f y)) fun y ↦ W (f y) := by
  obtain ⟨H, hH, hne, h₀, h₁⟩ := h
  refine ⟨fun y t ↦ H (f y) t, ?_, fun y hy ↦ hne _ hy, fun y hy ↦ h₀ _ hy, fun y hy ↦ h₁ _ hy⟩
  rw [(inducing_pullbackTotalSpaceEmbedding F E f).continuousOn_iff]
  exact continuousOn_fst.prodMk
    (hH.comp (f := Prod.map f id) (by fun_prop) fun q hq ↦ ⟨hq.1, mem_univ _⟩)

end NonvanishingHomotopicOn

section StraightLine

variable [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

variable (F) in
/-- **Affine combinations of sections are continuous.** Let `s` and `t` be continuous maps into a
real vector bundle over a common base map `b`, and `c` a continuous real function. Then the
fibrewise affine combination `(1 - c y) • s y + c y • t y` depends continuously on `y`. It lies in
the segment from `s y` to `t y` when `c y ∈ [0, 1]`, which is not assumed. -/
theorem _root_.Continuous.one_sub_smul_add_smul_totalSpace {Y : Type*} [TopologicalSpace Y]
    {b : Y → X} {s t : ∀ y, E (b y)} {c : Y → ℝ}
    (hs : Continuous fun y ↦ TotalSpace.mk' F (b y) (s y))
    (ht : Continuous fun y ↦ TotalSpace.mk' F (b y) (t y)) (hc : Continuous c) :
    Continuous fun y ↦ TotalSpace.mk' F (b y) ((1 - c y) • s y + c y • t y) :=
  Continuous.add_totalSpace ℝ (Continuous.smul_totalSpace (continuous_const.sub hc) hs)
    (Continuous.smul_totalSpace hc ht)

end StraightLine

section Segment

variable [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {V W : ∀ x, E x}

/-- A vector `v` and the negative of a vector `w` lie on the same ray if a point of the segment
from `v` to `w` vanishes. -/
theorem sameRay_neg_of_one_sub_smul_add_smul_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    {v w : M} {t : ℝ} (ht : t ∈ I) (h : (1 - t) • v + t • w = 0) : SameRay ℝ v (-w) := by
  refine sameRay_neg_swap.1 ?_
  simpa using sameRay_of_mem_segment (x := (0 : M)) (y := v) (z := w)
    (by rw [segment_eq_image]; exact ⟨t, ht, h⟩)

/-- **Nowhere opposite sections are homotopic through sections without zeros.** The hypothesis says
that at no point of `A` do `V` and `-W` point in the same direction; in particular neither section
vanishes on `A`. -/
theorem NonvanishingHomotopicOn.of_forall_not_sameRay_neg
    (hV : ContinuousOn (fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) A)
    (hW : ContinuousOn (fun x ↦ (⟨x, W x⟩ : TotalSpace F E)) A)
    (h : ∀ x ∈ A, ¬ SameRay ℝ (V x) (-W x)) : NonvanishingHomotopicOn F A V W := by
  refine ⟨fun x t ↦ (1 - t : ℝ) • V x + (t : ℝ) • W x, ?_, fun x hx t ht ↦ h x hx ?_,
    fun x _ ↦ by simp, fun x _ ↦ by simp⟩
  · exact continuousOn_prod_univ_iff.2 <| Continuous.one_sub_smul_add_smul_totalSpace F
      ((continuousOn_iff_continuous_domRestrict.1 hV).comp continuous_fst)
      ((continuousOn_iff_continuous_domRestrict.1 hW).comp continuous_fst)
      (continuous_subtypeVal.comp continuous_snd)
  · -- A zero of the straight line exhibits `V x` and `-W x` on the same ray.
    exact sameRay_neg_of_one_sub_smul_add_smul_eq_zero t.property ht

end Segment

end TauCeti
