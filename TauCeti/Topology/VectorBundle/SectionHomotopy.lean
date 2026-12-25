/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Ray
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.UnitInterval
import TauCeti.Topology.FiberBundle.Pullback
import TauCeti.Topology.VectorBundle.Section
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

* `TauCeti.NonvanishingHomotopicOn.trans`: homotopies of sections without zeros compose.
* `TauCeti.NonvanishingHomotopicOn.of_forall_not_sameRay_neg`: nowhere opposite sections are
  homotopic through sections without zeros.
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

/-- A section which is continuous and nowhere zero on `A` is homotopic to itself. -/
theorem refl (hV : ContinuousOn (fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) A)
    (hV₀ : ∀ x ∈ A, V x ≠ 0) : NonvanishingHomotopicOn F A V V :=
  ⟨fun x _ ↦ V x, hV.comp continuousOn_fst fun _ hq ↦ hq.1, fun x hx _ ↦ hV₀ x hx,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Homotopy through sections without zeros is symmetric. -/
theorem symm (h : NonvanishingHomotopicOn F A V W) : NonvanishingHomotopicOn F A W V := by
  obtain ⟨H, hH, hne, h₀, h₁⟩ := h
  refine ⟨fun x t ↦ H x (σ t), ?_, fun x hx t ↦ hne x hx _, fun x hx ↦ by simpa using h₁ x hx,
    fun x hx ↦ by simpa using h₀ x hx⟩
  exact hH.comp (f := fun q : X × I ↦ (q.1, σ q.2)) (by fun_prop) fun q hq ↦ ⟨hq.1, mem_univ _⟩

/-- The second of two homotopic sections has no zeros on `A`. -/
theorem ne_zero_right (h : NonvanishingHomotopicOn F A V W) {x : X} (hx : x ∈ A) : W x ≠ 0 :=
  h.symm.ne_zero_left hx

/-- The second of two homotopic sections is continuous on `A`. -/
theorem continuousOn_right (h : NonvanishingHomotopicOn F A V W) :
    ContinuousOn (fun x ↦ (⟨x, W x⟩ : TotalSpace F E)) A :=
  h.symm.continuousOn_left

omit [∀ x, AddCommMonoid (E x)] in
/-- A family of sections is jointly continuous over `A × I` exactly when it is continuous as a
function on the product of the subspace `A` with `I`. -/
private theorem continuousOn_prod_univ_iff {H : ∀ x, I → E x} :
    ContinuousOn (fun q : X × I ↦ (⟨q.1, H q.1 q.2⟩ : TotalSpace F E)) (A ×ˢ univ) ↔
      Continuous fun q : A × I ↦ (⟨q.1, H q.1 q.2⟩ : TotalSpace F E) := by
  have hι : IsInducing (Prod.map ((↑) : A → X) (id : I → I)) := IsInducing.subtypeVal.prodMap .id
  have himg : Prod.map ((↑) : A → X) (id : I → I) '' univ = A ×ˢ univ := by
    rw [← univ_prod_univ, prodMap_image_prod, image_univ, Subtype.range_coe, image_id]
  rw [← himg, hι.continuousOn_image_iff, continuousOn_univ]
  rfl

/-- Homotopy through sections without zeros is transitive. -/
theorem trans (h : NonvanishingHomotopicOn F A U V) (h' : NonvanishingHomotopicOn F A V W) :
    NonvanishingHomotopicOn F A U W := by
  obtain ⟨H, hH, hne, h₀, h₁⟩ := h
  obtain ⟨H', hH', hne', h₀', h₁'⟩ := h'
  rw [continuousOn_prod_univ_iff] at hH hH'
  -- Run `H` at double speed on `[0, 1/2]` and then `H'` at double speed on `[1/2, 1]`.
  let a (t : I) : I := projIcc 0 1 zero_le_one (2 * t)
  let b (t : I) : I := projIcc 0 1 zero_le_one (2 * t - 1)
  have ha : Continuous a := continuous_projIcc.comp (by fun_prop)
  have hb : Continuous b := continuous_projIcc.comp (by fun_prop)
  refine ⟨fun x t ↦ if (t : ℝ) ≤ 1 / 2 then H x (a t) else H' x (b t), ?_, fun x hx t ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine (continuousOn_prod_univ_iff
      (H := fun x t ↦ if (t : ℝ) ≤ 1 / 2 then H x (a t) else H' x (b t))).2 ?_
    have hc : Continuous fun q : A × I ↦ if (q.2 : ℝ) ≤ 1 / 2
        then (⟨q.1, H q.1 (a q.2)⟩ : TotalSpace F E) else ⟨q.1, H' q.1 (b q.2)⟩ := by
      refine Continuous.if_le
        (hH.comp (continuous_fst.prodMk (ha.comp continuous_snd)))
        (hH'.comp (continuous_fst.prodMk (hb.comp continuous_snd)))
        (by fun_prop) continuous_const fun q hq ↦ ?_
      have ha₁ : a q.2 = 1 := projIcc_of_right_le _ (by rw [hq]; norm_num)
      have hb₀ : b q.2 = 0 := projIcc_of_le_left _ (by rw [hq]; norm_num)
      rw [ha₁, hb₀, h₁ _ q.1.property, h₀' _ q.1.property]
    refine hc.congr fun q ↦ ?_
    split_ifs <;> rfl
  · dsimp only
    split_ifs
    exacts [hne x hx _, hne' x hx _]
  · have ha₀ : a 0 = 0 := projIcc_of_le_left _ (by simp)
    simpa [ha₀] using h₀ x hx
  · have hb₁ : b 1 = 1 := projIcc_of_right_le _ (by norm_num)
    have h2 : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    simpa only [h2, ite_false, hb₁] using h₁' x hx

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

section Segment

variable [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {V W : ∀ x, E x}

/-- **Nowhere opposite sections are homotopic through sections without zeros**, by the
straight-line homotopy. The hypothesis says that at no point of `A` do `V` and `-W` point in the
same direction; in particular neither section vanishes on `A`. -/
theorem NonvanishingHomotopicOn.of_forall_not_sameRay_neg
    (hV : ContinuousOn (fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) A)
    (hW : ContinuousOn (fun x ↦ (⟨x, W x⟩ : TotalSpace F E)) A)
    (h : ∀ x ∈ A, ¬ SameRay ℝ (V x) (-W x)) : NonvanishingHomotopicOn F A V W := by
  refine ⟨fun x t ↦ (1 - t : ℝ) • V x + (t : ℝ) • W x, ?_, fun x hx t ht ↦ h x hx ?_,
    fun x _ ↦ by simp, fun x _ ↦ by simp⟩
  · refine (continuousOn_prod_univ_iff (H := fun x t ↦ (1 - t : ℝ) • V x + (t : ℝ) • W x)).2 ?_
    have hV' : Continuous fun q : A × I ↦ (⟨q.1, V q.1⟩ : TotalSpace F E) :=
      (continuousOn_iff_continuous_domRestrict.1 hV).comp continuous_fst
    have hW' : Continuous fun q : A × I ↦ (⟨q.1, W q.1⟩ : TotalSpace F E) :=
      (continuousOn_iff_continuous_domRestrict.1 hW).comp continuous_fst
    exact Continuous.add_totalSpace ℝ
      (Continuous.smul_totalSpace (c := fun q : A × I ↦ (1 - q.2 : ℝ)) (by fun_prop) hV')
      (Continuous.smul_totalSpace (c := fun q : A × I ↦ (q.2 : ℝ)) (by fun_prop) hW')
  · -- A zero of the straight line exhibits `V x` and `-W x` on the same ray.
    rcases t.property.1.eq_or_lt with h₀ | h₀
    · exact Or.inl (by simpa [← h₀] using ht)
    rcases t.property.2.eq_or_lt with h₁ | h₁
    · exact Or.inr (Or.inl (by simpa [h₁] using ht))
    · exact Or.inr (Or.inr ⟨1 - t, t, sub_pos.2 h₁, h₀, by
        rw [smul_neg]; exact eq_neg_of_add_eq_zero_left ht⟩)

end Segment

end TauCeti
