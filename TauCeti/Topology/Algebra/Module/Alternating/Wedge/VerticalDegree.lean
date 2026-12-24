/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# The degree of an alternating form along a subspace

Let `V` be a subspace of a real topological vector space `E`. An alternating form `φ` on `E` has
*vertical degree less than `p`* along `V` (`ContinuousAlternatingMap.VerticalDegreeLT`) if it
vanishes as soon as at least `p` of its arguments lie in `V`. These conditions are the steps of the
filtration of the exterior algebra attached to `V`. For a two-form, vertical degree less than two
means that `V` is isotropic, and for any form, vertical degree less than one means that the form is
horizontal: the interior product with every vector of `V` vanishes. When `V` is the tangent space of
the fibre of a fibre bundle or of the orbit of a group action, the horizontal forms are the
pointwise pullbacks from the base.

The filtration is multiplicative: if `φ` has vertical degree at most `a` and `ψ` vertical degree at
most `b`, then `φ ∧ ψ` has vertical degree at most `a + b`
(`ContinuousAlternatingMap.VerticalDegreeLT.pairedWedge`). In particular, if `V` is isotropic for a
two-form `ω`, then `ω ^ m ∧ κ` has vertical degree at most `m` for every horizontal form `κ`. On the
other hand a nonzero form of top degree does not vanish on a basis extending one of `V`, so its
vertical degree is `dim V` (`ContinuousAlternatingMap.VerticalDegreeLT.eq_zero`). Hence
`ω ^ m ∧ κ = 0` in top degree when `m < dim V`.

## Main definitions

* `ContinuousAlternatingMap.VerticalDegreeLT`: a form vanishes when at least `p` of its arguments
  lie in a subspace.

## Main results

* `ContinuousAlternatingMap.VerticalDegreeLT.add`, `ContinuousAlternatingMap.VerticalDegreeLT.smul`
  and `ContinuousAlternatingMap.verticalDegreeLT_zero_iff`: each step of the filtration is a
  subspace, and the step `0` is trivial.
* `ContinuousAlternatingMap.verticalDegreeLT_one_iff_fin_two` and
  `ContinuousAlternatingMap.verticalDegreeLT_two_iff_fin_two`: horizontal and isotropic two-forms.
* `ContinuousAlternatingMap.VerticalDegreeLT.pairedWedge` and
  `ContinuousAlternatingMap.VerticalDegreeLT.wedgePow`: vertical degrees add under wedge products.
* `ContinuousAlternatingMap.VerticalDegreeLT.eq_zero`: a form of top degree and vertical degree less
  than `dim V` vanishes.

## References

* W. Greub, S. Halperin, R. Vanstone, *Connections, Curvature, and Cohomology*, Vol. II, Academic
  Press, 1973, Chapter VI (horizontal forms).
-/

public section

open Module Set

namespace ContinuousAlternatingMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

section Def

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {ι : Type*}

/-- An alternating form `φ` has *vertical degree less than `p`* along a subspace `V` if it vanishes
as soon as at least `p` of its arguments lie in `V`. -/
def VerticalDegreeLT (φ : E [⋀^ι]→L[ℝ] F) (V : Submodule ℝ E) (p : ℕ) : Prop :=
  ∀ v : ι → E, (p : ℕ∞) ≤ {i | v i ∈ V}.encard → φ v = 0

variable {φ : E [⋀^ι]→L[ℝ] F} {V : Submodule ℝ E} {p q : ℕ}

theorem verticalDegreeLT_iff :
    φ.VerticalDegreeLT V p ↔ ∀ v : ι → E, (p : ℕ∞) ≤ {i | v i ∈ V}.encard → φ v = 0 :=
  Iff.rfl

/-- The bound on the vertical degree may be weakened. -/
theorem VerticalDegreeLT.mono (h : φ.VerticalDegreeLT V p) (hpq : p ≤ q) :
    φ.VerticalDegreeLT V q :=
  fun v hv ↦ h v ((Nat.cast_le.2 hpq).trans hv)

/-- The zero form has every vertical degree. -/
@[simp]
theorem VerticalDegreeLT.zero : (0 : E [⋀^ι]→L[ℝ] F).VerticalDegreeLT V p :=
  fun _ _ ↦ rfl

/-- A form has vertical degree less than `0` only if it is zero. -/
@[simp]
theorem verticalDegreeLT_zero_iff : φ.VerticalDegreeLT V 0 ↔ φ = 0 :=
  ⟨fun h ↦ ext fun v ↦ h v (by simp), fun h ↦ h ▸ VerticalDegreeLT.zero⟩

/-- Forms of vertical degree less than `p` are closed under sums. -/
theorem VerticalDegreeLT.add [ContinuousAdd F] {ψ : E [⋀^ι]→L[ℝ] F}
    (hφ : φ.VerticalDegreeLT V p) (hψ : ψ.VerticalDegreeLT V p) :
    (φ + ψ).VerticalDegreeLT V p := fun v hv ↦ by
  rw [add_apply, hφ v hv, hψ v hv, add_zero]

/-- Forms of vertical degree less than `p` are closed under scalar multiples. -/
theorem VerticalDegreeLT.smul [ContinuousConstSMul ℝ F] (hφ : φ.VerticalDegreeLT V p) (c : ℝ) :
    (c • φ).VerticalDegreeLT V p := fun v hv ↦ by
  rw [smul_apply, hφ v hv, smul_zero]

/-- Forms of vertical degree less than `p` are closed under negation. -/
theorem VerticalDegreeLT.neg [IsTopologicalAddGroup F] (hφ : φ.VerticalDegreeLT V p) :
    (-φ).VerticalDegreeLT V p := fun v hv ↦ by
  rw [neg_apply, hφ v hv, neg_zero]

/-- A form has vertical degree less than one exactly when it vanishes as soon as one of its
arguments lies in `V`, that is, when it is horizontal with respect to `V`. -/
theorem verticalDegreeLT_one_iff :
    φ.VerticalDegreeLT V 1 ↔ ∀ v : ι → E, ∀ i, v i ∈ V → φ v = 0 :=
  forall_congr' fun v ↦ by
    rw [Nat.cast_one, one_le_encard_iff_nonempty]
    exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h ⟨i, hi⟩ ↦ h i hi⟩

/-- A two-form is horizontal with respect to `V` exactly when inserting a vector of `V` in its
first argument gives zero. -/
theorem verticalDegreeLT_one_iff_fin_two {ω : E [⋀^Fin 2]→L[ℝ] F} :
    ω.VerticalDegreeLT V 1 ↔ ∀ x ∈ V, ∀ y, ω ![x, y] = 0 := by
  rw [verticalDegreeLT_one_iff]
  refine ⟨fun h x hx y ↦ h _ 0 hx, fun h v i hi ↦ ?_⟩
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  fin_cases i
  · rw [hv]
    exact h _ hi _
  · have hs := ω.map_swap v (show (0 : Fin 2) ≠ 1 by decide)
    have : v ∘ Equiv.swap 0 1 = ![v 1, v 0] := by ext i; fin_cases i <;> rfl
    rw [this] at hs
    exact neg_eq_zero.1 (hs.symm.trans (h _ hi _))

/-- A two-form has vertical degree less than two exactly when `V` is isotropic for it. -/
theorem verticalDegreeLT_two_iff_fin_two {ω : E [⋀^Fin 2]→L[ℝ] F} :
    ω.VerticalDegreeLT V 2 ↔ ∀ x ∈ V, ∀ y ∈ V, ω ![x, y] = 0 := by
  refine ⟨fun h x hx y hy ↦ h _ ?_, fun h v hv ↦ ?_⟩
  · have : {i | ![x, y] i ∈ V} = univ := eq_univ_of_forall fun i ↦ by
      fin_cases i <;> assumption
    simp [this]
  · have hu : {i | v i ∈ V} = univ :=
      (toFinite _).eq_of_subset_of_encard_le (subset_univ _) (by simpa using hv)
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv]
    exact h _ (hu.symm.subset (mem_univ 0)) _ (hu.symm.subset (mem_univ 1))

/-- **Forms of top degree.** A form whose degree is at least the dimension of the space, and whose
vertical degree is less than `p ≤ dim V`, vanishes: on a basis extending one of `V` it is evaluated
at `dim V` vectors of `V`. -/
theorem VerticalDegreeLT.eq_zero [FiniteDimensional ℝ E] [Finite ι]
    (h : φ.VerticalDegreeLT V p) (hι : finrank ℝ E ≤ Nat.card ι) (hp : p ≤ finrank ℝ V) :
    φ = 0 := by
  obtain ⟨W, hW⟩ := V.exists_isCompl
  let b := ((finBasis ℝ V).prod (finBasis ℝ W)).map (V.prodEquivOfIsCompl W hW)
  refine toAlternatingMap_injective (b.ext_alternating fun v hv ↦ h _ ((Nat.cast_le.2 hp).trans ?_))
  have hcard : Nat.card (Fin (finrank ℝ V) ⊕ Fin (finrank ℝ W)) ≤ Nat.card ι := by
    rwa [← finrank_eq_nat_card_basis b]
  have hbij := (Nat.bijective_iff_injective_and_card v).2
    ⟨hv, le_antisymm (Nat.card_le_card_of_injective v hv) hcard⟩
  have hsub : v ⁻¹' range Sum.inl ⊆ {i | b (v i) ∈ V} := by
    rintro i ⟨j, hj⟩
    simp [← hj, b]
  rw [← (toFinite _).cast_ncard_eq, Nat.cast_le]
  calc finrank ℝ V = (range (Sum.inl : Fin (finrank ℝ V) → _ ⊕ Fin (finrank ℝ W))).ncard := by
        rw [← image_univ, ncard_image_of_injective _ Sum.inl_injective]
        simp
    _ = (v ⁻¹' range Sum.inl).ncard :=
        (ncard_preimage_of_injective_subset_range hv (by simp [hbij.2.range_eq])).symm
    _ ≤ _ := ncard_le_ncard hsub

end Def

section Wedge

variable {F₁ F₂ F₃ : Type*} [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
  [AddCommGroup F₃] [Module ℝ F₃] [TopologicalSpace F₃] [IsTopologicalAddGroup F₃]
  [ContinuousConstSMul ℝ F₃] {k l a b : ℕ} {V : Submodule ℝ E}

/-- **Vertical degrees add under wedge products.** If `φ` has vertical degree at most `a` and `ψ`
has vertical degree at most `b`, then `φ ∧ ψ` has vertical degree at most `a + b`. -/
theorem VerticalDegreeLT.pairedWedge (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) {φ : E [⋀^Fin k]→L[ℝ] F₁}
    {ψ : E [⋀^Fin l]→L[ℝ] F₂} (hφ : φ.VerticalDegreeLT V (a + 1))
    (hψ : ψ.VerticalDegreeLT V (b + 1)) :
    (pairedWedge μ hμ φ ψ).VerticalDegreeLT V (a + b + 1) := by
  intro v hv
  rw [← (toFinite _).cast_ncard_eq, Nat.cast_le] at hv
  rw [pairedWedge_apply, Finset.sum_eq_zero, smul_zero]
  intro s _
  -- The arguments in `V` are shared between the two factors.
  have hle : {i | v i ∈ V}.ncard ≤ {i | v (s (Fin.castAdd l i)) ∈ V}.ncard +
      {i | v (s (Fin.natAdd k i)) ∈ V}.ncard := by
    refine (ncard_le_ncard
      (t := (fun i ↦ s (Fin.castAdd l i)) '' {i | v (s (Fin.castAdd l i)) ∈ V} ∪
      (fun i ↦ s (Fin.natAdd k i)) '' {i | v (s (Fin.natAdd k i)) ∈ V}) fun i hi ↦ ?_).trans
      ((ncard_union_le _ _).trans (add_le_add (ncard_image_le) (ncard_image_le)))
    obtain ⟨j, rfl⟩ := s.surjective i
    induction j using Fin.addCases with
    | left j => exact .inl ⟨j, hi, rfl⟩
    | right j => exact .inr ⟨j, hi, rfl⟩
  rcases (by omega : a + 1 ≤ {i | v (s (Fin.castAdd l i)) ∈ V}.ncard ∨
    b + 1 ≤ {i | v (s (Fin.natAdd k i)) ∈ V}.ncard) with h | h
  · rw [hφ _ (by rwa [← (toFinite _).cast_ncard_eq, Nat.cast_le]), _root_.map_zero,
      _root_.zero_apply, smul_zero]
  · rw [hψ _ (by rwa [← (toFinite _).cast_ncard_eq, Nat.cast_le]), _root_.map_zero, smul_zero]

/-- If `φ` has vertical degree at most `a`, then `φ ^ m` has vertical degree at most `m a`. -/
theorem VerticalDegreeLT.wedgePow {φ : E [⋀^Fin k]→L[ℝ] ℝ} (hφ : φ.VerticalDegreeLT V (a + 1))
    (m : ℕ) : (φ.wedgePow m).VerticalDegreeLT V (m * a + 1) := by
  induction m with
  | zero =>
    intro v hv
    have : {i | v i ∈ V} = ∅ := eq_empty_of_forall_notMem fun i ↦ i.elim0
    rw [this, encard_empty] at hv
    simp at hv
  | succ m ih =>
    rw [wedgePow_succ, add_mul, one_mul]
    exact ih.pairedWedge _ _ hφ

end Wedge

end ContinuousAlternatingMap
