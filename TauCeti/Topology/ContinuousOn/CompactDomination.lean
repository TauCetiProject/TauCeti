/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Group

/-!
# Uniform domination by a nonnegative continuous weight

On a compact set, a continuous real function which is strictly negative wherever a nonnegative
continuous weight vanishes is strictly bounded above by one positive constant times that weight.
The directed open-cover proof allows the weight to vanish, so no quotient continuity at its
zeros is assumed. This supplies uniform coefficient bounds for local comparison barriers.

## Main results

* `IsCompact.exists_pos_forall_lt_mul`: uniform domination by a continuous nonnegative weight.
* `IsCompact.exists_abs_le_add_mul`: domination up to an arbitrarily small additive error.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Corollary 4.14.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section
open Set Topology

/-- A continuous function strictly negative on the zero set of a continuous nonnegative weight
is uniformly dominated by a positive multiple of that weight on a compact set. -/
theorem IsCompact.exists_pos_forall_lt_mul
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f w : X → ℝ} (hf : ContinuousOn f K) (hw : ContinuousOn w K)
    (hwnonneg : ∀ x ∈ K, 0 ≤ w x) (hzero : ∀ x ∈ K, w x = 0 → f x < 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ K, f x < A * w x := by
  let U : ℝ → Set K := fun A ↦ {x | f x < A * w x}
  have hUo (A : ℝ) : IsOpen (U A) :=
    isOpen_lt hf.domRestrict ((continuousOn_const.mul hw).domRestrict)
  have hcover : (Set.univ : Set K) ⊆ ⋃ A : {a : ℝ // 0 < a}, U A := by
    intro x _
    by_cases hx : w x = 0
    · exact mem_iUnion.2 ⟨⟨1, zero_lt_one⟩, by simpa [U, hx] using hzero x x.property hx⟩
    · have hwpos : 0 < w x := lt_of_le_of_ne (hwnonneg x x.property) (Ne.symm hx)
      let c : ℝ := max 1 (f x / w x + 1)
      have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hratio : f x / w x < c :=
        lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      exact mem_iUnion.2 ⟨⟨c, hc⟩, (div_lt_iff₀ hwpos).mp hratio⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨A, hAK⟩ := (isCompact_univ : IsCompact (Set.univ : Set K)).elim_directed_cover
    (fun a : {a : ℝ // 0 < a} ↦ U a) (fun a ↦ hUo a) hcover (by
      intro a b
      let c : {a : ℝ // 0 < a} :=
        ⟨max (a : ℝ) (b : ℝ), lt_of_lt_of_le a.property (le_max_left _ _)⟩
      have hmono {A B : ℝ} (hAB : A ≤ B) : U A ⊆ U B := by
        intro x hx
        exact hx.trans_le (mul_le_mul_of_nonneg_right hAB (hwnonneg x x.property))
      exact ⟨c, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩)
  exact ⟨A, A.property, fun x hx ↦ hAK (mem_univ (⟨x, hx⟩ : K))⟩

/-- If `P ≥ 0` and `F` are continuous on a compact set and `F` vanishes wherever `P` does, then for
every `ε > 0` there is `C ≥ 0` with `|F| ≤ ε + C P` on the set. -/
theorem IsCompact.exists_abs_le_add_mul {X 𝕜 : Type*} [TopologicalSpace X] [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {K : Set X}
    (hK : IsCompact K) {F P : X → 𝕜} (hF : ContinuousOn F K) (hP : ContinuousOn P K)
    (hP0 : ∀ x ∈ K, 0 ≤ P x) (hFP : ∀ x ∈ K, P x = 0 → F x = 0) {ε : 𝕜} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, |F x| ≤ ε + C * P x := by
  -- On the compact set where `|F| ≥ ε`, the function `P` is bounded below by some `m > 0`.
  obtain ⟨T, hT, hKT⟩ := continuousOn_iff_isClosed.mp hF.abs (Ici ε) isClosed_Ici
  have hmem {x : X} (hx : x ∈ K) : x ∈ T ↔ ε ≤ |F x| := by
    have h := Set.ext_iff.mp hKT x
    simp only [mem_inter_iff, mem_preimage, mem_Ici, hx, and_true] at h
    exact h.symm
  obtain ⟨m, hm, hmP⟩ := (hK.inter_right hT).exists_forall_le' (hP.mono inter_subset_left)
    (a := 0) fun x hx ↦ (hP0 x hx.1).lt_of_ne fun h ↦ by
      have h1 := (hmem hx.1).mp hx.2
      rw [hFP x hx.1 h.symm, abs_zero] at h1
      exact h1.not_gt hε
  obtain ⟨M, hM⟩ := hK.bddAbove_image hF.abs
  refine ⟨|M| / m, by positivity, fun x hx ↦ ?_⟩
  have hC : 0 ≤ |M| / m := by positivity
  by_cases hxε : ε ≤ |F x|
  · calc |F x| ≤ |M| := (hM (mem_image_of_mem _ hx)).trans (le_abs_self M)
      _ = |M| / m * m := (div_mul_cancel₀ _ hm.ne').symm
      _ ≤ |M| / m * P x := mul_le_mul_of_nonneg_left (hmP x ⟨hx, (hmem hx).mpr hxε⟩) hC
      _ ≤ ε + |M| / m * P x := le_add_of_nonneg_left hε.le
  · exact (not_le.mp hxε).le.trans (le_add_of_nonneg_right (mul_nonneg hC (hP0 x hx)))
