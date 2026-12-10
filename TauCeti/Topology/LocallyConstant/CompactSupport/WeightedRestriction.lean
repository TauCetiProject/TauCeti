/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.CompactSupport.OpenClosed
import Mathlib.Algebra.FiniteSupport.Basic

/-!
# Weighted restriction of compactly supported locally constant functions

Suppose the translates `e i '' U` of a clopen set `U` partition a space `X`. A test function can be
cut into finitely many pieces on these translates. Pulling the pieces back to `U` (by
`compactlySupported.congrLeftₗ`) and summing them with weights gives another test function on `U`
(`weightedSumRestrict`). A linear functional `Λ` with `w i • Λ (f ∘ e i) = Λ f` therefore
factors through this weighted restriction (`comp_weightedSumRestrict_of_equivariant`).

For theta integrals the pieces are the translates of the integral unimodular frames inside
the split frames. This is the clopen decomposition in the same-section factorization
`New.sameSectionPairs.exists_linear_factor` in
`grh/src/New/Determinant/Exchange/MatchingPartners.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
The Lean code is adapted from Tau Ceti pull request #51018 by sqrt-of-2.
-/

public noncomputable section

open Function Set

namespace LocallyConstant.compactlySupported

variable {R M X ι : Type*} [AddCommMonoid M] [TopologicalSpace X]

section Semiring

variable [Semiring R] [Module R M] {U : Set X} (hU : IsClopen U) (e : ι → X ≃ₜ X)
  (hdisj : Pairwise fun i j ↦ Disjoint (e i '' U) (e j '' U))
  (hcover : ∀ x : X, ∃ i, x ∈ e i '' U)

include hdisj in
/-- For `i ≠ j`, the inverse of the `j`th translation sends no point of `e i '' U` into `U`. -/
private theorem symm_apply_notMem_of_ne {i j : ι} (hij : i ≠ j) {u : X} (hu : u ∈ U) :
    (e j).symm (e i u) ∉ U := fun hmem ↦
  Set.disjoint_left.mp (hdisj hij) ⟨u, hu, rfl⟩ ⟨_, hmem, (e j).apply_symm_apply _⟩

include hdisj hcover in
/-- Only finitely many slices of a test function in a partition by translates of a clopen
set are nonzero. -/
theorem hasFiniteSupport_restrict_congrLeftₗ (f : compactlySupported R X M) :
    HasFiniteSupport fun i ↦ restrict R M hU.isClosed (congrLeftₗ R M (e i).symm f) := by
  classical
  obtain ⟨s, hs⟩ := (mem_compactlySupported.mp f.property).isCompact.elim_finite_subcover
    (fun i ↦ e i '' U) (fun i ↦ (e i).isOpenMap _ hU.isOpen)
    (fun x _ ↦ mem_iUnion.mpr (hcover x))
  refine s.finite_toSet.subset fun i hi ↦ ?_
  rw [mem_support] at hi
  have ⟨u, hu⟩ : ∃ u : U, f.val (e i u) ≠ 0 := by
    contrapose! hi
    exact compactlySupported.ext fun u ↦ by simp [hi u]
  have hx : e i u ∈ tsupport f.val := subset_closure (mem_support.mpr hu)
  obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp (hs hx)
  have hij : i = j := by
    by_contra h
    exact (Set.disjoint_left.mp (hdisj h)) ⟨u, u.property, rfl⟩ hjx
  exact hij ▸ hj

section Hausdorff

variable [T2Space X]

include hdisj hcover in
/-- Only finitely many slices, extended by zero and transported back to their translates, are
nonzero. -/
theorem hasFiniteSupport_congrLeftₗ_extendByZero_restrict (f : compactlySupported R X M) :
    HasFiniteSupport fun i ↦ congrLeftₗ R M (e i) (extendByZero R M hU.isOpen
      (restrict R M hU.isClosed (congrLeftₗ R M (e i).symm f))) :=
  -- `HasFiniteSupport g` is by definition `(support g).Finite`.
  Set.Finite.subset (hasFiniteSupport_restrict_congrLeftₗ hU e hdisj hcover f) fun i hi ↦
    mem_support.mpr fun h ↦ hi (by simp [h])

include hdisj hcover in
/-- Reassemble a test function from its restrictions to the disjoint translates. On each
translate extend the corresponding restriction by zero, transporting the extension from `U`. -/
theorem finsum_congrLeftₗ_extendByZero_restrict (f : compactlySupported R X M) :
    (∑ᶠ i, congrLeftₗ R M (e i) (extendByZero R M hU.isOpen
      (restrict R M hU.isClosed (congrLeftₗ R M (e i).symm f)))) = f := by
  refine compactlySupported.ext fun x ↦ ?_
  obtain ⟨i, u, hu, rfl⟩ := hcover x
  rw [finsum_apply (hasFiniteSupport_congrLeftₗ_extendByZero_restrict hU e hdisj hcover f),
    finsum_eq_single _ i fun j hji ↦ by simp [symm_apply_notMem_of_ne e hdisj hji.symm hu]]
  simp only [congrLeftₗ_apply, Homeomorph.symm_apply_apply]
  exact (extendByZero_apply_coe hU.isOpen _ ⟨u, hu⟩).trans (by simp)

end Hausdorff

end Semiring

variable [CommSemiring R] [Module R M] {U : Set X} (hU : IsClopen U) (e : ι → X ≃ₜ X)
  (hdisj : Pairwise fun i j ↦ Disjoint (e i '' U) (e j '' U))
  (hcover : ∀ x : X, ∃ i, x ∈ e i '' U)

/-- Restrict to each translate, pull back to `U`, and sum with the supplied weights.
The sum uses only the translates meeting the support of the input. -/
def weightedSumRestrict (w : ι → R) :
    compactlySupported R X M →ₗ[R] compactlySupported R U M where
  toFun f := ∑ᶠ i, w i • restrict R M hU.isClosed (congrLeftₗ R M (e i).symm f)
  map_add' f g := by
    simp only [map_add, smul_add]
    exact finsum_add_distrib
      (HasFiniteSupport.smul_right w
        (hasFiniteSupport_restrict_congrLeftₗ hU e hdisj hcover f))
      (HasFiniteSupport.smul_right w
        (hasFiniteSupport_restrict_congrLeftₗ hU e hdisj hcover g))
  map_smul' c f := by
    simp only [map_smul, smul_comm (w _) c, RingHom.id_apply]
    exact (smul_finsum' _ (HasFiniteSupport.smul_right w
      (hasFiniteSupport_restrict_congrLeftₗ hU e hdisj hcover f))).symm

/-- The weighted restriction is the weighted sum of the pulled-back restrictions. -/
theorem weightedSumRestrict_eq_finsum (w : ι → R) (f : compactlySupported R X M) :
    weightedSumRestrict hU e hdisj hcover w f =
      ∑ᶠ i, w i • restrict R M hU.isClosed (congrLeftₗ R M (e i).symm f) :=
  -- This is the definition of `weightedSumRestrict`.
  (rfl)

/-- Evaluate the weighted restriction at a point of the clopen set. -/
@[simp] theorem weightedSumRestrict_apply (w : ι → R) (f : compactlySupported R X M) (x : U) :
    (weightedSumRestrict hU e hdisj hcover w f : LocallyConstant U M) x =
      ∑ᶠ i, w i • f.val (e i x) := by
  have hw : HasFiniteSupport fun i ↦
      w i • restrict R M hU.isClosed (congrLeftₗ R M (e i).symm f) :=
    .smul_right w (hasFiniteSupport_restrict_congrLeftₗ hU e hdisj hcover f)
  rw [weightedSumRestrict_eq_finsum, finsum_apply hw]
  simp

section Hausdorff

variable [T2Space X]

/-- The weighted restriction of a function extended by zero from the `i`th translate is its
original value on `U`, scaled by the `i`th weight. -/
@[simp] theorem weightedSumRestrict_congrLeftₗ_extendByZero (w : ι → R) (i : ι)
    (g : compactlySupported R U M) :
    weightedSumRestrict hU e hdisj hcover w
      (congrLeftₗ R M (e i) (extendByZero R M hU.isOpen g)) = w i • g := by
  refine compactlySupported.ext fun x ↦ ?_
  simp only [weightedSumRestrict_apply, congrLeftₗ_apply, Submodule.coe_smul, smul_apply]
  rw [finsum_eq_single _ i fun j hji ↦ by simp [symm_apply_notMem_of_ne e hdisj hji x.property]]
  simp only [Homeomorph.symm_apply_apply, extendByZero_apply_coe]

variable {A : Type*} [AddCommMonoid A] [Module R A]

/-- Factorization through weighted restriction is equivalent to agreement on test functions
extended from individual translates. -/
theorem comp_weightedSumRestrict_eq_iff (w : ι → R) (L : compactlySupported R U M →ₗ[R] A)
    (Λ : compactlySupported R X M →ₗ[R] A) :
    L.comp (weightedSumRestrict hU e hdisj hcover w) = Λ ↔
      ∀ i g, w i • L g = Λ (congrLeftₗ R M (e i) (extendByZero R M hU.isOpen g)) := by
  refine ⟨fun h i g ↦ ?_, fun hΛ ↦ LinearMap.ext fun f ↦ ?_⟩
  · simpa using LinearMap.congr_fun h (congrLeftₗ R M (e i) (extendByZero R M hU.isOpen g))
  have hw : HasFiniteSupport fun i ↦
      w i • restrict R M hU.isClosed (congrLeftₗ R M (e i).symm f) :=
    .smul_right w (hasFiniteSupport_restrict_congrLeftₗ hU e hdisj hcover f)
  conv_rhs => rw [← finsum_congrLeftₗ_extendByZero_restrict hU e hdisj hcover f]
  rw [map_finsum Λ (hasFiniteSupport_congrLeftₗ_extendByZero_restrict hU e hdisj hcover f),
    LinearMap.comp_apply, weightedSumRestrict_eq_finsum, map_finsum L hw]
  simp only [map_smul, hΛ]

/-- A linear functional satisfying `w i • Λ (f ∘ e i) = Λ f` factors through weighted
restriction. The functional on the clopen set is `Λ` applied after extension by zero. -/
theorem comp_weightedSumRestrict_of_equivariant (w : ι → R)
    (Λ : compactlySupported R X M →ₗ[R] A)
    (hΛ : ∀ i f, w i • Λ (congrLeftₗ R M (e i).symm f) = Λ f) :
    (Λ.comp (extendByZero R M hU.isOpen)).comp (weightedSumRestrict hU e hdisj hcover w) = Λ := by
  refine (comp_weightedSumRestrict_eq_iff hU e hdisj hcover w _ _).mpr fun i g ↦ ?_
  have h := hΛ i (congrLeftₗ R M (e i) (extendByZero R M hU.isOpen g))
  -- Pulling back along `e i` undoes pushing forward along it.
  rw [← congrLeftₗ_symm, LinearEquiv.symm_apply_apply] at h
  simpa only [LinearMap.comp_apply] using h

end Hausdorff

end LocallyConstant.compactlySupported
