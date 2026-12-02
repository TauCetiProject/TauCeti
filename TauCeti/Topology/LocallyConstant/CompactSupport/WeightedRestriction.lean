/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Topology.LocallyConstant.CompactSupport.OpenClosed
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Weighted restriction of compactly supported locally constant functions

Suppose a clopen set has translates that partition a space. A test function can be cut into
finitely many pieces on these translates. Pulling the pieces back and summing them with
weights gives another test function on the clopen set. A linear functional transforming
by the inverse weights under pullback therefore factors through this weighted restriction.

For theta integrals the pieces are the translates of the integral unimodular frames inside
the split frames. This is the clopen decomposition in the same-section factorization
`New.Exchange.exists_linear_factor` in `New/Determinant/Exchange/MatchingPartners.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
-/

public noncomputable section

open Function Set

namespace LocallyConstant.compactlySupported

variable {R M X Y ι : Type*} [AddCommMonoid M] [TopologicalSpace X] [TopologicalSpace Y]

section Semiring

variable [Semiring R] [Module R M]

/-- Pull a compactly supported locally constant function back along a homeomorphism. -/
def comapHomeomorph (e : X ≃ₜ Y) : compactlySupported R Y M →ₗ[R] compactlySupported R X M :=
  (LocallyConstant.comapₗ R ⟨e, e.continuous⟩).restrict fun _ hf ↦
    mem_compactlySupported.mpr ((mem_compactlySupported.mp hf).comp_isClosedEmbedding
      e.isClosedEmbedding)

/-- Pullback along a homeomorphism evaluates by composition. -/
@[simp] theorem comapHomeomorph_apply (e : X ≃ₜ Y) (f : compactlySupported R Y M) (x : X) :
    (comapHomeomorph e f : LocallyConstant X M) x = f.val (e x) := by
  simp [comapHomeomorph]

variable {U : Set X} (hU : IsClopen U) (e : ι → X ≃ₜ X)
  (hdisj : Pairwise fun i j ↦ Disjoint (e i '' U) (e j '' U))
  (hcover : ∀ x : X, ∃ i, x ∈ e i '' U)

include hdisj hcover in
/-- Only finitely many slices of a test function in a partition by translates of a clopen
set are nonzero. The finiteness is uniform over the points of the clopen set. -/
theorem finite_support_restrict_comapHomeomorph (f : compactlySupported R X M) :
    (support fun i ↦ restrict R M hU.isClosed (comapHomeomorph (e i) f)).Finite := by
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
/-- Reassemble a test function from its restrictions to the disjoint translates. On each
translate extend the corresponding restriction by zero, transporting the extension from `U`. -/
theorem finsum_comapHomeomorph_extendByZero_restrict (f : compactlySupported R X M) :
    (∑ᶠ i, comapHomeomorph (e i).symm
      (extendByZero R M hU.isOpen (restrict R M hU.isClosed (comapHomeomorph (e i) f)))) = f := by
  let p (i : ι) := restrict R M hU.isClosed (comapHomeomorph (e i) f)
  let q (i : ι) := comapHomeomorph (e i).symm (extendByZero R M hU.isOpen (p i))
  have hqp : support q ⊆ support p := fun i hi ↦ mem_support.mpr fun h ↦ hi (by simp [q, h])
  have hq : (support q).Finite :=
    (finite_support_restrict_comapHomeomorph hU e hdisj hcover f).subset hqp
  refine compactlySupported.ext fun x ↦ ?_
  obtain ⟨i, u, hu, rfl⟩ := hcover x
  let ev : compactlySupported R X M →+ M :=
    (LocallyConstant.evalAddMonoidHom (e i u)).comp (Submodule.subtype _).toAddMonoidHom
  calc
    (∑ᶠ j, q j).val (e i u) = ∑ᶠ j, (q j).val (e i u) := ev.map_finsum hq
    _ = (q i).val (e i u) := finsum_eq_single _ i fun j hji ↦ by
      have hj : (e j).symm (e i u) ∉ U := fun hmem ↦
        (Set.disjoint_left.mp (hdisj hji)) ⟨_, hmem, (e j).apply_symm_apply _⟩ ⟨u, hu, rfl⟩
      simp [q, hj]
    _ = f.val (e i u) := by
      simp only [q, comapHomeomorph_apply, Homeomorph.symm_apply_apply]
      exact (extendByZero_apply_coe hU.isOpen (p i) ⟨u, hu⟩).trans (by simp [p])

end Hausdorff

end Semiring

variable [CommSemiring R] [Module R M] {U : Set X} (hU : IsClopen U) (e : ι → X ≃ₜ X)
  (hdisj : Pairwise fun i j ↦ Disjoint (e i '' U) (e j '' U))
  (hcover : ∀ x : X, ∃ i, x ∈ e i '' U)

include hdisj hcover in
private theorem finite_support_smul_restrict_comapHomeomorph (w : ι → R)
    (f : compactlySupported R X M) :
    (support fun i ↦ w i • restrict R M hU.isClosed (comapHomeomorph (e i) f)).Finite :=
  (finite_support_restrict_comapHomeomorph hU e hdisj hcover f).subset
    fun i hi ↦ mem_support.mpr fun h ↦ hi (by simp [h])

/-- Restrict to each translate, pull back to `U`, and sum with the supplied weights.
The sum uses only the translates meeting the support of the input. -/
def weightedSumRestrict (w : ι → R) :
    compactlySupported R X M →ₗ[R] compactlySupported R U M where
  toFun f := ∑ᶠ i, w i • restrict R M hU.isClosed (comapHomeomorph (e i) f)
  map_add' f g := by
    simp only [map_add, smul_add]
    exact finsum_add_distrib (finite_support_smul_restrict_comapHomeomorph hU e hdisj hcover w f)
      (finite_support_smul_restrict_comapHomeomorph hU e hdisj hcover w g)
  map_smul' c f := by
    simp only [map_smul, smul_comm (w _) c, RingHom.id_apply]
    exact (smul_finsum' _ (finite_support_smul_restrict_comapHomeomorph hU e hdisj hcover w f)).symm

/-- Evaluate the weighted restriction at a point of the clopen set. -/
@[simp] theorem weightedSumRestrict_apply (w : ι → R) (f : compactlySupported R X M) (x : U) :
    (weightedSumRestrict hU e hdisj hcover w f : LocallyConstant U M) x =
      ∑ᶠ i, w i • f.val (e i x) := by
  let ev : compactlySupported R U M →+ M :=
    (LocallyConstant.evalAddMonoidHom x).comp (Submodule.subtype _).toAddMonoidHom
  simpa [weightedSumRestrict, ev] using
    ev.map_finsum (finite_support_smul_restrict_comapHomeomorph hU e hdisj hcover w f)

section Hausdorff

variable [T2Space X]

/-- The weighted restriction of a function extended by zero from the `i`th translate is its
original value on `U`, scaled by the `i`th weight. -/
@[simp] theorem weightedSumRestrict_comapHomeomorph_symm_extendByZero (w : ι → R) (i : ι)
    (g : compactlySupported R U M) :
    weightedSumRestrict hU e hdisj hcover w
      (comapHomeomorph (e i).symm (extendByZero R M hU.isOpen g)) = w i • g := by
  refine compactlySupported.ext fun x ↦ ?_
  simp only [weightedSumRestrict_apply, comapHomeomorph_apply, Submodule.coe_smul, smul_apply]
  rw [finsum_eq_single _ i]
  · simp only [Homeomorph.symm_apply_apply, extendByZero_apply_coe]
  · intro j hji
    have hj : (e i).symm (e j x) ∉ U := fun hmem ↦
      (Set.disjoint_left.mp (hdisj hji.symm)) ⟨_, hmem, (e i).apply_symm_apply _⟩
        ⟨x, x.property, rfl⟩
    simp [hj]

variable {A : Type*} [AddCommMonoid A] [Module R A]

/-- Factorization through weighted restriction is equivalent to agreement on test functions
extended from individual translates. -/
theorem comp_weightedSumRestrict_eq_iff (w : ι → R) (L : compactlySupported R U M →ₗ[R] A)
    (Λ : compactlySupported R X M →ₗ[R] A) :
    L.comp (weightedSumRestrict hU e hdisj hcover w) = Λ ↔
      ∀ i g, w i • L g = Λ (comapHomeomorph (e i).symm (extendByZero R M hU.isOpen g)) := by
  refine ⟨fun h i g ↦ ?_, fun hΛ ↦ LinearMap.ext fun f ↦ ?_⟩
  · simpa using LinearMap.congr_fun h
      (comapHomeomorph (e i).symm (extendByZero R M hU.isOpen g))
  let p (i : ι) := restrict R M hU.isClosed (comapHomeomorph (e i) f)
  let q (i : ι) := comapHomeomorph (e i).symm (extendByZero R M hU.isOpen (p i))
  have hp : (support p).Finite := finite_support_restrict_comapHomeomorph hU e hdisj hcover f
  have hq : (support q).Finite := hp.subset fun i hi ↦
    mem_support.mpr fun h ↦ hi (by simp [q, h])
  have hw : (support fun i ↦ w i • p i).Finite :=
    finite_support_smul_restrict_comapHomeomorph hU e hdisj hcover w f
  simp only [LinearMap.comp_apply, weightedSumRestrict]
  calc
    L (∑ᶠ i, w i • p i) = ∑ᶠ i, L (w i • p i) := L.toAddMonoidHom.map_finsum hw
    _ = ∑ᶠ i, Λ (q i) := by simp only [map_smul, hΛ, q]
    _ = Λ f := by
      have hmap := Λ.toAddMonoidHom.map_finsum hq
      simp only [LinearMap.toAddMonoidHom_coe] at hmap
      rw [← hmap, finsum_comapHomeomorph_extendByZero_restrict hU e hdisj hcover f]

/-- A linear functional satisfying `w i • Λ (f ∘ e i) = Λ f` factors through weighted
restriction. The functional on the clopen set is `Λ` applied after extension by zero. -/
theorem comp_weightedSumRestrict_of_equivariant (w : ι → R) (Λ : compactlySupported R X M →ₗ[R] A)
    (hΛ : ∀ i f, w i • Λ (comapHomeomorph (e i) f) = Λ f) :
    (Λ.comp (extendByZero R M hU.isOpen)).comp (weightedSumRestrict hU e hdisj hcover w) = Λ := by
  refine (comp_weightedSumRestrict_eq_iff hU e hdisj hcover w _ _).mpr fun i g ↦ ?_
  have hpull : comapHomeomorph (e i) (comapHomeomorph (e i).symm (extendByZero R M hU.isOpen g)) =
      extendByZero R M hU.isOpen g := compactlySupported.ext fun x ↦ by simp
  simpa only [LinearMap.comp_apply, hpull] using
    hΛ i (comapHomeomorph (e i).symm (extendByZero R M hU.isOpen g))

end Hausdorff

end LocallyConstant.compactlySupported
