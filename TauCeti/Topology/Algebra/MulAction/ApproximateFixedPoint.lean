/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.UrysohnsLemma

/-!
# Approximate fixed points of actions on compact spaces

Let a monoid `M` act by continuous maps on a compact Hausdorff space `X`. The action has a fixed
point as soon as it has approximate ones: for every finite `S ⊆ M`, every continuous
`φ : X → ℝⁿ` and every `ε > 0`, a point `x` with `‖φ (g • x) - φ x‖ ≤ ε` for all `g ∈ S`. No
topology on `M` is involved.

## Main results

* `MulAction.nonempty_fixedPoints_iff_forall_exists_norm_sub_le`: fixed points exist exactly when
  approximate fixed points do.

## References

* A. S. Kechris, V. G. Pestov, S. Todorčević, *Fraïssé limits, Ramsey theory, and topological
  dynamics of automorphism groups*, Geom. Funct. Anal. 15 (2005), Lemma 4.1.
-/

public section

namespace MulAction

variable {M X : Type*} [Monoid M] [MulAction M X] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ContinuousConstSMul M X]

/-- **An action on a compact Hausdorff space has a fixed point exactly when it has approximate
fixed points**, tested on finitely many elements of the monoid and one continuous map to `ℝⁿ`
(Kechris–Pestov–Todorčević, Lemma 4.1). -/
theorem nonempty_fixedPoints_iff_forall_exists_norm_sub_le :
    (fixedPoints M X).Nonempty ↔ ∀ (S : Finset M) (n : ℕ) (φ : C(X, Fin n → ℝ)) (ε : ℝ), 0 < ε →
      ∃ x, ∀ g ∈ S, ‖φ (g • x) - φ x‖ ≤ ε := by
  classical
  refine ⟨fun ⟨x, hx⟩ S n φ ε hε => ⟨x, fun g _ => by simpa [hx g] using hε.le⟩, fun h => ?_⟩
  -- the points moved by `g` by at most `ε`, as seen by the function `f`
  let C : M × C(X, ℝ) × {ε : ℝ // 0 < ε} → Set X := fun i =>
    {x | |i.2.1 (i.1 • x) - i.2.1 x| ≤ i.2.2}
  have hC : ∀ i, IsClosed (C i) := fun i => isClosed_le
    (((i.2.1.continuous.comp (continuous_const_smul i.1)).sub i.2.1.continuous).abs)
    continuous_const
  -- finitely many of these conditions are one instance of the hypothesis
  have hfin : ∀ u : Finset (M × C(X, ℝ) × {ε : ℝ // 0 < ε}), (⋂ i ∈ u, C i).Nonempty := by
    intro u
    obtain ⟨ε, hε, hεu⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ u, ε ≤ i.2.2 := by
      induction u using Finset.induction_on with
      | empty => exact ⟨1, one_pos, by simp⟩
      | insert i u _ ih =>
        obtain ⟨ε, hε, hu⟩ := ih
        refine ⟨min i.2.2 ε, lt_min i.2.2.property hε, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hu j hj)
    obtain ⟨x, hx⟩ := h (u.image Prod.fst) u.card
      ⟨fun x k => (u.equivFin.symm k).val.2.1 x, by fun_prop⟩ ε hε
    refine ⟨x, Set.mem_iInter₂.2 fun i hi => ?_⟩
    have := (norm_le_pi_norm _ (u.equivFin ⟨i, hi⟩)).trans
      (hx i.1 (Finset.mem_image_of_mem _ hi))
    simpa [C] using this.trans (hεu i hi)
  obtain ⟨x, -, hx⟩ := isCompact_univ.inter_iInter_nonempty C hC
    fun u => by simpa only [Set.univ_inter] using hfin u
  refine ⟨x, fun g => by_contra fun hne => ?_⟩
  -- continuous functions separate the points of `X`
  obtain ⟨f, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := g • x)) (isClosed_singleton (x := x))
    (Set.disjoint_singleton.2 hne)
  have hf : |f (g • x) - f x| ≤ 1 / 2 := Set.mem_iInter.1 hx (g, f, ⟨1 / 2, by norm_num⟩)
  rw [h0 rfl, h1 rfl] at hf
  norm_num at hf

end MulAction
