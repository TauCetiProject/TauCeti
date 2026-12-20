/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Path
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.Subpath
import Mathlib.Data.Fintype.Pi
import TauCeti.Topology.Path.Basic
import TauCeti.Topology.UnitInterval.Basic

/-!
# Arcs: ranges of injective paths

An *arc* from `x` to `y` is given by an injective path `γ : Path x y`, and its underlying set is
`Set.range γ`; no predicate for arcs is introduced. This file collects the calculus of arcs that
the theory of Jordan curves and of flows on surfaces uses to build arcs and Jordan curves out of
pieces.

In an arbitrary topological space:

* a subpath of an arc between two distinct parameters is an arc (`Path.injective_subpath`), so
  two distinct points of an arc are joined by an arc inside it
  (`Path.exists_injective_path_range_subset_of_mem_range`);
* a chain of arcs `γ 0, …, γ n`, from `c i` to `c (i + 1)`, in which consecutive arcs meet
  exactly at their common end and the others do not meet, concatenates to an arc from `c 0` to
  `c (n + 1)` whose range is the union of their ranges (`Path.exists_injective_path_of_chain`).
  Mathlib's `Path.concat` starts with a constant path, so it is never injective, and the
  statement is existential;
* a subset homeomorphic to the unit interval is an arc between the points corresponding to `0`
  and `1` (`Homeomorph.exists_injective_path_range_eq`).

In a Hausdorff space the range of a path is compact, hence closed, and the path traces a dense
part of it already on the open interval `(0, 1)`. An injective path is then a closed embedding of
the unit interval (Mathlib's `Continuous.isClosedEmbedding`), so a subset is an arc exactly when it
is homeomorphic to the unit interval (`Path.exists_injective_path_range_eq_iff`), and the range of
an arc is a closed one-dimensional disc whose boundary sphere is the pair of endpoints.

## Main declarations

* `Path.injective_subpath`: a subpath of an injective path between distinct parameters is
  injective.
* `Path.exists_injective_path_range_subset_of_mem_range`: two distinct points of an arc are joined
  by an arc inside it.
* `Path.exists_injective_path_of_chain`: a chain of arcs meeting only at consecutive common ends
  concatenates to an arc.
* `Homeomorph.exists_injective_path_range_eq`: a copy of the unit interval is an arc.
* `Path.exists_injective_path_range_eq_iff`: in a Hausdorff space, the arcs are the subsets
  homeomorphic to the unit interval.
* `Path.closure_image_Ioo`: the closure of the set traced by a path on `(0, 1)` is its range.
* `Path.exists_homeomorph_range_closedBall`: the range of an injective path is homeomorphic to the
  closed unit ball of a one-dimensional real normed space, by a homeomorphism carrying the
  endpoints onto the unit sphere.
-/

public section

open Function Metric Module Set

namespace Path

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-! ### Subarcs and chains of arcs -/

/-- **Subarcs.** The subpath of an injective path between two distinct parameters is injective. -/
theorem injective_subpath {γ : Path x y} (hγ : Injective γ) {s t : unitInterval} (hst : s ≠ t) :
    Injective (γ.subpath s t) :=
  hγ.comp (Set.Icc.convexComb_injective hst)

/-- Two distinct points of an arc are joined by an arc inside it: a subpath of the arc. -/
theorem exists_injective_path_range_subset_of_mem_range {γ : Path x y} (hγ : Injective γ)
    {p q : X} (hp : p ∈ range γ) (hq : q ∈ range γ) (hpq : p ≠ q) :
    ∃ δ : Path p q, Injective δ ∧ range δ ⊆ range γ := by
  obtain ⟨s, rfl⟩ := hp
  obtain ⟨t, rfl⟩ := hq
  refine ⟨γ.subpath s t, injective_subpath hγ fun hst ↦ hpq (congrArg γ hst), ?_⟩
  rw [range_subpath]
  exact image_subset_range _ _

/-- **Chains of arcs.** Let `γ 0, …, γ n` be injective paths, `γ i` from `c i` to `c (i + 1)`,
such that two consecutive ones meet exactly at their common end and two others do not meet. Then
there is an injective path from `c 0` to `c (n + 1)` whose range is the union of the ranges of the
`γ i`. The statement is existential because Mathlib's concatenation `Path.concat` starts with a
constant path, so it is never injective. -/
theorem exists_injective_path_of_chain {n : ℕ} (c : Fin (n + 2) → X)
    (γ : ∀ i : Fin (n + 1), Path (c i.castSucc) (c i.succ)) (hγ : ∀ i, Injective (γ i))
    (hmeet : ∀ i j : Fin (n + 1), i < j →
      range (γ i) ∩ range (γ j) = if (i : ℕ) + 1 = j then {c i.succ} else ∅) :
    ∃ γ' : Path (c 0) (c (Fin.last (n + 1))), Injective γ' ∧ range γ' = ⋃ i, range (γ i) := by
  induction n with
  | zero => exact ⟨γ 0, hγ 0, by ext; simp [Fin.exists_fin_one]⟩
  | succ n ih =>
    -- Concatenate the first `n + 1` arcs, then append the last one.
    obtain ⟨δ, hδ, hδr⟩ := ih (c ∘ Fin.castSucc) (fun i ↦ γ i.castSucc) (fun i ↦ hγ _)
      fun i j hij ↦ by
        have h := hmeet i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hij)
        simp only [Fin.val_castSucc] at h
        exact h
    -- Only the arc just before the last one meets it, at their common end.
    have hlast : range δ ∩ range (γ (Fin.last (n + 1))) = {c (Fin.last (n + 1)).castSucc} := by
      ext z
      simp only [hδr, iUnion_inter, mem_iUnion, mem_singleton_iff]
      constructor
      · rintro ⟨i, hi⟩
        rw [hmeet i.castSucc (Fin.last (n + 1)) (Fin.castSucc_lt_last i)] at hi
        split_ifs at hi with hin
        · obtain rfl : i = Fin.last n := Fin.ext (by simpa using hin)
          exact hi
        · exact absurd hi (notMem_empty z)
      · rintro rfl
        refine ⟨Fin.last n, ?_⟩
        rw [hmeet _ _ (Fin.castSucc_lt_last _)]
        split_ifs with h
        · exact mem_singleton _
        · exact absurd (by simp) h
    refine ⟨δ.trans (γ (Fin.last (n + 1))), injective_trans hδ (hγ _) hlast,
      (Path.trans_range _ _).trans ?_⟩
    rw [hδr, iUnion_fin_add_one_eq_iUnion_castSucc fun i ↦ range (γ i)]
    rfl

end Path

/-- **A copy of the unit interval is an arc.** A subset `A` homeomorphic to the unit interval is
the range of an injective path between the points corresponding to `0` and `1`, namely
`t ↦ e.symm t`. No separation hypothesis is needed. -/
theorem Homeomorph.exists_injective_path_range_eq {X : Type*} [TopologicalSpace X] {A : Set X}
    (e : A ≃ₜ unitInterval) :
    ∃ γ : Path (e.symm 0 : X) (e.symm 1), Injective γ ∧ range γ = A :=
  ⟨⟨⟨fun t ↦ e.symm t, continuous_subtypeVal.comp e.symm.continuous⟩, rfl, rfl⟩,
    Subtype.val_injective.comp e.symm.injective, by
      ext z
      refine ⟨?_, fun hz ↦ ⟨e ⟨z, hz⟩, by simp⟩⟩
      rintro ⟨t, rfl⟩
      exact (e.symm t).property⟩

namespace Path

variable {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X}

/-! ### Arcs in Hausdorff spaces -/

/-- **Arcs are the copies of the unit interval.** In a Hausdorff space a subset is the range of an
injective path exactly when it is homeomorphic to the unit interval: an injective path from the
compact unit interval is a closed embedding. -/
theorem exists_injective_path_range_eq_iff {A : Set X} :
    (∃ (x y : X) (γ : Path x y), Injective γ ∧ range γ = A) ↔ Nonempty (A ≃ₜ unitInterval) := by
  constructor
  · rintro ⟨x, y, γ, hγ, rfl⟩
    exact ⟨(γ.continuous.isClosedEmbedding hγ).isEmbedding.toHomeomorph.symm⟩
  · rintro ⟨e⟩
    exact ⟨_, _, e.exists_injective_path_range_eq⟩

/-- The closure of the set traced by a path in a Hausdorff space on the open interval `(0, 1)` is
the whole range of the path. -/
theorem closure_image_Ioo (γ : Path x y) : closure (γ '' Ioo 0 1) = range γ := by
  refine (closure_minimal (image_subset_range _ _)
    (isCompact_range γ.continuous).isClosed).antisymm ?_
  have h : closure (Ioo 0 1 : Set unitInterval) = univ := by
    rw [closure_Ioo zero_ne_one, unitInterval.univ_eq_Icc]
  rw [← image_univ, ← h]
  exact image_closure_subset_closure_image γ.continuous

/-- **An arc is a closed one-dimensional disc.** The range of an injective path in a Hausdorff
space is homeomorphic to the closed unit ball of a one-dimensional real normed space, by a
homeomorphism carrying the two endpoints of the path onto the unit sphere. -/
theorem exists_homeomorph_range_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : Path x y} (hγ : Injective γ) (hE : finrank ℝ E = 1) :
    ∃ e : range γ ≃ₜ closedBall (0 : E) 1,
      ∀ z : range γ, (z : X) ∈ ({x, y} : Set X) ↔ ‖(e z : E)‖ = 1 := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  -- `t ↦ 2 * t - 1` carries the unit interval onto `[-1, 1]`, the closed unit ball of `ℝ`.
  let e₀ : unitInterval ≃ₜ closedBall (0 : E) 1 :=
    ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm.trans
      (Homeomorph.setCongr (by rw [Real.closedBall_eq_Icc]; norm_num))).trans
      (TauCeti.closedBallHomeomorphOfFinrankEq (by rw [finrank_self, hE]))
  have he₀ (t : unitInterval) : ‖(e₀ t : E)‖ = 1 ↔ t = 0 ∨ t = 1 := by
    simp only [e₀, Homeomorph.trans_apply, TauCeti.coe_closedBallHomeomorphOfFinrankEq_apply,
      ContinuousLinearEquiv.norm_unitBallHomeomorph_eq_one_iff]
    -- `Homeomorph.setCongr` does not move points.
    change ‖((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm t : ℝ)‖ = 1 ↔ _
    rw [iccHomeoI_symm_apply_coe, Real.norm_eq_abs, abs_eq zero_le_one]
    constructor
    · rintro (h | h)
      · exact Or.inr (Subtype.ext (show (t : ℝ) = 1 by linarith))
      · exact Or.inl (Subtype.ext (show (t : ℝ) = 0 by linarith))
    · rintro (rfl | rfl) <;> norm_num
  let h := (γ.continuous.isClosedEmbedding hγ).isEmbedding.toHomeomorph
  refine ⟨h.symm.trans e₀, fun z ↦ ?_⟩
  obtain ⟨t, rfl⟩ := h.surjective z
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, he₀]
  -- The homeomorphism onto the range of the embedding `γ` is `γ`, by definition.
  change γ t ∈ ({x, y} : Set X) ↔ _
  have h0 : γ t = x ↔ t = 0 := (show γ t = x ↔ γ t = γ 0 by rw [Path.source]).trans hγ.eq_iff
  have h1 : γ t = y ↔ t = 1 := (show γ t = y ↔ γ t = γ 1 by rw [Path.target]).trans hγ.eq_iff
  rw [mem_insert_iff, mem_singleton_iff, h0, h1]

end Path

end
