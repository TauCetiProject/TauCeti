/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.Centralizer
public import TauCeti.RepresentationTheory.Quiver.GradedPair.Standard
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Block coordinates of commuting lowering operators

Let `N` be the standard raising operator of a multisegment `m`, acting on the basis vectors
`e(i, a)` of the standard space by `e(i, a) ↦ e(i, a + 1)`. This file computes the
opposite-degree centralizer of `N`: the lowering operators `L` of degree `-1` with `N L = L N`.

For a source occurrence `j` with interval `[t, u]` and a target occurrence `i` with interval
`[s, v]`, the block of such an `L` from `j` to `i` is a single scalar times the shift
`e(j, a) ↦ e(i, a - 1)` when `[s, v]` precedes `[t, u]`, that is `s < t ≤ v + 1 ≤ u`
(`TauCeti.IntInterval.Precedes`), and it is zero otherwise. Every allowed *ordered occurrence
pair* carries its own independent scalar, even when its intervals agree with those of another
pair. Thus the centralizer is linearly equivalent to the space of complex functions on the
allowed pairs.

## Main definitions

* `TauCeti.Multisegment.standardCoord`: the coordinate functional of a label `(i, a)` of the
  standard space, zero for an invalid label.
* `TauCeti.Multisegment.standardBlock`: the block operator `e(j, a) ↦ e(i, a - 1)` from the
  occurrence `j` to the occurrence `i`.
* `TauCeti.Multisegment.PrecedesPair`: the allowed ordered pairs of occurrences.
* `TauCeti.Multisegment.centralizerCoeffEquiv`: the linear equivalence between the centralizer of
  the standard raising pair and the functions on allowed pairs.

## Main results

* `TauCeti.Multisegment.standardBlock_mem_centralizer`: the block operator of an allowed pair
  commutes with the standard raising operator.
* `TauCeti.Multisegment.standardCoord_apply_standardVector_eq`: a coefficient of a commuting
  lowering operator is constant along the overlap of its two blocks, and vanishes unless the pair
  of blocks is allowed.
* `TauCeti.Multisegment.standardCoord_apply_standardVector_of_mem_centralizer`: at every cut, a
  matrix entry of a commuting lowering operator is the coefficient of its occurrence pair when
  that pair is allowed, and zero otherwise.
* `TauCeti.Multisegment.finrank_centralizer_standardPair_up`: the centralizer has dimension the
  number of allowed occurrence pairs; `centralizer_standardPair_up_eq_bot_iff` characterizes
  when it is zero.

## Implementation notes

Write the coefficient of `L` at `(i, a - 1)` on `e(j, a)` as a function of `a`, extended by zero.
Comparing coefficients in `N L = L N` shows that it is constant in `a` across the overlap of the
two blocks. At the two ends of the overlap it vanishes unless `s < t` and `v < u`, and it is
supported where `t ≤ a ≤ v + 1`.

## References

* C. Mœglin, J.-L. Waldspurger, *Sur l'involution de Zelevinski*, J. reine angew. Math. 372
  (1986), 136–177, §II.1 and Lemme II.4, pp. 160–161.
* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, §3.1.
-/

public section

open Module

namespace TauCeti

namespace Multisegment

variable {m : Multisegment}

/-! ### Coordinates in the standard basis -/

variable (m) in
open Classical in
/-- The coordinate functional of the label `(i, a)` in the standard basis of `m`, and the zero
functional when `a` lies outside the `i`-th interval. -/
noncomputable def standardCoord (i : Fin m.card) (a : ℤ) :
    (standardSpace m).Carrier →ₗ[ℂ] ℂ :=
  if h : a ∈ occurrenceInterval m i then (standardBasis m).coord (StandardIndex.mk i a h) else 0

theorem standardCoord_of_mem {i : Fin m.card} {a : ℤ} (h : a ∈ occurrenceInterval m i) :
    standardCoord m i a = (standardBasis m).coord (StandardIndex.mk i a h) := by
  simp [standardCoord, h]

@[simp]
theorem standardCoord_of_notMem {i : Fin m.card} {a : ℤ} (h : a ∉ occurrenceInterval m i) :
    standardCoord m i a = 0 := by
  simp [standardCoord, h]

/-- The coordinate of the label `(i, a)` of a standard vector `standardVector m j b` is `1` when
the two labels agree and are valid, and `0` otherwise. -/
theorem standardCoord_standardVector (i j : Fin m.card) (a b : ℤ) :
    standardCoord m i a (standardVector m j b) =
      if j = i ∧ b = a ∧ a ∈ occurrenceInterval m i then 1 else 0 := by
  by_cases ha : a ∈ occurrenceInterval m i
  · by_cases hb : b ∈ occurrenceInterval m j
    · rw [standardCoord_of_mem ha, standardVector_of_mem hb, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_apply]
      simp only [Sigma.subtype_ext_iff, StandardIndex.fst_mk, StandardIndex.coe_snd_mk, ha,
        and_true]
    · rw [standardVector_of_notMem hb, map_zero, eq_comm, ite_eq_right_iff]
      rintro ⟨rfl, rfl, -⟩
      exact absurd ha hb
  · simp [ha]

/-- The coordinate of a valid label of its own standard vector is `1`. -/
@[simp]
theorem standardCoord_standardVector_self {i : Fin m.card} {a : ℤ}
    (h : a ∈ occurrenceInterval m i) : standardCoord m i a (standardVector m i a) = 1 := by
  simp [standardCoord_standardVector, h]

/-- A vector of the degree-`a` piece has zero coordinates at the labels of other degrees. -/
theorem standardCoord_eq_zero_of_mem_grade {v : (standardSpace m).Carrier} {a b : ℤ}
    (hv : v ∈ (standardSpace m).grade a) (hb : b ≠ a) (i : Fin m.card) :
    standardCoord m i b v = 0 := by
  by_cases h : b ∈ occurrenceInterval m i
  · rw [standardCoord_of_mem h, Basis.coord_apply]
    exact mem_grade_standardSpace_iff.1 hv _ (by rwa [StandardIndex.coe_snd_mk])
  · simp [h]

/-- Vectors of the standard space with equal coordinates at all labels are equal. -/
theorem ext_standardCoord {v w : (standardSpace m).Carrier}
    (h : ∀ i a, standardCoord m i a v = standardCoord m i a w) : v = w :=
  (standardBasis m).ext_elem fun x ↦ by
    simpa only [standardCoord_of_mem x.mem_occurrenceInterval, Basis.coord_apply,
      StandardIndex.mk_fst_snd] using h x.1 x.2

/-- The coordinate at `(i, a)` of the image of `v` under the standard raising operator is the
coordinate of `v` at `(i, a - 1)`, for a valid label `(i, a)`. -/
theorem standardCoord_standardPair_up_operator (i : Fin m.card) (a : ℤ)
    (v : (standardSpace m).Carrier) :
    standardCoord m i a ((standardPair m .up).operator v) =
      if a ∈ occurrenceInterval m i then standardCoord m i (a - 1) v else 0 := by
  by_cases ha : a ∈ occurrenceInterval m i
  · rw [ite_eq_left ha]
    have key : (standardCoord m i a).comp (standardPair m .up).operator =
        standardCoord m i (a - 1) := (standardBasis m).ext fun x ↦ by
      rw [LinearMap.comp_apply, standardPair_operator_standardBasis, StepDirection.step_up,
        standardBasis_eq_standardVector, standardCoord_standardVector,
        standardCoord_standardVector]
      by_cases hxi : x.1 = i
      · subst hxi
        have hx := NonemptyInterval.mem_def.1 x.mem_occurrenceInterval
        have ha' := NonemptyInterval.mem_def.1 ha
        simp only [true_and, NonemptyInterval.mem_def]
        split_ifs <;> first | rfl | omega
      · simp [hxi]
    exact LinearMap.congr_fun key v
  · simp [ha]

/-! ### Block operators -/

variable (m) in
open Classical in
/-- The block operator from the source occurrence `j` to the target occurrence `i`: it sends the
basis vector of `(j, a)` to the standard vector of `(i, a - 1)`, which is zero when `a - 1` lies
outside the `i`-th interval, and kills the basis vectors of all other occurrences. -/
noncomputable def standardBlock (i j : Fin m.card) : Module.End ℂ (standardSpace m).Carrier :=
  (standardBasis m).constr ℂ fun x ↦ if x.1 = j then standardVector m i (x.2 - 1) else 0

open Classical in
/-- On a valid label `(k, a)` the block operator from `j` to `i` gives the standard vector of
`(i, a - 1)` when `k = j`, and zero otherwise. -/
theorem standardBlock_standardVector (i j : Fin m.card) {k : Fin m.card} {a : ℤ}
    (h : a ∈ occurrenceInterval m k) :
    standardBlock m i j (standardVector m k a) =
      if k = j then standardVector m i (a - 1) else 0 := by
  simp only [standardVector_of_mem h, standardBlock, Basis.constr_basis, StandardIndex.fst_mk,
    StandardIndex.coe_snd_mk]

/-- The block operator from `j` to `i` lowers degree by one. -/
theorem isHomogeneous_standardBlock (i j : Fin m.card) :
    LinearMap.IsHomogeneous (standardBlock m i j) (standardSpace m).grade
      (standardSpace m).grade (-1) := by
  have hgrade : (standardSpace m).grade =
      fun a ↦ Submodule.span ℂ (Set.range fun k ↦ standardVector m k a) :=
    funext (grade_standardSpace m)
  rw [hgrade, LinearMap.isHomogeneous_span_iff]
  rintro a _ ⟨k, rfl⟩
  dsimp only
  by_cases h : a ∈ occurrenceInterval m k
  · rw [standardBlock_standardVector i j h]
    split_ifs
    · exact Submodule.subset_span ⟨i, by rw [sub_eq_add_neg]⟩
    · exact zero_mem _
  · rw [standardVector_of_notMem h, map_zero]
    exact zero_mem _

/-- The block operator of an allowed pair commutes with the standard raising operator. -/
theorem commute_standardBlock {i j : Fin m.card}
    (h : (occurrenceInterval m i).Precedes (occurrenceInterval m j)) :
    Commute (standardBlock m i j) (standardPair m .up).operator := by
  suffices hk : ∀ k a, a ∈ occurrenceInterval m k →
      standardBlock m i j ((standardPair m .up).operator (standardVector m k a)) =
        (standardPair m .up).operator (standardBlock m i j (standardVector m k a)) from
    (standardBasis m).ext fun x ↦ by
      rw [standardBasis_eq_standardVector, mul_apply_eq_comp, mul_apply_eq_comp]
      exact hk x.1 x.2 x.mem_occurrenceInterval
  intro k a hka
  rw [standardPair_operator_standardVector .up hka, StepDirection.step_up,
    standardBlock_standardVector i j hka]
  rw [IntInterval.precedes_def] at h
  have hka' := NonemptyInterval.mem_def.1 hka
  by_cases hkj : k = j
  · subst hkj
    rw [ite_eq_left rfl]
    by_cases hu : a + 1 ∈ occurrenceInterval m k
    · rw [standardBlock_standardVector i k hu, ite_eq_left rfl, add_sub_cancel_right]
      by_cases hv : a - 1 ∈ occurrenceInterval m i
      · rw [standardPair_operator_standardVector .up hv, StepDirection.step_up, sub_add_cancel]
      · -- Then `a - 1` lies past the end of the target block, and so does `a`.
        rw [standardVector_of_notMem hv, map_zero, standardVector_eq_zero_iff]
        rw [NonemptyInterval.mem_def] at hv ⊢
        omega
    · -- Past the end of the source block, the target block has ended as well.
      rw [standardVector_of_notMem hu, map_zero]
      by_cases hv : a - 1 ∈ occurrenceInterval m i
      · rw [standardPair_operator_standardVector .up hv, StepDirection.step_up, sub_add_cancel,
          eq_comm, standardVector_eq_zero_iff]
        rw [NonemptyInterval.mem_def] at hu ⊢
        omega
      · rw [standardVector_of_notMem hv, map_zero]
  · rw [ite_eq_right hkj, map_zero]
    by_cases hu : a + 1 ∈ occurrenceInterval m k
    · rw [standardBlock_standardVector i j hu, ite_eq_right hkj]
    · rw [standardVector_of_notMem hu, map_zero]

/-- The block operator of an allowed pair lies in the centralizer of the standard raising pair. -/
theorem standardBlock_mem_centralizer {i j : Fin m.card}
    (h : (occurrenceInterval m i).Precedes (occurrenceInterval m j)) :
    standardBlock m i j ∈ (standardPair m .up).centralizer :=
  GradedPair.mem_centralizer_iff.2
    ⟨by simpa only [StepDirection.step_up] using isHomogeneous_standardBlock i j,
      commute_standardBlock h⟩

/-! ### Coefficients of commuting operators -/

/-- A function on the integers which is invariant under the step `a ↦ a + 1` throughout the
window `[lo, hi]` is constant on that window. -/
private theorem eq_of_forall_eq_add_one {φ : ℤ → ℂ} {lo hi : ℤ}
    (h : ∀ a, lo ≤ a → a < hi → φ a = φ (a + 1)) {a : ℤ} (hlo : lo ≤ a) (hhi : a ≤ hi) :
    φ a = φ lo := by
  induction a, hlo using Int.leInduction with
  | base => rfl
  | succ a ha ih => rw [← h a ha (by omega), ih (by omega)]

/-- The coefficient of a commuting lowering operator `L` at `(i, a - 1)` on the standard vector of
`(j, a)` is the same at `a` and at `a + 1` across the overlap of the two blocks. -/
private theorem standardCoord_apply_standardVector_add_one
    {L : Module.End ℂ (standardSpace m).Carrier} (hL : L ∈ (standardPair m .up).centralizer)
    {i j : Fin m.card} {a : ℤ}
    (hj : a ∈ occurrenceInterval m j) (hi : a ∈ occurrenceInterval m i) :
    standardCoord m i (a - 1) (L (standardVector m j a)) =
      standardCoord m i (a + 1 - 1) (L (standardVector m j (a + 1))) := by
  have hN := standardPair_operator_standardVector .up hj
  rw [StepDirection.step_up] at hN
  rw [add_sub_cancel_right, ← hN, GradedPair.apply_operator_of_mem_centralizer hL,
    standardCoord_standardPair_up_operator, ite_eq_left hi]

/-- A function on the integers which vanishes outside `[t, u] ∩ [s + 1, v + 1]` and is invariant
under the step `b ↦ b + 1` at every `b ∈ [t, u] ∩ [s, v]` is constant on `[t, v + 1]` when
`s < t ≤ v + 1 ≤ u`, and vanishes identically otherwise. -/
private theorem eq_ite_of_forall_eq_add_one {φ : ℤ → ℂ} {s v t u : ℤ}
    (hsupp : ∀ b, φ b ≠ 0 → (t ≤ b ∧ b ≤ u) ∧ s ≤ b - 1 ∧ b - 1 ≤ v)
    (hstep : ∀ b, t ≤ b → b ≤ u → s ≤ b → b ≤ v → φ b = φ (b + 1)) (a : ℤ) :
    φ a = if (s < t ∧ t ≤ v + 1 ∧ v < u) ∧ (t ≤ a ∧ a ≤ u) ∧ s ≤ a - 1 ∧ a - 1 ≤ v then φ t
      else 0 := by
  -- `φ` is constant on the window `[max s t, min u v + 1]`.
  have hconst : ∀ b, max s t ≤ b → b ≤ min u v + 1 → φ b = φ (max s t) := fun b ↦
    eq_of_forall_eq_add_one fun c hc hc' ↦ hstep c (by omega) (by omega) (by omega) (by omega)
  split_ifs with h
  · rw [hconst a (by omega) (by omega), max_eq_right (by omega)]
  · -- If `φ a ≠ 0` then `a` lies in the window, at one of whose ends `φ` vanishes: at `s` when
    -- `t ≤ s`, and at `u + 1` when `u ≤ v`.
    by_contra ha
    have := hsupp a ha
    have hz : ∃ z, max s t ≤ z ∧ z ≤ min u v + 1 ∧ φ z = 0 := by
      by_cases hst : t ≤ s
      · exact ⟨s, by omega, by omega, by_contra fun hz ↦ by have := hsupp s hz; omega⟩
      · exact ⟨u + 1, by omega, by omega, by_contra fun hz ↦ by have := hsupp (u + 1) hz; omega⟩
    obtain ⟨z, hz₁, hz₂, hz₃⟩ := hz
    exact ha (by rw [hconst a (by omega) (by omega), ← hconst z hz₁ hz₂, hz₃])

/-- At every cut, the coefficient of a commuting lowering operator `L` at `(i, a - 1)` on the
standard vector of `(j, a)` is the coefficient on the first vector of the block `j` when the pair
`(i, j)` is allowed and both labels are valid, and it is zero otherwise. -/
theorem standardCoord_apply_standardVector_eq {L : Module.End ℂ (standardSpace m).Carrier}
    (hL : L ∈ (standardPair m .up).centralizer) (i j : Fin m.card) (a : ℤ) :
    standardCoord m i (a - 1) (L (standardVector m j a)) =
      if (occurrenceInterval m i).Precedes (occurrenceInterval m j) ∧
          a ∈ occurrenceInterval m j ∧ a - 1 ∈ occurrenceInterval m i then
        standardCoord m i ((occurrenceInterval m j).fst - 1)
          (L (standardVector m j (occurrenceInterval m j).fst))
      else 0 := by
  refine (eq_ite_of_forall_eq_add_one
    (φ := fun a ↦ standardCoord m i (a - 1) (L (standardVector m j a)))
    (fun b hb ↦ ⟨NonemptyInterval.mem_def.1 ?_, NonemptyInterval.mem_def.1 ?_⟩)
    (fun b h₁ h₂ h₃ h₄ ↦ standardCoord_apply_standardVector_add_one hL
      (NonemptyInterval.mem_def.2 ⟨h₁, h₂⟩) (NonemptyInterval.mem_def.2 ⟨h₃, h₄⟩)) a).trans
    (if_congr (by simp only [IntInterval.precedes_def, NonemptyInterval.mem_def]) rfl rfl)
  -- The coefficient vanishes when `b` lies outside the source block or `b - 1` outside the target.
  · by_contra hbj
    exact hb (by simp [hbj])
  · by_contra hbi
    exact hb (by simp [hbi])

/-! ### The coordinate equivalence -/

variable (m) in
/-- The allowed ordered occurrence pairs `(i, j)` of `m`: a target occurrence `i` and a source
occurrence `j` whose intervals satisfy `(occurrenceInterval m i).Precedes (occurrenceInterval m j)`.
Pairs of different labels are different even when their intervals agree. -/
abbrev PrecedesPair : Type :=
  {p : Fin m.card × Fin m.card // (occurrenceInterval m p.1).Precedes (occurrenceInterval m p.2)}

/-- The coefficient of the block operator combination `∑ f p • standardBlock m p.1 p.2` at
`(k, b)` on the standard vector of a valid label `(j, a)`. -/
private theorem standardCoord_sum_smul_standardBlock (f : PrecedesPair m → ℂ) (k : Fin m.card)
    (b : ℤ) {j : Fin m.card} {a : ℤ} (ha : a ∈ occurrenceInterval m j) :
    standardCoord m k b
        ((∑ p : PrecedesPair m, f p • standardBlock m p.val.1 p.val.2) (standardVector m j a)) =
      if h : (occurrenceInterval m k).Precedes (occurrenceInterval m j) then
        (if a - 1 = b ∧ b ∈ occurrenceInterval m k then f ⟨(k, j), h⟩ else 0)
      else 0 := by
  classical
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    standardBlock_standardVector _ _ ha, apply_ite, map_zero, standardCoord_standardVector,
    smul_eq_mul, mul_one, mul_zero]
  by_cases h : (occurrenceInterval m k).Precedes (occurrenceInterval m j)
  · rw [dite_eq_left h, Fintype.sum_eq_single ⟨(k, j), h⟩]
    · simp
    · rintro ⟨⟨k', j'⟩, h'⟩ hx
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq, not_and] at hx
      dsimp only
      split_ifs with h₁ h₂ <;> first | rfl | exact absurd h₁.symm (hx h₂.1)
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun ⟨⟨k', j'⟩, h'⟩ _ ↦ ?_
    dsimp only at h' ⊢
    split_ifs with h₁ h₂
    · obtain ⟨rfl, -⟩ := h₂
      subst h₁
      exact absurd h' h
    · rfl
    · rfl

variable (m) in
/-- The block coefficients of the commuting lowering operators of the standard raising pair of
`m`, as a linear equivalence between its opposite-degree centralizer and the complex functions on
the allowed occurrence pairs. The coefficient at `(i, j)` is the coordinate at `(i, t - 1)` of
`L` applied to the first basis vector `e(j, t)` of the block `j`; conversely a function `f` gives
the operator `∑ f (i, j) • standardBlock m i j`. -/
noncomputable def centralizerCoeffEquiv :
    (standardPair m .up).centralizer ≃ₗ[ℂ] (PrecedesPair m → ℂ) where
  toFun L p := standardCoord m p.val.1 ((occurrenceInterval m p.val.2).fst - 1)
    ((L : Module.End ℂ (standardSpace m).Carrier)
      (standardVector m p.val.2 (occurrenceInterval m p.val.2).fst))
  map_add' L L' := by
    ext p
    simp
  map_smul' c L := by
    ext p
    simp
  invFun f := ⟨∑ p : PrecedesPair m, f p • standardBlock m p.val.1 p.val.2,
    Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (standardBlock_mem_centralizer p.property)⟩
  left_inv L := by
    refine Subtype.ext <| (standardBasis m).ext fun x ↦ ext_standardCoord fun k b ↦ ?_
    rw [standardBasis_eq_standardVector]
    dsimp only
    rw [standardCoord_sum_smul_standardBlock _ _ _ x.mem_occurrenceInterval]
    by_cases hb : b = x.2 - 1
    · subst hb
      rw [standardCoord_apply_standardVector_eq L.property]
      simp [x.mem_occurrenceInterval, ite_and]
    · rw [standardCoord_eq_zero_of_mem_grade
        ((GradedPair.isHomogeneous_of_mem_centralizer L.property).map_mem
          (standardVector_mem_grade _ _))
        (by rw [StepDirection.step_up, ← sub_eq_add_neg]; exact hb)]
      simp [Ne.symm hb]
  right_inv f := by
    ext ⟨⟨i, j⟩, h⟩
    dsimp only at h ⊢
    have h' := IntInterval.precedes_def.1 h
    rw [standardCoord_sum_smul_standardBlock _ _ _ (NonemptyInterval.mem_def.2
      ⟨le_rfl, (occurrenceInterval m j).fst_le_snd⟩), dite_eq_left h, ite_eq_left ⟨rfl,
      NonemptyInterval.mem_def.2 ⟨by omega, by omega⟩⟩]

/-- The block coefficient at the allowed pair `(i, j)` of a commuting lowering operator `L` is its
coordinate at `(i, t - 1)` on the first basis vector `e(j, t)` of the block `j`. -/
theorem centralizerCoeffEquiv_apply (L : (standardPair m .up).centralizer) (p : PrecedesPair m) :
    centralizerCoeffEquiv m L p =
      standardCoord m p.val.1 ((occurrenceInterval m p.val.2).fst - 1)
        ((L : Module.End ℂ (standardSpace m).Carrier)
          (standardVector m p.val.2 (occurrenceInterval m p.val.2).fst)) :=
  (rfl)

/-- The commuting lowering operator with block coefficients `f` is the sum of the block operators
weighted by `f`. -/
@[simp]
theorem coe_centralizerCoeffEquiv_symm_apply (f : PrecedesPair m → ℂ) :
    ((centralizerCoeffEquiv m).symm f : Module.End ℂ (standardSpace m).Carrier) =
      ∑ p : PrecedesPair m, f p • standardBlock m p.val.1 p.val.2 :=
  (rfl)

/-- At every cut, a matrix entry of a commuting lowering operator `L` is the block coefficient of
its occurrence pair: for valid labels `(j, a)` and `(i, a - 1)`, the coordinate of `L e(j, a)` at
`(i, a - 1)` is the coefficient of `(i, j)` when this pair is allowed, and zero otherwise. -/
theorem standardCoord_apply_standardVector_of_mem_centralizer
    (L : (standardPair m .up).centralizer) {i j : Fin m.card} {a : ℤ}
    (hj : a ∈ occurrenceInterval m j) (hi : a - 1 ∈ occurrenceInterval m i) :
    standardCoord m i (a - 1) ((L : Module.End ℂ (standardSpace m).Carrier) (standardVector m j a))
      = if h : (occurrenceInterval m i).Precedes (occurrenceInterval m j) then
          centralizerCoeffEquiv m L ⟨(i, j), h⟩ else 0 := by
  rw [standardCoord_apply_standardVector_eq L.property]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd h₁.1 h₂
  · exact absurd ⟨h₂, hj, hi⟩ h₁
  · rfl

/-- The opposite-degree centralizer of the standard raising pair has dimension the number of
allowed ordered occurrence pairs. -/
theorem finrank_centralizer_standardPair_up :
    finrank ℂ (standardPair m .up).centralizer = Fintype.card (PrecedesPair m) := by
  rw [(centralizerCoeffEquiv m).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- The opposite-degree centralizer of the standard raising pair is zero exactly when no ordered
pair of occurrences is allowed. -/
theorem centralizer_standardPair_up_eq_bot_iff :
    (standardPair m .up).centralizer = ⊥ ↔ IsEmpty (PrecedesPair m) := by
  rw [← Submodule.finrank_eq_zero, finrank_centralizer_standardPair_up, Fintype.card_eq_zero_iff]

end Multisegment

end TauCeti
