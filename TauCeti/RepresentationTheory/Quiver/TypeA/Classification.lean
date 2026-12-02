/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.TypeA.Interval
public import TauCeti.RepresentationTheory.Quiver.Reflection.Uniqueness
import TauCeti.LinearAlgebra.RootSystem.FiniteType.SimpleGraph

/-!
# The indecomposable representations of a linearly oriented type-A quiver

Over any field, every finite-dimensional indecomposable representation of the linearly oriented
quiver `LineQuiver n` is isomorphic to an interval representation `LineQuiver.intervalRep k a b`
with `a ≤ b`. Together with `LineQuiver.indecomposable_intervalRep` and
`LineQuiver.nonempty_intervalRep_iso_iff`, this says that the nonempty intervals of the vertex
order index the isomorphism classes of finite-dimensional indecomposables, each class exactly
once.

This is Gabriel's correspondence specialized to type `A`. The Tits form of `LineQuiver n` is
positive definite, because twice it is the form of the Cartan matrix of `Aₙ`. Its positive
roots, the nonnegative integral vectors of Tits value one, are exactly the indicators of the
nonempty intervals `[a,b]`. For the converse direction, let `χ` be the indicator of the interval
spanned by the support of a positive root `d`. The polarized Tits form satisfies
`(d, χ) = d a + d b ≥ 2`, so the Tits form of `d - χ` is at most `0`, and `d = χ` by positive
definiteness. Gabriel's uniqueness theorem
(`TauCeti.nonempty_iso_of_dimVector_eq_of_indecomposable`) then identifies an indecomposable with
the interval representation of the same dimension vector.

## Main results

* `TauCeti.LineQuiver.titsForm_posDef`: the Tits form of `LineQuiver n` is positive definite.
* `TauCeti.LineQuiver.nonneg_and_titsForm_eq_one_iff`: the positive roots of `LineQuiver n` are
  the indicators of the nonempty intervals.
* `TauCeti.LineQuiver.exists_iso_intervalRep`: every finite-dimensional indecomposable
  representation is isomorphic to a nonempty interval representation.
* `TauCeti.LineQuiver.indecomposable_and_isFinDim_iff`: the finite-dimensional indecomposables are
  exactly the representations isomorphic to nonempty interval representations.

## References

* P. Gabriel, *Unzerlegbare Darstellungen I*, Manuscripta Math. **6** (1972), 71--103.
* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras*, Volume I, Chapter VII.
* R. Schiffler, *Quiver Representations*, Chapter 3.
-/

public section

open CategoryTheory TauCeti.DoubledQuiver

namespace TauCeti.LineQuiver

universe u

variable {n : ℕ}

/-- The position of a vertex of the line quiver in `Fin n`. -/
private def idx (i : LineQuiver n) : ℕ :=
  ((OrientedQuiver.vertexEquiv _ _).symm i : Fin n).val

private theorem idx_lt (i : LineQuiver n) : idx i < n :=
  ((OrientedQuiver.vertexEquiv _ _).symm i).isLt

private theorem le_iff_idx {i j : LineQuiver n} : i ≤ j ↔ idx i ≤ idx j :=
  Iff.rfl

private theorem lt_iff_idx {i j : LineQuiver n} : i < j ↔ idx i < idx j :=
  Iff.rfl

/-- The vertex of the line quiver at a given position. -/
private def ofIdx (i : ℕ) (hi : i < n) : LineQuiver n :=
  OrientedQuiver.vertexEquiv _ _ ⟨i, hi⟩

private theorem idx_ofIdx (i : ℕ) (hi : i < n) : idx (ofIdx i hi) = i := by
  simp [idx, ofIdx]

private theorem eq_ofIdx_iff {j : LineQuiver n} {i : ℕ} (hi : i < n) :
    j = ofIdx i hi ↔ idx j = i := by
  rw [ofIdx, ← Equiv.symm_apply_eq, Fin.ext_iff]
  rfl

/-- There is one arrow from `i` to `j` when `j` is the successor of `i`, and none otherwise. -/
private theorem card_hom (i j : LineQuiver n) :
    Fintype.card (i ⟶ j) = if idx i + 1 = idx j then 1 else 0 := by
  rw [Fintype.card_eq_nat_card]
  split_ifs with h
  · obtain ⟨e⟩ := (nonempty_hom_iff i j).mpr h
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨e⟩⟩
  · have : IsEmpty (i ⟶ j) := ⟨fun e ↦ h ((nonempty_hom_iff i j).mp ⟨e⟩)⟩
    exact Nat.card_of_isEmpty

/-- **The Tits form of the linearly oriented `Aₙ` quiver is positive definite.** Twice the Tits
form is the form of the matrix `2I - A` of the underlying path graph, the Cartan matrix of `Aₙ`. -/
theorem titsForm_posDef (n : ℕ) : (titsForm (LineQuiver n)).PosDef := by
  classical
  have h (i j : LineQuiver n) : Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) ≤ 1 := by
    rw [card_hom, card_hom]
    split_ifs <;> omega
  rw [titsForm_posDef_iff_posDef_graphCartanMatrix _ h]
  refine SimpleGraph.posDef_graphCartanMatrix_of_iso (t := .A n) ?_
  simp only [DynkinType.rank_A, DynkinType.cartanMatrix_A, DynkinType.diagramGraph_cartanMatrix_A]
  exact (OrientedQuiver.underlyingGraphIso _ _).symm

/-- The arrows out of a vertex `v` of `[a,b]` reach `[a,b]` once if `v < b`, and never if
`v = b`. -/
private theorem sum_card_hom_from_mul_indicator {a b v : LineQuiver n} (hav : a ≤ v) (hvb : v ≤ b) :
    ∑ w, (Fintype.card (v ⟶ w) : ℤ) * (Set.Icc a b).indicator 1 w = if v < b then 1 else 0 := by
  rw [le_iff_idx] at hav hvb
  simp only [card_hom, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
  split_ifs with hlt
  · rw [lt_iff_idx] at hlt
    have hn : idx v + 1 < n := by have := idx_lt b; omega
    rw [Finset.sum_eq_single (ofIdx (idx v + 1) hn)]
    · rw [Set.indicator_of_mem, Pi.one_apply, idx_ofIdx, ite_eq_left rfl]
      simp only [Set.mem_Icc, le_iff_idx, idx_ofIdx]
      omega
    · intro w _ hw
      exact ite_eq_right fun h ↦ hw ((eq_ofIdx_iff hn).mpr h.symm)
    · simp
  · rw [lt_iff_idx] at hlt
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    split_ifs with h
    · rw [Set.indicator_of_notMem]
      simp only [Set.mem_Icc, le_iff_idx, not_and, not_le]
      omega
    · rfl

/-- The arrows into a vertex `v` of `[a,b]` come from `[a,b]` once if `a < v`, and never if
`v = a`. -/
private theorem sum_card_hom_to_mul_indicator {a b v : LineQuiver n} (hav : a ≤ v) (hvb : v ≤ b) :
    ∑ w, (Fintype.card (w ⟶ v) : ℤ) * (Set.Icc a b).indicator 1 w = if a < v then 1 else 0 := by
  rw [le_iff_idx] at hav hvb
  simp only [card_hom, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
  split_ifs with hlt
  · rw [lt_iff_idx] at hlt
    have hn : idx v - 1 < n := by have := idx_lt v; omega
    rw [Finset.sum_eq_single (ofIdx (idx v - 1) hn)]
    · rw [Set.indicator_of_mem, Pi.one_apply, idx_ofIdx, ite_eq_left (by omega)]
      simp only [Set.mem_Icc, le_iff_idx, idx_ofIdx]
      omega
    · intro w _ hw
      exact ite_eq_right fun h ↦ hw ((eq_ofIdx_iff hn).mpr (by omega))
    · simp
  · rw [lt_iff_idx] at hlt
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    split_ifs with h
    · rw [Set.indicator_of_notMem]
      simp only [Set.mem_Icc, le_iff_idx, not_and, not_le]
      omega
    · rfl

/-- The polarized Tits form pairs a vector supported in `[a,b]` with the indicator of `[a,b]` to
the sum of its values at the two endpoints. -/
private theorem titsPolarForm_indicator_Icc {d : LineQuiver n → ℤ} {a b : LineQuiver n}
    (hd : ∀ v, d v ≠ 0 → v ∈ Set.Icc a b) :
    titsPolarForm (LineQuiver n) d ((Set.Icc a b).indicator 1) = d a + d b := by
  classical
  set χ : LineQuiver n → ℤ := (Set.Icc a b).indicator 1 with hχ
  have hout : ∑ x, ∑ y, (Fintype.card (x ⟶ y) : ℤ) * (d x * χ y) =
      ∑ v, d v * ∑ w, (Fintype.card (v ⟶ w) : ℤ) * χ w := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  have hin : ∑ x, ∑ y, (Fintype.card (x ⟶ y) : ℤ) * (χ x * d y) =
      ∑ v, d v * ∑ w, (Fintype.card (w ⟶ v) : ℤ) * χ w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  have hpoint (v : LineQuiver n) :
      d v * χ v - d v * (∑ w, (Fintype.card (v ⟶ w) : ℤ) * χ w) +
          (d v * χ v - d v * ∑ w, (Fintype.card (w ⟶ v) : ℤ) * χ w) =
        (if v = a then d a else 0) + (if v = b then d b else 0) := by
    by_cases hv : d v = 0
    · split_ifs with h₁ h₂ h₂ <;> subst_vars <;> simp [hv]
    obtain ⟨hav, hvb⟩ := hd v hv
    rw [sum_card_hom_from_mul_indicator hav hvb, sum_card_hom_to_mul_indicator hav hvb, hχ,
      Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hav, hvb⟩), Pi.one_apply]
    rcases hav.lt_or_eq with hav | rfl <;> rcases hvb.lt_or_eq with hvb | rfl
    · simp [hav, hvb, hav.ne', hvb.ne]
    · simp [hav, hav.ne']
    · simp [hvb, hvb.ne]
    · simp
  rw [titsPolarForm_def, eulerForm_eq_sum_card, eulerForm_eq_sum_card, hout, hin]
  calc _ = ∑ v, (d v * χ v - d v * (∑ w, (Fintype.card (v ⟶ w) : ℤ) * χ w) +
        (d v * χ v - d v * ∑ w, (Fintype.card (w ⟶ v) : ℤ) * χ w)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm (χ _) (d _)]
    _ = d a + d b := by
        simp only [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The indicator of a nonempty interval is a root of the Tits form. -/
private theorem titsForm_indicator_Icc {a b : LineQuiver n} (hab : a ≤ b) :
    titsForm (LineQuiver n) ((Set.Icc a b).indicator 1) = 1 := by
  have h := titsPolarForm_indicator_Icc (d := (Set.Icc a b).indicator 1) (a := a) (b := b)
    fun v hv ↦ by_contra fun h ↦ hv (Set.indicator_of_notMem h _)
  rw [titsPolarForm_def, ← titsForm_def, Set.indicator_of_mem (Set.mem_Icc.mpr ⟨le_rfl, hab⟩),
    Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hab, le_rfl⟩)] at h
  simp only [Pi.one_apply] at h
  omega

/-- **The positive roots of the linearly oriented `Aₙ` quiver are the interval indicators.** A
nonnegative integral vector has Tits value one exactly when it is the indicator of a nonempty
interval `[a,b]` of the vertex order. -/
theorem nonneg_and_titsForm_eq_one_iff {d : LineQuiver n → ℤ} :
    0 ≤ d ∧ titsForm (LineQuiver n) d = 1 ↔
      ∃ a b : LineQuiver n, a ≤ b ∧ d = (Set.Icc a b).indicator 1 := by
  classical
  refine ⟨fun ⟨hd, hq⟩ ↦ ?_, ?_⟩
  · -- `d` is nonzero; let `[a,b]` be the interval spanned by its support.
    have hne : d ≠ 0 := by
      rintro rfl
      simp at hq
    let s := Finset.univ.filter fun v ↦ d v ≠ 0
    have hs : s.Nonempty := by
      obtain ⟨v, hv⟩ := Function.ne_iff.mp hne
      exact ⟨v, by simpa [s] using hv⟩
    have hsupp (v) (hv : d v ≠ 0) : v ∈ Set.Icc (s.min' hs) (s.max' hs) :=
      ⟨s.min'_le v (by simpa [s] using hv), s.le_max' v (by simpa [s] using hv)⟩
    have ha : d (s.min' hs) ≠ 0 := by simpa [s] using s.min'_mem hs
    have hb : d (s.max' hs) ≠ 0 := by simpa [s] using s.max'_mem hs
    have ha' := hd (s.min' hs)
    have hb' := hd (s.max' hs)
    have hab : s.min' hs ≤ s.max' hs := s.min'_le_max' hs
    refine ⟨s.min' hs, s.max' hs, hab, ?_⟩
    -- The Tits form of `d - χ` is `1 + 1 - (d a + d b) ≤ 0`, so `d - χ = 0`.
    by_contra hdχ
    have hpos := titsForm_posDef n _ (sub_ne_zero.mpr hdχ)
    rw [titsForm_sub, hq, titsForm_indicator_Icc hab, titsPolarForm_indicator_Icc hsupp] at hpos
    simp only [Pi.zero_apply] at ha' hb'
    omega
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨fun v ↦ by by_cases hv : v ∈ Set.Icc a b <;> simp [hv], titsForm_indicator_Icc hab⟩

variable (k : Type u) [Field k] in
/-- Every interval representation is finite-dimensional at each vertex. -/
theorem isFinDim_intervalRep (a b : LineQuiver n) :
    IsFinDim k (LineQuiver n) (intervalRep k a b) :=
  isFinDim_iff.mpr fun v ↦ finiteDimensional_intervalRep_obj k a b v

variable {k : Type u} [Field k]

/-- **Every finite-dimensional indecomposable representation of the linearly oriented `Aₙ` quiver
is an interval representation.** Its dimension vector is a positive root, hence the indicator of a
nonempty interval `[a,b]`, and an indecomposable is determined by its dimension vector. The
interval is unique by `TauCeti.LineQuiver.nonempty_intervalRep_iso_iff`. -/
theorem exists_iso_intervalRep {M : QuiverRep k (LineQuiver n)} (hM : Indecomposable M)
    (hfd : IsFinDim k (LineQuiver n) M) :
    ∃ a b : LineQuiver n, a ≤ b ∧ Nonempty (M ≅ intervalRep k a b) := by
  have hroot := titsForm_dimVector_eq_one_of_indecomposable (titsForm_posDef n) M hM hfd
  obtain ⟨a, b, hab, hd⟩ := nonneg_and_titsForm_eq_one_iff.mp
    ⟨fun j ↦ by simp, hroot⟩
  refine ⟨a, b, hab, nonempty_iso_of_dimVector_eq_of_indecomposable (titsForm_posDef n) M _ hM
    (indecomposable_intervalRep hab) hfd (isFinDim_intervalRep k a b) ?_⟩
  funext j
  have hj := congrFun hd j
  simp only [Set.indicator_apply, Set.mem_Icc, Pi.one_apply] at hj
  simp only [dimVector_apply, finrank_intervalRep_obj] at hj ⊢
  split_ifs at hj ⊢ <;> simp_all

/-- **The finite-dimensional indecomposable representations of the linearly oriented `Aₙ` quiver
are exactly the nonempty interval representations**, up to isomorphism. -/
theorem indecomposable_and_isFinDim_iff {M : QuiverRep k (LineQuiver n)} :
    Indecomposable M ∧ IsFinDim k (LineQuiver n) M ↔
      ∃ a b : LineQuiver n, a ≤ b ∧ Nonempty (M ≅ intervalRep k a b) := by
  refine ⟨fun ⟨hM, hfd⟩ ↦ exists_iso_intervalRep hM hfd, ?_⟩
  rintro ⟨a, b, hab, ⟨e⟩⟩
  exact ⟨(indecomposable_intervalRep hab).of_iso e.symm,
    (isFinDim_intervalRep k a b).of_iso e.symm⟩

end TauCeti.LineQuiver
