/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Multisegment.Basic
import TauCeti.Data.Multiset.Count.LE

/-!
# Occurrences containing two degrees

For a multisegment `m` and integers `i` and `j`, `containCount m i j` is the number of occurrences
of `m` containing both `i` and `j`. When `i ≤ j` these are the occurrences containing the whole
interval `[i, j]`, and for `i = j` it is the degree dimension `degreeDimension m i`.

In the standard raising pair of `m`, the rank of the `(j - i)`-th power of the operator from
degree `i` to degree `j` is `containCount m i j`: each block containing `[i, j]` contributes one
dimension. The multiplicity of `[i, j]` in `m` is recovered from these counts by an
inclusion–exclusion over the neighbouring intervals `[i - 1, j]`, `[i, j + 1]` and
`[i - 1, j + 1]`, so the table of counts determines the multisegment. This is how ranks of
powers of a raising or lowering operator determine its interval type.

## Main definitions

* `TauCeti.Multisegment.containCount`: the number of occurrences containing two given degrees.

## Main results

* `TauCeti.Multisegment.count_eq_containCount_sub`: the multiplicity of `[i, j]` in `m` is
  `R(i, j) - R(i - 1, j) - R(i, j + 1) + R(i - 1, j + 1)`, where `R = containCount m`.
* `TauCeti.Multisegment.eq_of_containCount_eq`: two multisegments with the same counts
  `containCount m i j` for all `i ≤ j` are equal.
* `TauCeti.Multisegment.containCount_rightTruncate`: for `i ≤ j`, the occurrences of the right
  truncation containing `[i, j]` are counted by the occurrences of `m` containing `[i, j + 1]`.

## References

* A. Zelevinsky, *Multisegment duality, canonical bases and total positivity*, Doc. Math. Extra
  Vol. ICM 1998, III, 409–417, §3, formula (2).
* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, §3.1.
-/

public section

namespace TauCeti

namespace Multisegment

/-- The number of occurrences of `m` containing both `i` and `j`. For `i ≤ j` these are the
occurrences containing the interval `[i, j]`. -/
def containCount (m : Multisegment) (i j : ℤ) : ℕ :=
  m.countP fun s ↦ i ∈ s ∧ j ∈ s

theorem containCount_def (m : Multisegment) (i j : ℤ) :
    containCount m i j = m.countP fun s ↦ i ∈ s ∧ j ∈ s :=
  (rfl)

theorem containCount_comm (m : Multisegment) (i j : ℤ) :
    containCount m i j = containCount m j i := by
  simp only [containCount_def, and_comm]

/-- The occurrences containing the single degree `a` are counted by `degreeDimension m a`. -/
@[simp]
theorem containCount_self (m : Multisegment) (a : ℤ) :
    containCount m a a = degreeDimension m a := by
  rw [containCount_def, degreeDimension_eq_card_filter, ← Multiset.countP_eq_card_filter]
  simp only [and_self]

@[simp]
theorem containCount_zero (i j : ℤ) : containCount 0 i j = 0 :=
  Multiset.countP_zero _

@[simp]
theorem containCount_cons (s : IntInterval) (m : Multisegment) (i j : ℤ) :
    containCount (s ::ₘ m) i j = containCount m i j + if i ∈ s ∧ j ∈ s then 1 else 0 :=
  Multiset.countP_cons _ s m

@[simp]
theorem containCount_singleton (s : IntInterval) (i j : ℤ) :
    containCount {s} i j = if i ∈ s ∧ j ∈ s then 1 else 0 := by
  rw [← Multiset.cons_zero, containCount_cons, containCount_zero, zero_add]

/-- The occurrences containing two degrees are among those containing the first one. -/
theorem containCount_le_degreeDimension (m : Multisegment) (i j : ℤ) :
    containCount m i j ≤ degreeDimension m i := by
  rw [containCount_def, degreeDimension_eq_card_filter, ← Multiset.countP_eq_card_filter]
  exact Multiset.countP_mono_left fun _ _ h ↦ h.1

@[simp]
theorem containCount_add (m₁ m₂ : Multisegment) (i j : ℤ) :
    containCount (m₁ + m₂) i j = containCount m₁ i j + containCount m₂ i j :=
  Multiset.countP_add _ m₁ m₂

/-- Translating a multisegment by `c` translates both degrees of its containment counts. -/
@[simp]
theorem containCount_shift_add (m : Multisegment) (i j c : ℤ) :
    containCount (shift m c) (i + c) (j + c) = containCount m i j := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons s m ih => simp [ih, IntInterval.add_mem_shift_iff]

/-- The containment counts of `shift m c` are those of `m` at the degrees translated by `-c`. -/
theorem containCount_shift (m : Multisegment) (i j c : ℤ) :
    containCount (shift m c) i j = containCount m (i - c) (j - c) := by
  simpa using containCount_shift_add m (i - c) (j - c) c

/-- Right truncation shortens every occurrence `[b, e]` to `[b, e - 1]`, so for `i ≤ j` the
occurrences of `rightTruncate m` containing `[i, j]` correspond to the occurrences of `m`
containing `[i, j + 1]`. -/
theorem containCount_rightTruncate (m : Multisegment) {i j : ℤ} (h : i ≤ j) :
    containCount (rightTruncate m) i j = containCount m i (j + 1) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons s m ih =>
    have := s.fst_le_snd
    rw [rightTruncate_cons, containCount_cons]
    cases ht : s.shorten with
    | none =>
      have := (IntInterval.shorten_eq_none_iff s).1 ht
      simp only [ih, NonemptyInterval.mem_def]
      split_ifs <;> omega
    | some t =>
      simp only [containCount_cons, ih, IntInterval.mem_of_shorten_eq_some ht,
        NonemptyInterval.mem_def]
      split_ifs <;> omega

/-- Counting occurrence labels whose interval contains `i` and `j` gives `containCount m i j`. -/
theorem card_filter_mem_mem_occurrenceInterval (m : Multisegment) (i j : ℤ) :
    (Finset.univ.filter fun l : Fin m.card ↦
      i ∈ occurrenceInterval m l ∧ j ∈ occurrenceInterval m l).card = containCount m i j := by
  conv_rhs => rw [← map_univ_occurrenceInterval m, containCount_def, Multiset.countP_map]
  rw [Finset.card_def, Finset.filter_val]

/-- The inclusion–exclusion identity behind `count_eq_containCount_sub`, in natural numbers. -/
private theorem containCount_add_containCount_eq (m : Multisegment) {i j : ℤ} (h : i ≤ j) :
    containCount m i j + containCount m (i - 1) (j + 1) =
      m.count ⟨(i, j), h⟩ + containCount m (i - 1) j + containCount m i (j + 1) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons s m ih =>
    simp only [containCount_def, Multiset.countP_cons, Multiset.count_cons] at ih ⊢
    -- The new occurrence `s = [b, e]` contributes equally to both sides, by cases on `b, e`.
    have hs : ((if i ∈ s ∧ j ∈ s then 1 else 0) + if i - 1 ∈ s ∧ j + 1 ∈ s then 1 else 0 : ℕ) =
        ((if ⟨(i, j), h⟩ = s then 1 else 0) + if i - 1 ∈ s ∧ j ∈ s then 1 else 0) +
          if i ∈ s ∧ j + 1 ∈ s then 1 else 0 := by
      have := s.fst_le_snd
      simp only [NonemptyInterval.ext_iff, Prod.ext_iff, NonemptyInterval.mem_def]
      split_ifs <;> omega
    omega

/-- The multiplicity of `[i, j]` in `m` is the alternating sum
`R(i, j) - R(i - 1, j) - R(i, j + 1) + R(i - 1, j + 1)` of the containment counts
`R = containCount m`. -/
theorem count_eq_containCount_sub (m : Multisegment) {i j : ℤ} (h : i ≤ j) :
    (m.count ⟨(i, j), h⟩ : ℤ) = containCount m i j - containCount m (i - 1) j -
      containCount m i (j + 1) + containCount m (i - 1) (j + 1) := by
  have := containCount_add_containCount_eq m h
  omega

/-- A multisegment is determined by its containment counts `containCount m i j` for `i ≤ j`. -/
theorem eq_of_containCount_eq {m m' : Multisegment}
    (h : ∀ i j, i ≤ j → containCount m i j = containCount m' i j) : m = m' := by
  ext s
  have hs := s.fst_le_snd
  have hm := count_eq_containCount_sub m hs
  rw [h s.fst s.snd hs, h (s.fst - 1) s.snd (by omega), h s.fst (s.snd + 1) (by omega),
    h (s.fst - 1) (s.snd + 1) (by omega), ← count_eq_containCount_sub m' hs] at hm
  exact_mod_cast hm

end Multisegment

end TauCeti
