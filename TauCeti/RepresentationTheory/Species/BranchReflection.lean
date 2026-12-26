/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.DimensionSequence
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Tactic.Ring

/-!
# Sink reflections of rank-two branch systems

In source–sink order, a reflection at the sink changes the second coordinate
and then swaps the two vertices. Successive reflections use successive entries
of the dimension sequence. Reflection along any proper prefix sends the branch
at the next entry to the sink simple `(0, 1)`.

A full dimension sequence acts by negation, so a nonzero nonnegative vector
leaves the nonnegative cone by the end of the run. The branches of the sequence
are exactly the vectors that reach the sink simple at a unique proper prefix.
At each earlier step the transformed vector is a branch for the rotated sequence.
Both reflection functions support computation on explicit lists by kernel reduction.
One reflection therefore matches the branches other than the old sink simple
with the branches other than the new source simple. Pulling back an arbitrary
branch of the rotated system gives a branch up to sign.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
  representation type*, LNM 832 (1980), §§1–3, pp. 233–237.
-/

public section

namespace TauCeti.DimensionSequence

/-- The integral action of reflection at the sink, in source–sink order after reversal.
On the sink simple this gives `(-1, 0)`, whereas the reflection functor kills that simple. -/
@[expose] def sinkReflection (a : ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (a * v.1 - v.2, v.1)

/-- The new source coordinate is the reflected sink coordinate. -/
@[simp] theorem sinkReflection_fst (a : ℕ) (v : ℤ × ℤ) :
    (sinkReflection a v).1 = a * v.1 - v.2 := (rfl)

/-- The old source becomes the new sink. -/
@[simp] theorem sinkReflection_snd (a : ℕ) (v : ℤ × ℤ) :
    (sinkReflection a v).2 = v.1 := (rfl)

/-- Reflect successively at the current sink, using the coefficients from left to right. -/
@[expose] def sinkReflections (l : List ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  l.foldl (fun u a => sinkReflection a u) v

/-- With no coefficients the vector stays fixed. -/
@[simp] theorem sinkReflections_nil (v : ℤ × ℤ) : sinkReflections [] v = v := by
  simp [sinkReflections]

/-- The first coefficient acts before the tail. -/
@[simp] theorem sinkReflections_cons (a : ℕ) (l : List ℕ) (v : ℤ × ℤ) :
    sinkReflections (a :: l) v = sinkReflections l (sinkReflection a v) := by
  simp [sinkReflections]

/-- Reflection along a concatenation acts by the two successive runs. -/
theorem sinkReflections_append (s t : List ℕ) (v : ℤ × ℤ) :
    sinkReflections (s ++ t) v = sinkReflections t (sinkReflections s v) := by
  simp [sinkReflections, List.foldl_append]

/-- Reflection commutes with negation on the integer lattice. -/
@[simp] theorem sinkReflection_neg (a : ℕ) (v : ℤ × ℤ) :
    sinkReflection a (-v) = -sinkReflection a v := by
  ext <;> simp [sub_eq_add_neg, add_comm]

/-- A sink reflection determines its input uniquely, even on the full integer lattice. -/
theorem sinkReflection_injective (a : ℕ) : Function.Injective (sinkReflection a) := by
  rintro ⟨x, y⟩ ⟨u, v⟩ h
  simp only [sinkReflection, Prod.mk.injEq] at h
  obtain ⟨he, rfl⟩ := h
  rw [sub_right_inj.mp he]

/-- A sequence of integral sink reflections determines its input uniquely. -/
theorem sinkReflections_injective (l : List ℕ) : Function.Injective (sinkReflections l) := by
  induction l with
  | nil => exact Function.injective_id
  | cons a l ih => exact ih.comp (sinkReflection_injective a)

/-- Reflection at the sink preserves the oriented area of a pair of vectors. -/
@[simp] theorem det_sinkReflection (a : ℕ) (u v : ℤ × ℤ) :
    det (sinkReflection a u) (sinkReflection a v) = det u v := by
  simp only [det_def, sinkReflection_fst, sinkReflection_snd]
  ring

/-- The composite of any list of sink reflections preserves oriented area. -/
@[simp] theorem det_sinkReflections (l : List ℕ) (u v : ℤ × ℤ) :
    det (sinkReflections l u) (sinkReflections l v) = det u v := by
  induction l generalizing u v with
  | nil => simp
  | cons a l ih => rw [sinkReflections_cons, sinkReflections_cons, ih, det_sinkReflection]

/-- For any coefficient list, the output coordinates are the determinants of `v`
with the current and previous recurrence vectors, respectively. -/
theorem sinkReflections_eq_det (l : List ℕ) (v : ℤ × ℤ) :
    sinkReflections l v =
      (det v (endPair (-1, 0) (0, 1) l).2, det v (endPair (-1, 0) (0, 1) l).1) := by
  induction l using List.reverseRecOn with
  | nil => simp [det_def]
  | append_singleton l a ih =>
    rw [sinkReflections_append, ih, endPair_append]
    simp [sinkReflection, det_def]
    ring

/-- Reflecting through one full dimension sequence negates every vector. -/
theorem IsDimensionSequence.sinkReflections_eq_neg {w : List ℕ}
    (h : IsDimensionSequence w) (v : ℤ × ℤ) : sinkReflections w v = -v := by
  rw [sinkReflections_eq_det, ((valid_iff _ _ _).1 h.valid).1]
  simp [det_def, Prod.ext_iff]

/-- A nonzero nonnegative vector is outside the nonnegative cone after a full run. -/
theorem IsDimensionSequence.not_nonneg_sinkReflections {w : List ℕ}
    (h : IsDimensionSequence w) {v : ℤ × ℤ} (hv : 0 ≤ v) (hne : v ≠ 0) :
    ¬ 0 ≤ sinkReflections w v := by
  rw [h.sinkReflections_eq_neg]
  exact fun hle ↦ hne (le_antisymm (neg_nonneg.mp hle) hv)

/-- The first exit from the nonnegative cone occurs immediately after a proper prefix.
Only the dimension sequence is needed, regardless of its realization by a bimodule. -/
theorem IsDimensionSequence.exists_first_exit {w : List ℕ}
    (h : IsDimensionSequence w) {v : ℤ × ℤ} (hv : 0 ≤ v) (hne : v ≠ 0) :
    ∃ i < w.length, (∀ j ≤ i, 0 ≤ sinkReflections (w.take j) v) ∧
      ¬ 0 ≤ sinkReflections (w.take (i + 1)) v := by
  have hlast : ¬ 0 ≤ sinkReflections (w.take w.length) v := by
    simpa using h.not_nonneg_sinkReflections hv hne
  have hex : ∃ i, ¬ 0 ≤ sinkReflections (w.take i) v := ⟨w.length, hlast⟩
  have hle := Nat.find_min' hex hlast
  have hpos := (Nat.find_pos hex).mpr (by simp [hv])
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  obtain ⟨hout, hbefore⟩ := (Nat.find_eq_iff hex).mp hi
  rw [hi] at hle
  exact ⟨i, hle, fun j hj ↦ not_not.mp (hbefore j (Nat.lt_succ_of_le hj)), hout⟩

/-- The current recurrence vector is the unique preimage of the sink simple.
After a proper prefix it is the branch at the next coefficient. After a full dimension
sequence it is the terminal sentinel `(0, -1)`, outside the branch system. -/
theorem sinkReflections_eq_simple_iff (l : List ℕ) (v : ℤ × ℤ) :
    sinkReflections l v = (0, 1) ↔ v = (endPair (-1, 0) (0, 1) l).2 := by
  have hs : sinkReflections l (endPair (-1, 0) (0, 1) l).2 = (0, 1) := by
    rw [sinkReflections_eq_det]
    have hd := det_endPair (-1, 0) (0, 1) l
    generalize endPair (-1, 0) (0, 1) l = z at hd ⊢
    simp [det_def, mul_comm] at hd ⊢
    omega
  exact (sinkReflections_injective l).eq_iff' hs

/-- For any list, branches are precisely the vectors carried to the sink simple by
a proper prefix. Repeated branches may give more than one such prefix. -/
theorem mem_branchSystem_iff_exists (w : List ℕ) (v : ℤ × ℤ) :
    v ∈ branchSystem w ↔ ∃ i : ℕ, i < w.length ∧ sinkReflections (w.take i) v = (0, 1) := by
  rw [mem_branchSystem, List.mem_iff_getElem]
  simp only [getElem_branches, length_branches, sinkReflections_eq_simple_iff, exists_prop,
    eq_comm (a := v)]

/-- When branches are distinct, membership in the branch system is equivalent to reaching
the sink simple at a unique proper prefix. Dimension sequences satisfy this by `Valid.nodup`. -/
theorem mem_branchSystem_iff_existsUnique {w : List ℕ}
    (h : (branches (-1, 0) (0, 1) w).Nodup) (v : ℤ × ℤ) :
    v ∈ branchSystem w ↔ ∃! i : ℕ, i < w.length ∧ sinkReflections (w.take i) v = (0, 1) := by
  rw [mem_branchSystem_iff_exists]
  refine ⟨fun ⟨i, hi, he⟩ => ⟨i, ⟨hi, he⟩, ?_⟩, ExistsUnique.exists⟩
  rintro j ⟨hj, he'⟩
  apply (h.getElem_inj_iff (hi := by simpa using hj) (hj := by simpa using hi)).mp
  rw [getElem_branches, getElem_branches]
  rw [sinkReflections_eq_simple_iff] at he he'
  exact he'.symm.trans he

/-- Recognize a dimension sequence in the first `d` coefficients from the preimages of
the sink simple. The nonnegative witnesses need not be distinct a priori. -/
theorem isDimensionSequence_take_of_hits {l : List ℕ} {d : ℕ}
    (hsource : sinkReflections (l.take (d - 1)) (1, 0) = (0, 1))
    (hnext : sinkReflections (l.take d) (0, -1) = (0, 1))
    (hhit : ∀ i < d, ∃ v, 0 ≤ v ∧ sinkReflections (l.take i) v = (0, 1)) :
    IsDimensionSequence (l.take d) := by
  have hl : d ≤ l.length := by
    by_contra! h
    rw [List.take_of_length_le (by omega)] at hsource
    rw [List.take_of_length_le h.le] at hnext
    have := sinkReflections_injective l (hsource.trans hnext.symm)
    contradiction
  obtain _ | n := d
  · simp at hsource
  rw [isDimensionSequence_iff, valid_iff]
  rw [sinkReflections_eq_simple_iff] at hsource hnext
  refine ⟨Prod.ext ?_ hnext.symm, ?_⟩
  · rw [List.take_succ_eq_append_getElem hl, endPair_append, endPair_cons, endPair_nil]
    exact hsource.symm
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hid : i < n.succ := by simpa [List.length_take, min_eq_left hl] using hi
    obtain ⟨w, hw, he⟩ := hhit i hid
    rw [sinkReflections_eq_simple_iff] at he
    rw [getElem_branches, List.take_take, min_eq_left hid.le, ← he]
    exact hw

/-- If a proper prefix sends `v` to the sink simple, then at every step up to and
including that hit the vector is a branch for the corresponding rotated list.
For a dimension sequence these vectors are therefore nonnegative and nonzero. -/
theorem sinkReflections_take_mem_branchSystem_rotate {w : List ℕ} {i j : ℕ} {v : ℤ × ℤ}
    (hi : i < w.length) (hj : j ≤ i) (hv : sinkReflections (w.take i) v = (0, 1)) :
    sinkReflections (w.take j) v ∈ branchSystem (w.rotate j) := by
  rw [mem_branchSystem_iff_exists]
  refine ⟨i - j, by rw [List.length_rotate]; omega, ?_⟩
  rw [List.rotate_eq_drop_append_take (hj.trans hi.le),
    List.take_append_of_le_length (by rw [List.length_drop]; omega), ← sinkReflections_append,
    ← List.take_add, Nat.add_sub_of_le hj]
  exact hv

/-- Reflecting at the sink rotates the coefficients and bijects all branches except the
sink simple with all branches except the new source simple. See `sinkReflection_injective`. -/
theorem IsDimensionSequence.image_sinkReflection {a : ℕ} {s : List ℕ}
    (h : IsDimensionSequence (a :: s)) :
    ((branchSystem (a :: s)).erase (0, 1)).image (sinkReflection a) =
      (branchSystem (s ++ [a])).erase (1, 0) := by
  have hr : IsDimensionSequence (s ++ [a]) := by simpa using h.rotate 1
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro he
      have hz : v.1 = 0 := congrArg Prod.snd he
      have hn : 0 ≤ v.2 := (h.nonneg_and_ne_zero_of_mem hv).1.2
      simp [sinkReflection, hz] at he
      omega
    · obtain ⟨i, hi, he⟩ := (mem_branchSystem_iff_exists _ _).mp hv
      have hpos : 1 ≤ i := Nat.pos_of_ne_zero (by
        rintro rfl
        exact hne (by simpa using he))
      simpa using sinkReflections_take_mem_branchSystem_rotate hi hpos he
  · rw [Finset.card_image_of_injective _ (sinkReflection_injective a),
      Finset.card_erase_of_mem h.simple_mem.1, Finset.card_erase_of_mem hr.simple_mem.2,
      h.card_branchSystem, hr.card_branchSystem]
    simp

/-- A reflected vector in the rotated branch system comes from a branch or its negative. -/
theorem IsDimensionSequence.mem_or_neg_mem_of_sinkReflection_mem
    {a : ℕ} {s : List ℕ} (h : IsDimensionSequence (a :: s))
    {v : ℤ × ℤ} (hv : sinkReflection a v ∈ branchSystem (s ++ [a])) :
    v ∈ branchSystem (a :: s) ∨ -v ∈ branchSystem (a :: s) := by
  by_cases he : sinkReflection a v = (1, 0)
  · have eq : v = (0, -1) := sinkReflection_injective a (by simpa [sinkReflection] using he)
    right
    simp [eq]
  have hm := Finset.mem_erase.mpr ⟨he, hv⟩
  rw [← h.image_sinkReflection, Finset.mem_image] at hm
  obtain ⟨u, hu, hu'⟩ := hm
  exact .inl (sinkReflection_injective a hu' ▸ (Finset.mem_erase.mp hu).2)

/-- Pulling a branch back across a reflection gives a branch up to sign.
The new source simple pulls back to the negative of the old sink simple. -/
theorem IsDimensionSequence.mem_or_neg_mem_of_sinkReflection_mem_or_neg_mem {w : List ℕ}
    (h : IsDimensionSequence w)
    {v : ℤ × ℤ} (hv : sinkReflection (w.headD 0) v ∈ branchSystem (w.rotate 1) ∨
      -sinkReflection (w.headD 0) v ∈ branchSystem (w.rotate 1)) :
    v ∈ branchSystem w ∨ -v ∈ branchSystem w := by
  obtain _ | ⟨a, s⟩ := w
  · have := h.length_pos
    simp at this
  simp only [List.rotate_cons_succ, List.rotate_zero, List.headD_cons] at hv
  rcases hv with hv | hv
  · exact h.mem_or_neg_mem_of_sinkReflection_mem hv
  · rw [← sinkReflection_neg] at hv
    simpa only [neg_neg] using (h.mem_or_neg_mem_of_sinkReflection_mem hv).symm

end TauCeti.DimensionSequence
