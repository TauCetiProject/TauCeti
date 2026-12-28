/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.CodingMap

/-!
# The critical and the post-critical set of an iterated function system

Let `F` be an iterated function system with a coding map `π : (ℕ → ι) → X`, and let `K = range π`,
which is the attractor of `F` when the index type is finite. The images `F i '' K` cover `K`, and
they may overlap. Kigami's *critical set* `F.criticalSet π` consists of the sequences whose image
lies in two different sets `F i '' K`, and the *post-critical set* `F.postCriticalSet π` of the
sequences obtained from the critical ones by deleting a nonempty finite beginning. The system is
*post-critically finite* when the post-critical set is finite, and the image `π '' P` of the
post-critical set `P` is then the boundary `V₀` on which Kigami's harmonic calculus prescribes
values.

The boundary controls how the pieces of the attractor meet. If the maps are injective on `K`, and
neither of the words `v`, `w` is a prefix of the other, then

`f_v(K) ∩ f_w(K) = f_v(π(P)) ∩ f_w(π(P))`

(`TauCeti.IFS.IsCodingMap.wordMap_image_inter_wordMap_image`): two pieces meet only at images of
boundary points. The coding map fails to be injective only through the critical set: two sequences
have the same image exactly when they are equal, or when after a common beginning they continue with
sequences of the same image and different first terms, which are then critical
(`TauCeti.IFS.IsCodingMap.apply_eq_apply_iff`).

The post-critical set is mapped into itself by the shift
(`TauCeti.IFS.shift_mem_postCriticalSet`), and it is empty exactly when the images `F i '' K` are
pairwise disjoint (`TauCeti.IFS.IsCodingMap.postCriticalSet_eq_empty_iff`).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, §1, in particular Definitions 1.6 and 1.12.
-/

public section

open Function PiNat Set

namespace TauCeti.IFS

variable {ι X : Type*} [MetricSpace X]

section Defs

variable (F : IFS ι X) (π : (ℕ → ι) → X)

/-- The critical set of an iterated function system `F` with coding map `π`: the sequences whose
image lies in the images of `range π` under two different maps of the system. -/
def criticalSet : Set (ℕ → ι) :=
  {ω | ∃ i j, i ≠ j ∧ π ω ∈ F i '' range π ∩ F j '' range π}

/-- The post-critical set of an iterated function system `F` with coding map `π`: the sequences
obtained from the critical ones by deleting a nonempty finite beginning. -/
def postCriticalSet : Set (ℕ → ι) :=
  {τ | ∃ w ≠ [], prependWord w τ ∈ F.criticalSet π}

end Defs

variable {F : IFS ι X} {π : (ℕ → ι) → X} {ω τ : ℕ → ι}

theorem mem_criticalSet :
    ω ∈ F.criticalSet π ↔ ∃ i j, i ≠ j ∧ π ω ∈ F i '' range π ∩ F j '' range π :=
  Iff.rfl

theorem mem_postCriticalSet :
    τ ∈ F.postCriticalSet π ↔ ∃ w ≠ [], prependWord w τ ∈ F.criticalSet π :=
  Iff.rfl

/-- The post-critical set is the union of the images of the critical set under the positive iterates
of the shift. -/
theorem postCriticalSet_eq_iUnion :
    F.postCriticalSet π = ⋃ n : ℕ, (fun ω k ↦ ω (n + 1 + k)) '' F.criticalSet π := by
  ext τ
  simp only [mem_postCriticalSet, mem_iUnion, mem_image]
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨w.length - 1, _, h, funext fun k ↦ ?_⟩
    rw [Nat.sub_add_cancel (List.length_pos_iff.2 hw), prependWord_apply_length_add]
  · rintro ⟨n, ω, hω, rfl⟩
    refine ⟨List.ofFn fun k : Fin (n + 1) ↦ ω k, by simp, ?_⟩
    have h := prependWord_eq_self (w := List.ofFn fun k : Fin (n + 1) ↦ ω k) (y := ω)
      fun k hk ↦ by rw [List.getElem_ofFn]
    rw [List.length_ofFn] at h
    rwa [h]

/-- The post-critical set is mapped into itself by the shift. -/
theorem shift_mem_postCriticalSet (hτ : τ ∈ F.postCriticalSet π) :
    (fun n ↦ τ (n + 1)) ∈ F.postCriticalSet π := by
  obtain ⟨w, -, h⟩ := hτ
  refine ⟨w ++ [τ 0], by simp, ?_⟩
  have hτ : prependWord [τ 0] (fun n ↦ τ (n + 1)) = τ := by
    simpa [add_comm] using prependWord_eq_self (w := [τ 0]) (y := τ) (by simp)
  rwa [prependWord_append, hτ]

namespace IsCodingMap

variable [TopologicalSpace ι]

/-- A sequence is critical exactly when its image is also the image of a sequence with a different
first term. -/
theorem mem_criticalSet_iff (hπ : F.IsCodingMap π) :
    ω ∈ F.criticalSet π ↔ ∃ ω', ω' 0 ≠ ω 0 ∧ π ω' = π ω := by
  constructor
  · -- One of the two indices differs from the first term of `ω`.
    rintro ⟨i, j, hij, ⟨_, ⟨α, rfl⟩, hα⟩, ⟨_, ⟨β, rfl⟩, hβ⟩⟩
    by_cases hi : i = ω 0
    · exact ⟨prependWord [j] β, by simpa [← hi] using hij.symm,
        by rw [hπ.apply_prependWord]; simpa using hβ⟩
    · exact ⟨prependWord [i] α, by simpa using hi, by rw [hπ.apply_prependWord]; simpa using hα⟩
  · rintro ⟨ω', hne, h⟩
    exact ⟨ω' 0, ω 0, hne, ⟨_, mem_range_self _, (hπ.apply_eq ω').symm.trans h⟩,
      ⟨_, mem_range_self _, (hπ.apply_eq ω).symm⟩⟩

/-- The critical set is empty exactly when the images of the range of the coding map under the maps
of the system are pairwise disjoint. -/
theorem criticalSet_eq_empty_iff (hπ : F.IsCodingMap π) :
    F.criticalSet π = ∅ ↔ Pairwise (Disjoint on fun i ↦ F i '' range π) := by
  refine ⟨fun h i j hij ↦ disjoint_left.2 ?_, fun h ↦ eq_empty_of_forall_notMem ?_⟩
  · rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩ hj
    have hα : π (prependWord [i] α) = F i (π α) := by simp [hπ.apply_prependWord]
    exact h.le (show prependWord [i] α ∈ F.criticalSet π from
      ⟨i, j, hij, by rw [hα]; exact mem_image_of_mem _ (mem_range_self α), by rwa [hα]⟩)
  · rintro ω ⟨i, j, hij, hi, hj⟩
    exact disjoint_left.1 (h hij) hi hj

/-- The post-critical set is empty exactly when the images of the range of the coding map under the
maps of the system are pairwise disjoint. -/
theorem postCriticalSet_eq_empty_iff (hπ : F.IsCodingMap π) :
    F.postCriticalSet π = ∅ ↔ Pairwise (Disjoint on fun i ↦ F i '' range π) := by
  rw [← hπ.criticalSet_eq_empty_iff, postCriticalSet_eq_iUnion]
  simp

/-- Every point of the boundary `π '' P`, where `P` is the post-critical set, is the image of a
point of the boundary under one of the maps of the system. -/
theorem image_postCriticalSet_subset (hπ : F.IsCodingMap π) :
    π '' F.postCriticalSet π ⊆ ⋃ i, F i '' (π '' F.postCriticalSet π) := by
  rintro _ ⟨τ, hτ, rfl⟩
  rw [hπ.apply_eq τ]
  exact mem_iUnion.2 ⟨τ 0, mem_image_of_mem _ (mem_image_of_mem _ (shift_mem_postCriticalSet hτ))⟩

/-- **Sequences with the same image.** If the maps of the system are injective on the range of the
coding map, then two sequences have the same image exactly when they are equal, or when after a
common beginning they continue with sequences of the same image and different first terms. By
`TauCeti.IFS.IsCodingMap.mem_criticalSet_iff` the latter are critical. -/
theorem apply_eq_apply_iff (hπ : F.IsCodingMap π) (hinj : ∀ i, InjOn (F i) (range π))
    {ω' : ℕ → ι} :
    π ω = π ω' ↔ ω = ω' ∨ ∃ (w : List ι) (α β : ℕ → ι),
      α 0 ≠ β 0 ∧ π α = π β ∧ ω = prependWord w α ∧ ω' = prependWord w β := by
  constructor
  · intro h
    refine or_iff_not_imp_left.2 fun hne ↦ ?_
    obtain ⟨w, α, β, h0, rfl, rfl⟩ := exists_eq_prependWord_of_ne hne
    rw [hπ.apply_prependWord, hπ.apply_prependWord] at h
    exact ⟨w, α, β, h0, F.injOn_wordMap hπ.mapsTo_range hinj w (mem_range_self α)
      (mem_range_self β) h, rfl, rfl⟩
  · rintro (rfl | ⟨w, α, β, -, h, rfl, rfl⟩)
    · rfl
    · rw [hπ.apply_prependWord, hπ.apply_prependWord, h]

/-- A point of the piece of the word `v` which also lies in the piece of `w` is the image of a
boundary point under `v`, when neither word is a prefix of the other. -/
private theorem wordMap_image_inter_subset (hπ : F.IsCodingMap π)
    (hinj : ∀ i, InjOn (F i) (range π)) {v w : List ι} (hvw : ¬v <+: w) (hwv : ¬w <+: v) :
    F.wordMap v '' range π ∩ F.wordMap w '' range π ⊆
      F.wordMap v '' (π '' F.postCriticalSet π) := by
  rintro _ ⟨⟨_, ⟨α, rfl⟩, rfl⟩, ⟨_, ⟨β, rfl⟩, h⟩⟩
  refine mem_image_of_mem _ (mem_image_of_mem _ ?_)
  -- Strip the common beginning of the words; at the first different letter, `v` followed by `α` is
  -- a critical sequence.
  induction v generalizing w with
  | nil => exact absurd List.nil_prefix hvw
  | cons i v ih =>
    cases w with
    | nil => exact absurd List.nil_prefix hwv
    | cons j w =>
      rw [← hπ.apply_prependWord, ← hπ.apply_prependWord] at h
      by_cases hij : j = i
      · subst j
        refine ih (fun h' ↦ hvw ((List.prefix_cons_inj i).2 h'))
          (fun h' ↦ hwv ((List.prefix_cons_inj i).2 h')) ?_
        rw [hπ.apply_prependWord, hπ.apply_prependWord, wordMap_cons, wordMap_cons,
          Function.comp_apply, Function.comp_apply, ← hπ.apply_prependWord w,
          ← hπ.apply_prependWord v] at h
        rw [← hπ.apply_prependWord, ← hπ.apply_prependWord]
        exact hinj i (mem_range_self _) (mem_range_self _) h
      · exact ⟨i :: v, by simp, hπ.mem_criticalSet_iff.2 ⟨_, by simpa using hij, h⟩⟩

/-- **Two pieces of the attractor meet only at images of boundary points.** Let `K` be the range of
the coding map, let the maps of the system be injective on `K`, and let `P` be the post-critical
set. If neither of the words `v`, `w` is a prefix of the other, then
`f_v(K) ∩ f_w(K) = f_v(π(P)) ∩ f_w(π(P))`. -/
theorem wordMap_image_inter_wordMap_image (hπ : F.IsCodingMap π)
    (hinj : ∀ i, InjOn (F i) (range π)) {v w : List ι} (hvw : ¬v <+: w) (hwv : ¬w <+: v) :
    F.wordMap v '' range π ∩ F.wordMap w '' range π =
      F.wordMap v '' (π '' F.postCriticalSet π) ∩ F.wordMap w '' (π '' F.postCriticalSet π) := by
  refine Subset.antisymm (subset_inter (hπ.wordMap_image_inter_subset hinj hvw hwv) ?_)
    (inter_subset_inter (image_mono (image_subset_range _ _)) (image_mono (image_subset_range _ _)))
  rw [inter_comm]
  exact hπ.wordMap_image_inter_subset hinj hwv hvw

end IsCodingMap

end TauCeti.IFS
