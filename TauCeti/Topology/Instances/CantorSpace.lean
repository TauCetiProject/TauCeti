/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Stream.Init
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.MetricSpace.PiNat
public import TauCeti.Logic.Equiv.BitFlip
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Topology.Baire.Lemmas

/-!
# Word cylinders and coordinate flips in Cantor space

A *word* is a finite list `w : List α`, read left to right. The point `prependWord w x` of
`ℕ → α` starts with the letters of `w` and continues with `x`, and the *word cylinder*
`wordCylinder w` is the set of points that start with `w`, the range of `prependWord w`.
These are the basic open sets of Cantor space `ℕ → Bool` and of Baire space `ℕ → ℕ` indexed by
the word they begin with. Constructions on Cantor space indexed by words, such as the graphs
`G_S` of Kechris, Solecki and Todorcevic, whose edges join `prependWord (s ++ [false]) x` and
`prependWord (s ++ [true]) x`, are phrased in this language.

Mathlib's cylinders `PiNat.cylinder x n` are indexed instead by a point and a length, and
`PiNat.res x n` lists the first `n` values of `x` newest first. The two conventions are related
by `PiNat.wordCylinder_reverse_res`, which says that `wordCylinder (res x n).reverse` is
`cylinder x n`. The point `prependWord w x` is Mathlib's `Stream'.appendStream' w x`, and its
basic API is derived from Mathlib's lemmas about `Stream'.appendStream'`. It is typed as a point
of `ℕ → α` because the type synonym `Stream' α` carries no topology or measurable structure, and
Mathlib's lemmas, phrased through `Stream'.get`, do not apply to evaluation `y n` by `simp` or
`rw`.

The coordinate flip `PiNat.flipAt n` negates the `n`-th coordinate of a point of Cantor space.
It is an involutive homeomorphism, and it maps the cylinder of a word `w` onto the cylinder of
the word obtained by negating the `n`-th letter of `w` (`PiNat.image_flipAt_wordCylinder`). In
particular it exchanges the two halves `wordCylinder (s ++ [false])` and
`wordCylinder (s ++ [true])` of `wordCylinder s` when `s` has length `n`: this is the symmetry
used in Miller's proof that the graphs `G_S` have no countable Baire-measurable coloring, and in
the proof that eventual equality `E₀` is generically ergodic.

## Main definitions

* `PiNat.prependWord w x`: the point that starts with the word `w` and continues with `x`.
* `PiNat.wordCylinder w`: the set of points that start with `w`.
* `PiNat.flipAt n`: the homeomorphism of `ℕ → Bool` negating the `n`-th coordinate.

## Main results

* `PiNat.mem_wordCylinder_iff`: a point lies in `wordCylinder w` iff it agrees with `w` on the
  first `w.length` coordinates. `PiNat.mem_wordCylinder_ofFn_iff` is the version for a word given
  as a function on `Fin n`, and `PiNat.map_range_length_eq_iff_mem_wordCylinder` compares `w` with
  the word of the first `w.length` coordinates.
* `PiNat.exists_eq_prependWord_of_ne`: two different points split after the word of their common
  first coordinates.
* `PiNat.wordCylinder_ofFn`: the cylinder of `List.ofFn y` is the set of points `x` with `x i = y i`
  for all `i : Fin n`.
* `PiNat.wordCylinder_subset_wordCylinder_iff`: over a nontrivial alphabet, inclusion of word
  cylinders is the reverse of the prefix order on words.
* `PiNat.disjoint_wordCylinder_iff`: two word cylinders are disjoint iff neither word is a prefix
  of the other.
* `PiNat.isOpenEmbedding_prependWord`: over a discrete alphabet, `prependWord w` is an open
  embedding onto the clopen set `wordCylinder w`.
* `PiNat.wordCylinder_reverse_res`: `wordCylinder (res x n).reverse = cylinder x n`.
* `PiNat.exists_res_eq`: over a nonempty alphabet, every list is `res x L.length` for some `x`.
* `PiNat.exists_wordCylinder_append_subset_of_mem_nhds`: every neighbourhood of a point of
  `wordCylinder w` contains the cylinder of an extension of `w`.
* `BaireMeasurableSet.exists_isMeagre_wordCylinder_sdiff`: a non-meagre set with the Baire
  property is comeagre in the cylinder of some word.
* `PiNat.exists_prependWord_append_mem_of_dense`: Miller's Lemma 12. Inside a dense open set of
  pairs, every pair of words extends to a pair whose product of cylinders lies in the set.
* `TauCeti.continuous_bitFlip`: flipping one bit is continuous on `ι → Bool`.
* `PiNat.image_flipAt_wordCylinder`: `flipAt n` maps `wordCylinder w` onto the cylinder of `w`
  with its `n`-th letter negated.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Springer-Verlag, 1995, Section 2.D, for
  cylinders indexed by finite sequences in `ℕ → α`.
* B. D. Miller, "The graph-theoretic approach to descriptive set theory", *Bulletin of Symbolic
  Logic* 18 (2012), 554–575, for the graphs `G_S` and the coordinate flip.
* B. D. Miller, *Forceless, ineffective, powerless proofs of descriptive dichotomy theorems.
  Lecture III: the Harrington–Kechris–Louveau theorem* (2009), Lemma 12, p. 7.
-/

public section

open Set Function Topology

namespace PiNat

variable {α : Type*}

/-! ### Prepending a word -/

/-- `prependWord w x` is the point of `ℕ → α` that starts with the letters of the word `w`, read
left to right, and continues with the point `x`: Mathlib's `Stream'.appendStream' w x`, typed as a
point of `ℕ → α`. -/
def prependWord (w : List α) (x : ℕ → α) : ℕ → α :=
  w ++ₛ x

variable {w v : List α} {x y : ℕ → α} {n : ℕ}

/-- Below `w.length`, the coordinates of `prependWord w x` are the letters of `w`. -/
theorem prependWord_apply_of_lt (h : n < w.length) : prependWord w x n = w[n] :=
  Stream'.get_append_left n w x h

@[simp]
theorem prependWord_apply_length_add (w : List α) (x : ℕ → α) (n : ℕ) :
    prependWord w x (w.length + n) = x n :=
  Stream'.get_append_right n w x

/-- From `w.length` on, the coordinates of `prependWord w x` are those of `x`, shifted by
`w.length`. -/
theorem prependWord_apply_of_le (h : w.length ≤ n) : prependWord w x n = x (n - w.length) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simp

@[simp]
theorem prependWord_apply_length (w : List α) (x : ℕ → α) : prependWord w x w.length = x 0 :=
  Stream'.get_append_length w x

@[simp]
theorem prependWord_nil (x : ℕ → α) : prependWord [] x = x :=
  Stream'.nil_append_stream x

@[simp]
theorem prependWord_cons_apply_zero (a : α) (w : List α) (x : ℕ → α) :
    prependWord (a :: w) x 0 = a :=
  prependWord_apply_of_lt (by simp)

@[simp]
theorem prependWord_cons_apply_succ (a : α) (w : List α) (x : ℕ → α) (n : ℕ) :
    prependWord (a :: w) x (n + 1) = prependWord w x n :=
  (rfl)

/-- Prepending `v ++ w` is prepending `w` and then `v`. -/
@[simp]
theorem prependWord_append (v w : List α) (x : ℕ → α) :
    prependWord (v ++ w) x = prependWord v (prependWord w x) :=
  Stream'.append_append_stream v w x

/-- A point is recovered from its first `w.length` coordinates, here given by the word `w`, and
its remaining coordinates. -/
theorem prependWord_eq_self (hy : ∀ i (h : i < w.length), y i = w[i]) :
    prependWord w (fun n => y (w.length + n)) = y := by
  ext n
  rcases lt_or_ge n w.length with h | h
  · rw [prependWord_apply_of_lt h, hy n h]
  · rw [prependWord_apply_of_le h, Nat.add_sub_cancel' h]

/-- Two different points split at the first coordinate where they differ: both start with the word
`w` of their common coordinates, and they continue with points whose first coordinates differ. -/
theorem exists_eq_prependWord_of_ne (h : x ≠ y) :
    ∃ (w : List α) (x' y' : ℕ → α), x' 0 ≠ y' 0 ∧ x = prependWord w x' ∧ y = prependWord w y' := by
  refine ⟨List.ofFn fun i : Fin (firstDiff x y) ↦ x i, fun n ↦ x (firstDiff x y + n),
    fun n ↦ y (firstDiff x y + n), apply_firstDiff_ne h, ?_, ?_⟩
  · simpa using (prependWord_eq_self (w := List.ofFn fun i : Fin (firstDiff x y) ↦ x i)
      (y := x) (by simp)).symm
  · simpa using (prependWord_eq_self (w := List.ofFn fun i : Fin (firstDiff x y) ↦ x i)
      (y := y) fun i hi ↦ by
        simpa using (apply_eq_of_lt_firstDiff (by simpa using hi)).symm).symm

/-- Prepending a fixed word is injective. -/
theorem prependWord_injective (w : List α) : Injective (prependWord w) :=
  Stream'.append_right_injective w

@[simp]
theorem prependWord_inj : prependWord w x = prependWord w y ↔ x = y :=
  (prependWord_injective w).eq_iff

/-- For any topology on the alphabet, prepending a word is continuous for the product topology on
`ℕ → α`. -/
@[fun_prop]
theorem continuous_prependWord [TopologicalSpace α] (w : List α) :
    Continuous (prependWord w) := by
  refine continuous_pi fun n => ?_
  rcases lt_or_ge n w.length with h | h
  · simpa only [prependWord_apply_of_lt h] using continuous_const
  · simpa only [prependWord_apply_of_le h] using continuous_apply _

/-- For any measurable structure on the alphabet, prepending a word is measurable for the product
σ-algebra on `ℕ → α`. -/
@[fun_prop]
theorem measurable_prependWord [MeasurableSpace α] (w : List α) :
    Measurable (prependWord w) := by
  refine Measurable.of_eval fun n => ?_
  rcases lt_or_ge n w.length with h | h
  · simpa only [prependWord_apply_of_lt h] using measurable_const
  · simpa only [prependWord_apply_of_le h] using measurable_pi_apply _

/-! ### Word cylinders -/

/-- The cylinder of the word `w`: the set of points of `ℕ → α` that start with the letters of `w`,
as the range of `prependWord w`. -/
def wordCylinder (w : List α) : Set (ℕ → α) :=
  range (prependWord w)

@[simp]
theorem range_prependWord (w : List α) : range (prependWord w) = wordCylinder w := (rfl)

@[simp]
theorem prependWord_mem_wordCylinder (w : List α) (x : ℕ → α) :
    prependWord w x ∈ wordCylinder w :=
  mem_range_self x

/-- A point lies in the cylinder of `w` iff its first `w.length` coordinates are the letters of
`w`, in order. -/
theorem mem_wordCylinder_iff : y ∈ wordCylinder w ↔ ∀ i (h : i < w.length), y i = w[i] := by
  refine ⟨?_, fun hy => ⟨_, prependWord_eq_self hy⟩⟩
  rintro ⟨x, rfl⟩ i hi
  exact prependWord_apply_of_lt hi

/-- The cylinder of the word `y 0, …, y (n - 1)` is the set of points whose first `n` coordinates
are given by `y`. For `n = 0` it is the whole space. -/
@[simp]
theorem wordCylinder_ofFn {n : ℕ} (y : Fin n → α) :
    wordCylinder (List.ofFn y) = {x | ∀ i : Fin n, x i = y i} := by
  ext x
  simp [mem_wordCylinder_iff, Fin.forall_iff]

/-- A point lies in the cylinder of the word with letters `u 0, …, u (n - 1)` iff its first `n`
coordinates are given by `u`. -/
theorem mem_wordCylinder_ofFn_iff {u : Fin n → α} :
    y ∈ wordCylinder (List.ofFn u) ↔ (fun i : Fin n => y i) = u := by
  simp only [mem_wordCylinder_iff, List.length_ofFn, List.getElem_ofFn, funext_iff, Fin.forall_iff]

/-- A point lies in the cylinder of `w` iff the word of its first `w.length` coordinates is `w`. -/
theorem map_range_length_eq_iff_mem_wordCylinder :
    (List.range w.length).map y = w ↔ y ∈ wordCylinder w := by
  rw [mem_wordCylinder_iff]
  refine ⟨fun h i hi => ?_, fun h => List.ext_getElem (by simp) fun i _ hi => by simp [h i hi]⟩
  have hget := List.getElem_of_eq h (by simpa using hi)
  rwa [List.getElem_map, List.getElem_range] at hget

/-- A point lies in the cylinder of the word of its first `n` coordinates. -/
@[simp]
theorem mem_wordCylinder_map_range (y : ℕ → α) (n : ℕ) :
    y ∈ wordCylinder ((List.range n).map y) := by
  simp [mem_wordCylinder_iff]

@[simp]
theorem wordCylinder_nil : wordCylinder ([] : List α) = univ := by
  simp [eq_univ_iff_forall, mem_wordCylinder_iff]

/-- Over a nonempty alphabet, every word cylinder is nonempty. -/
theorem wordCylinder_nonempty [Nonempty α] (w : List α) : (wordCylinder w).Nonempty :=
  ⟨_, prependWord_mem_wordCylinder w fun _ => Classical.arbitrary α⟩

/-- A longer word has a smaller cylinder. -/
theorem _root_.List.IsPrefix.wordCylinder_subset (h : v <+: w) :
    wordCylinder w ⊆ wordCylinder v := by
  obtain ⟨u, rfl⟩ := h
  rintro _ ⟨x, rfl⟩
  rw [prependWord_append]
  exact prependWord_mem_wordCylinder v _

/-- If `y` starts with both words `v` and `w`, then one of them is a prefix of the other. -/
theorem prefix_or_prefix_of_mem_wordCylinder (hv : y ∈ wordCylinder v)
    (hw : y ∈ wordCylinder w) : v <+: w ∨ w <+: v := by
  rw [mem_wordCylinder_iff] at hv hw
  wlog hvw : v.length ≤ w.length generalizing v w
  · exact (this hw hv (le_of_not_ge hvw)).symm
  refine .inl (List.prefix_iff_eq_take.2 (List.ext_getElem (by simpa using hvw) fun i hi _ => ?_))
  rw [List.getElem_take, ← hv i hi, ← hw i (by omega)]

/-- Over a nontrivial alphabet, inclusion of word cylinders is the reverse of the prefix order on
words. -/
theorem wordCylinder_subset_wordCylinder_iff [Nontrivial α] :
    wordCylinder w ⊆ wordCylinder v ↔ v <+: w := by
  refine ⟨fun h => ?_, List.IsPrefix.wordCylinder_subset⟩
  rcases le_or_gt v.length w.length with hvw | hwv
  · obtain ⟨x⟩ := (inferInstance : Nonempty α)
    refine (prefix_or_prefix_of_mem_wordCylinder (h (prependWord_mem_wordCylinder w fun _ => x))
      (prependWord_mem_wordCylinder w _)).elim id fun hwv' => ?_
    rw [hwv'.eq_of_length_le hvw]
  · obtain ⟨a, ha⟩ := exists_ne v[w.length]
    have := mem_wordCylinder_iff.1 (h (prependWord_mem_wordCylinder w fun _ => a)) w.length hwv
    simp [ha] at this

/-- Over a nonempty alphabet, two word cylinders are disjoint iff neither word is a prefix of the
other. -/
theorem disjoint_wordCylinder_iff [Nonempty α] :
    Disjoint (wordCylinder v) (wordCylinder w) ↔ ¬ (v <+: w ∨ w <+: v) := by
  refine ⟨fun hd h => ?_, fun h => disjoint_left.2 fun y hv hw =>
    h (prefix_or_prefix_of_mem_wordCylinder hv hw)⟩
  rcases h with h | h
  · exact (wordCylinder_nonempty w).ne_empty (hd.eq_bot_of_ge h.wordCylinder_subset)
  · exact (wordCylinder_nonempty v).ne_empty (hd.eq_bot_of_le h.wordCylinder_subset)

/-- The cylinder of `w` is the union of the cylinders of its one-letter extensions. -/
theorem iUnion_wordCylinder_append_singleton (w : List α) :
    ⋃ a, wordCylinder (w ++ [a]) = wordCylinder w := by
  refine Subset.antisymm (iUnion_subset fun a => (List.prefix_append w [a]).wordCylinder_subset)
    ?_
  rintro _ ⟨x, rfl⟩
  refine mem_iUnion.2 ⟨x 0, mem_wordCylinder_iff.2 fun i hi => ?_⟩
  rcases lt_or_ge i w.length with h | h
  · rw [prependWord_apply_of_lt h, List.getElem_append_left h]
  · obtain rfl : i = w.length := by simp at hi; omega
    simp

/-- The points that start with `w` are those of the Mathlib cylinder of length `w.length` around
any one of them. -/
theorem cylinder_eq_wordCylinder (hy : y ∈ wordCylinder w) : cylinder y w.length = wordCylinder w :=
  by
  ext z
  rw [mem_cylinder_iff, mem_wordCylinder_iff]
  rw [mem_wordCylinder_iff] at hy
  exact ⟨fun h i hi => (h i hi).trans (hy i hi), fun h i hi => (h i hi).trans (hy i hi).symm⟩

@[simp]
theorem cylinder_prependWord_length (w : List α) (x : ℕ → α) :
    cylinder (prependWord w x) w.length = wordCylinder w :=
  cylinder_eq_wordCylinder (prependWord_mem_wordCylinder w x)

/-- Mathlib's `res x n` lists the first `n` coordinates of `x` newest first, so its reverse is the
word of the first `n` coordinates of `x`, read left to right. -/
theorem reverse_res (x : ℕ → α) (n : ℕ) : (res x n).reverse = List.ofFn fun i : Fin n => x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ']
    simp [res_succ, ih]

/-- The cylinder of the first `n` letters of `x`, read left to right, is Mathlib's cylinder of
length `n` around `x`. -/
@[simp]
theorem wordCylinder_reverse_res (x : ℕ → α) (n : ℕ) :
    wordCylinder (res x n).reverse = cylinder x n := by
  have hx : x ∈ wordCylinder (res x n).reverse :=
    mem_wordCylinder_iff.2 fun i hi => by simp [reverse_res]
  rw [← cylinder_eq_wordCylinder hx, List.length_reverse, res_length]

/-- Points in the same cylinder of length `n` have the same word of their first `n` coordinates. -/
theorem ofFn_eq_of_mem_cylinder (h : y ∈ cylinder x n) :
    (List.ofFn fun i : Fin n => y i) = List.ofFn fun i : Fin n => x i :=
  congrArg List.ofFn (funext fun i => h i i.isLt)

/-- The word of the first `n` coordinates of `x`, followed by any point `y`, lies in the cylinder of
length `n` around `x`. -/
theorem prependWord_ofFn_mem_cylinder (x y : ℕ → α) (n : ℕ) :
    prependWord (List.ofFn fun i : Fin n => x i) y ∈ cylinder x n := by
  rw [← wordCylinder_reverse_res, reverse_res]
  exact prependWord_mem_wordCylinder _ _

/-- The first `w.length + n` coordinates of `prependWord w x`, newest first, are the first `n`
coordinates of `x`, newest first, followed by the reversed word `w`. -/
@[simp]
theorem res_prependWord_length_add (w : List α) (x : ℕ → α) (n : ℕ) :
    res (prependWord w x) (w.length + n) = res x n ++ w.reverse := by
  induction n with
  | zero =>
    rw [Nat.add_zero, res_zero, List.nil_append, ← List.reverse_inj, reverse_res,
      List.reverse_reverse]
    exact List.ext_getElem (by simp) fun i _ hi => by simp [prependWord_apply_of_lt hi]
  | succ n ih => rw [← Nat.add_assoc, res_succ, ih, prependWord_apply_length_add, res_succ,
      List.cons_append]

/-- The first `w.length + m` coordinates of `prependWord w x`, read left to right, are the letters
of `w` followed by the first `m` coordinates of `x`. -/
theorem ofFn_prependWord (w : List α) (x : ℕ → α) {m n : ℕ} (hn : n = w.length + m) :
    (List.ofFn fun i : Fin n => prependWord w x i) = w ++ List.ofFn fun i : Fin m => x i := by
  subst hn
  rw [← reverse_res, res_prependWord_length_add, List.reverse_append, List.reverse_reverse,
    reverse_res]

/-- Every list over a nonempty alphabet is the list `res x L.length` of the first coordinates,
newest first, of some point `x`. -/
theorem exists_res_eq [Nonempty α] (L : List α) : ∃ x : ℕ → α, res x L.length = L :=
  ⟨prependWord L.reverse fun _ => Classical.arbitrary α, by
    simpa using res_prependWord_length_add L.reverse (fun _ => Classical.arbitrary α) 0⟩

/-- The cylinder of `w` as the intersection of the coordinate conditions it imposes. -/
theorem wordCylinder_eq_iInter (w : List α) :
    wordCylinder w = ⋂ i, ⋂ (h : i < w.length), (fun y : ℕ → α => y i) ⁻¹' {w[i]} := by
  ext y
  simp [mem_wordCylinder_iff]

/-- Over a `T₁` alphabet, every word cylinder is closed in the product topology. -/
theorem isClosed_wordCylinder [TopologicalSpace α] [T1Space α] (w : List α) :
    IsClosed (wordCylinder w) := by
  rw [wordCylinder_eq_iInter]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (continuous_apply i)

/-- Over a discrete alphabet, every word cylinder is open in the product topology. -/
theorem isOpen_wordCylinder [TopologicalSpace α] [DiscreteTopology α] (w : List α) :
    IsOpen (wordCylinder w) :=
  isOpen_iff_mem_nhds.2 fun y hy => by
    rw [← cylinder_eq_wordCylinder hy]
    exact (isOpen_cylinder _ y _).mem_nhds (self_mem_cylinder y _)

/-- Over a discrete alphabet, every word cylinder is clopen in the product topology. -/
theorem isClopen_wordCylinder [TopologicalSpace α] [DiscreteTopology α] (w : List α) :
    IsClopen (wordCylinder w) :=
  ⟨isClosed_wordCylinder w, isOpen_wordCylinder w⟩

/-- Over an alphabet whose singletons are measurable, every word cylinder is measurable for the
product σ-algebra. -/
@[measurability]
theorem measurableSet_wordCylinder [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : List α) : MeasurableSet (wordCylinder w) := by
  rw [wordCylinder_eq_iInter]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_singleton _ |>.preimage (measurable_pi_apply i)

/-- `prependWord w` is a topological embedding: its inverse on `wordCylinder w` forgets the first
`w.length` coordinates. -/
theorem isEmbedding_prependWord [TopologicalSpace α] (w : List α) :
    IsEmbedding (prependWord w) :=
  IsEmbedding.of_leftInverse (f := fun y n => y (w.length + n))
    (fun x => funext fun n => prependWord_apply_length_add w x n)
    (continuous_pi fun _ => continuous_apply _) (continuous_prependWord w)

/-- Over a discrete alphabet, `prependWord w` is an open embedding onto the clopen set
`wordCylinder w`. -/
theorem isOpenEmbedding_prependWord [TopologicalSpace α] [DiscreteTopology α] (w : List α) :
    IsOpenEmbedding (prependWord w) :=
  ⟨isEmbedding_prependWord w, isOpen_wordCylinder w⟩

/-- Over a `T₁` alphabet, `prependWord w` is a closed embedding onto `wordCylinder w`. -/
theorem isClosedEmbedding_prependWord [TopologicalSpace α] [T1Space α] (w : List α) :
    IsClosedEmbedding (prependWord w) :=
  ⟨isEmbedding_prependWord w, isClosed_wordCylinder w⟩

/-- Let the words `c m` increase in the prefix order, with lengths tending to infinity. Then any
points `γ m ∈ wordCylinder (c m)` converge: eventually every coordinate of `γ m` is the letter
that the words spell out at that position. -/
theorem exists_tendsto_of_mem_wordCylinder [TopologicalSpace α] {c : ℕ → List α}
    (hc : ∀ m, c m <+: c (m + 1)) (hlen : Filter.Tendsto (fun m ↦ (c m).length) .atTop .atTop)
    {γ : ℕ → ℕ → α} (hγ : ∀ m, γ m ∈ wordCylinder (c m)) :
    ∃ β, Filter.Tendsto γ .atTop (𝓝 β) := by
  have hmono {m m' : ℕ} (h : m ≤ m') : c m <+: c m' := by
    induction m', h using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ m' _ ih => exact ih.trans (hc m')
  choose N hN using fun j ↦ (hlen.eventually_gt_atTop j).exists
  refine ⟨fun j ↦ (c (N j))[j]'(hN j), tendsto_pi_nhds.2 fun j ↦ tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hlen.eventually_gt_atTop j, Filter.eventually_ge_atTop (N j)] with m hm hNm
  rw [mem_wordCylinder_iff.1 (hγ m) j hm]
  exact (hmono hNm).getElem (hN j)

/-- Over a discrete alphabet, a map `φ` of `ℕ → α` into a pseudometric space is continuous if it
is the uniform limit of approximations `F n` such that `F n x` depends only on the first `n`
coordinates `res x n` of `x`: `F n x` lies within `ε n` of `φ x` for every `x`, and `ε n` tends
to `0`. -/
theorem continuous_of_res_eq_of_dist_le [TopologicalSpace α] [DiscreteTopology α] {X : Type*}
    [PseudoMetricSpace X] {F : ℕ → (ℕ → α) → X} {φ : (ℕ → α) → X} {ε : ℕ → ℝ}
    (hF : ∀ n x y, res x n = res y n → F n x = F n y) (h : ∀ n x, dist (F n x) (φ x) ≤ ε n)
    (hε : Filter.Tendsto ε .atTop (𝓝 0)) : Continuous φ := by
  refine TendstoUniformly.continuous (F := F) (p := .atTop)
    (Metric.tendstoUniformly_iff.2 fun δ hδ ↦ ?_) (.of_forall fun n ↦ ?_)
  · filter_upwards [hε.eventually (gt_mem_nhds hδ)] with n hn x
    rw [dist_comm]
    exact (h n x).trans_lt hn
  · refine IsLocallyConstant.continuous <| (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
    filter_upwards [(isOpen_cylinder _ x n).mem_nhds (self_mem_cylinder x n)] with z hz
    exact hF n z x (res_eq_res.2 fun m hm ↦ mem_cylinder_iff.1 hz m hm)

/-! ### Refinement inside neighbourhoods and dense open sets -/

/-- Every neighbourhood `s` of a point `x` of the cylinder of a word `w` contains the cylinder of
some extension `w ++ a` of `w` that still contains `x`. -/
theorem exists_wordCylinder_append_subset_of_mem_nhds [TopologicalSpace α]
    {s : Set (ℕ → α)} (hs : s ∈ 𝓝 x) (hw : x ∈ wordCylinder w) :
    ∃ a, x ∈ wordCylinder (w ++ a) ∧ wordCylinder (w ++ a) ⊆ s := by
  -- A box around `x` inside `s` constrains only the coordinates of a finite set `I`, so it
  -- contains the cylinder of `x` of any length beyond `I`.
  obtain ⟨u, hus, hu, hx⟩ := mem_nhds_iff.1 hs
  obtain ⟨I, t, ht, hIu⟩ := isOpen_pi_iff.1 hu x hx
  set n := I.sup id + 1
  have hxs : cylinder x n ⊆ s := fun y hy ↦ hus <| hIu fun i hi ↦ by
    rw [mem_cylinder_iff.1 hy i (Nat.lt_succ_of_le (I.le_sup (f := id) hi))]
    exact (ht i hi).2
  have hxL : x ∈ wordCylinder (res x (w.length + n)).reverse := by
    rw [wordCylinder_reverse_res]
    exact self_mem_cylinder x _
  have hpre : w <+: (res x (w.length + n)).reverse := by
    refine (prefix_or_prefix_of_mem_wordCylinder hw hxL).elim id fun h => ?_
    rw [h.eq_of_length_le (by simp)]
  obtain ⟨a, ha⟩ := hpre
  refine ⟨a, ha ▸ hxL, ?_⟩
  rw [ha, wordCylinder_reverse_res]
  exact (cylinder_anti x (Nat.le_add_left n _)).trans hxs

/-- Every neighbourhood of a point `x` contains the cylinder of a word that contains `x`. -/
theorem exists_wordCylinder_subset_of_mem_nhds [TopologicalSpace α]
    {s : Set (ℕ → α)} (hs : s ∈ 𝓝 x) : ∃ w, x ∈ wordCylinder w ∧ wordCylinder w ⊆ s := by
  simpa using exists_wordCylinder_append_subset_of_mem_nhds hs (w := [])
    (by simp [wordCylinder_nil])

/-- **Miller's Lemma 12.** Inside a dense open set `D` of pairs of points of `ℕ → α`, over a
discrete alphabet, every pair of words `(p, q)` extends to a pair of words
`(p ++ a, q ++ b)` whose product of cylinders lies in `D`. -/
theorem exists_prependWord_append_mem_of_dense [TopologicalSpace α] [DiscreteTopology α]
    {D : Set ((ℕ → α) × (ℕ → α))} (hDo : IsOpen D) (hDd : Dense D) (p q : List α) :
    ∃ a b : List α, ∀ y z, (prependWord (p ++ a) y, prependWord (q ++ b) z) ∈ D := by
  -- Over an empty alphabet there are no points, and any words will do.
  cases isEmpty_or_nonempty α
  · exact ⟨[], [], fun y => isEmptyElim (y 0)⟩
  -- A point of `D` in the product of the cylinders of `p` and `q`, and a product of
  -- neighbourhoods of it inside `D`.
  obtain ⟨⟨y₀, z₀⟩, ⟨hy₀, hz₀⟩, hD⟩ := hDd.inter_open_nonempty _
    ((isOpen_wordCylinder p).prod (isOpen_wordCylinder q))
    ((wordCylinder_nonempty p).prod (wordCylinder_nonempty q))
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hDo.mem_nhds hD)
  obtain ⟨a, -, ha⟩ := exists_wordCylinder_append_subset_of_mem_nhds hu hy₀
  obtain ⟨b, -, hb⟩ := exists_wordCylinder_append_subset_of_mem_nhds hv hz₀
  exact ⟨a, b, fun y z => huv ⟨ha (prependWord_mem_wordCylinder _ y),
    hb (prependWord_mem_wordCylinder _ z)⟩⟩

/-- **Miller's Lemma 12** for finitely many pairs of words at once: inside a dense open set `D` of
pairs of points of `ℕ → α`, over a discrete alphabet, a single pair of words `(a, b)` puts the
product of the cylinders of `p ++ a` and `q ++ b` inside `D` for every pair `(p, q)` of a finite
set `S`. -/
theorem exists_forall_prependWord_append_mem_of_dense [TopologicalSpace α] [DiscreteTopology α]
    {D : Set ((ℕ → α) × (ℕ → α))} (hDo : IsOpen D) (hDd : Dense D) {S : Set (List α × List α)}
    (hS : S.Finite) :
    ∃ a b : List α, ∀ r ∈ S, ∀ y z,
      (prependWord (r.1 ++ a) y, prependWord (r.2 ++ b) z) ∈ D := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨[], [], by simp⟩
  | @insert r S _ _ ih =>
    obtain ⟨a, b, hab⟩ := ih
    obtain ⟨a', b', hr⟩ := exists_prependWord_append_mem_of_dense hDo hDd (r.1 ++ a) (r.2 ++ b)
    refine ⟨a ++ a', b ++ b', ?_⟩
    rintro r' (rfl | hr') y z
    · simpa using hr y z
    · simpa using hab r' hr' (prependWord a' y) (prependWord b' z)

/-! ### The coordinate flip of Cantor space -/

/-- The bit flip `TauCeti.bitFlip i` is continuous for the product topology on `ι → Bool`. -/
theorem _root_.TauCeti.continuous_bitFlip {ι : Type*} [DecidableEq ι] (i : ι) :
    Continuous (TauCeti.bitFlip i) := by
  rw [show ⇑(TauCeti.bitFlip i) = fun x ↦ update x i (!x i) from funext (TauCeti.bitFlip_apply i)]
  exact continuous_id.update i (continuous_of_discreteTopology.comp (continuous_apply i))

/-- The homeomorphism of Cantor space `ℕ → Bool` negating the `n`-th coordinate: the bit flip
`TauCeti.bitFlip n`, which is continuous in both directions. -/
def flipAt (n : ℕ) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toEquiv := TauCeti.bitFlip n
  continuous_toFun := TauCeti.continuous_bitFlip n
  continuous_invFun := by
    rw [Equiv.invFun_as_coe, TauCeti.bitFlip_symm]
    exact TauCeti.continuous_bitFlip n

@[simp]
theorem coe_flipAt (n : ℕ) : ⇑(flipAt n) = TauCeti.bitFlip n := (rfl)

@[simp]
theorem symm_flipAt (n : ℕ) : (flipAt n).symm = flipAt n :=
  Homeomorph.toEquiv_injective (TauCeti.bitFlip_symm n)

/-- The coordinate flip is an involution. -/
theorem flipAt_involutive (n : ℕ) : Involutive (flipAt n) :=
  TauCeti.bitFlip_bitFlip n

/-- The coordinate flip at `n` pulls the cylinder of `w` back to the cylinder of `w` with its
`n`-th letter negated; when `w.length ≤ n` the cylinder is unchanged. -/
theorem preimage_flipAt_wordCylinder (n : ℕ) (w : List Bool) :
    flipAt n ⁻¹' wordCylinder w = wordCylinder (w.modify n not) := by
  ext y
  simp only [mem_preimage, mem_wordCylinder_iff, List.length_modify, List.getElem_modify]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rcases eq_or_ne n i with rfl | h
  · simp [Bool.not_eq_eq_eq_not]
  · simp [h, Ne.symm h]

/-- The coordinate flip at `n` maps the cylinder of `w` onto the cylinder of `w` with its `n`-th
letter negated; when `w.length ≤ n` the cylinder is unchanged. -/
theorem image_flipAt_wordCylinder (n : ℕ) (w : List Bool) :
    flipAt n '' wordCylinder w = wordCylinder (w.modify n not) := by
  rw [Homeomorph.image_eq_preimage_symm, symm_flipAt, preimage_flipAt_wordCylinder]

/-- The coordinate flip at `s.length` exchanges `prependWord (s ++ [b]) x` and
`prependWord (s ++ [!b]) x`. -/
theorem flipAt_prependWord_append_singleton (s : List Bool) (b : Bool) (x : ℕ → Bool) :
    flipAt s.length (prependWord (s ++ [b]) x) = prependWord (s ++ [!b]) x := by
  ext m
  rcases eq_or_ne m s.length with rfl | h
  · simp [prependWord_apply_of_lt]
  · rw [coe_flipAt, TauCeti.bitFlip_apply_of_ne h, prependWord_append, prependWord_append]
    rcases lt_or_ge m s.length with hm | hm
    · simp [prependWord_apply_of_lt hm]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_add_one.2 (by omega)
      simp [prependWord_apply_of_le]

/-- The coordinate flip at `s.length` maps the cylinder of `s ++ [b]` onto the cylinder of
`s ++ [!b]`, exchanging the two halves of the cylinder of `s`. -/
theorem image_flipAt_wordCylinder_append_singleton (s : List Bool) (b : Bool) :
    flipAt s.length '' wordCylinder (s ++ [b]) = wordCylinder (s ++ [!b]) := by
  rw [← range_prependWord, ← range_comp]
  exact congrArg range (funext (flipAt_prependWord_append_singleton s b))

end PiNat

/-- A non-meagre set with the Baire property in `ℕ → α` is comeagre in the cylinder of some word.
It is comeagre in a nonempty open set, which contains the cylinder of a long enough prefix of any
of its points. -/
theorem BaireMeasurableSet.exists_isMeagre_wordCylinder_sdiff {α : Type*} [TopologicalSpace α]
    {A : Set (ℕ → α)} (hA : BaireMeasurableSet A) (hn : ¬ IsMeagre A) :
    ∃ w, IsMeagre (PiNat.wordCylinder w \ A) := by
  obtain ⟨u, hu, ⟨x, hx⟩, huA⟩ := hA.exists_isOpen_nonempty_isMeagre_sdiff hn
  obtain ⟨w, -, hw⟩ := PiNat.exists_wordCylinder_subset_of_mem_nhds (hu.mem_nhds hx)
  exact ⟨w, huA.mono (sdiff_subset_sdiff_left hw)⟩
