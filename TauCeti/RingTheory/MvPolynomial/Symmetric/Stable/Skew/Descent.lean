/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.Kostka
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Descent
import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.SkewSchur
import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Reverse
import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.SkewSchur
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Symmetric

/-!
# Symmetries of the descents of standard skew tableaux

Let `λ/μ` be a skew shape with `n` cells. The descent set of a standard tableau of shape `λ/μ`,
whose entries are `0, …, n - 1`, is a subset of `{0, …, n - 2}`. Since the skew Schur function
`s_(λ/μ)` is symmetric, Gessel's expansion of it over the standard tableaux gives two symmetries of
the distribution of the descent sets:

* for each `i < n - 1` there are equally many standard tableaux with a descent at `i`;
* the descent sets `Des(T)` and `{n - 2 - d : d ∈ Des(T)}` are equidistributed.

For the first one, a semistandard tableau is determined by its content and its standardization, and
the tableaux of a given content standardize to the standard tableaux whose descents are at places
where the sorted word of the entries increases (`TauCeti.skewKostkaNumber_card_filter_eq`). So the
standard tableaux without a descent at `i` are counted by the semistandard tableaux in which the
letter `i` occurs twice and each of the other letters below `n - 1` once, and by the symmetry of
`s_(λ/μ)` this number does not depend on which letter is repeated. The second one holds because
reversing the order of the variables fixes `s_(λ/μ)` and sends the fundamental quasisymmetric
function `F_α` to `F_(αʳ)`.

For example, of the two standard tableaux of shape `(2, 1)` one has the descent set `{0}` and the
other the descent set `{1}`.

## Main results

* `TauCeti.SkewStandardYoungTableau.card_mem_descents_eq`: the number of standard tableaux of a skew
  shape with a descent at `i` does not depend on `i`.
* `TauCeti.SkewStandardYoungTableau.card_image_descents_eq` and
  `TauCeti.SkewStandardYoungTableau.sum_image_descents`: the descent sets and their mirror images
  are equidistributed.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19, Proposition 7.19.9.
* C. Defant (AxiomProver), AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0), files `DescentSymmetry.lean` and
  `PrincipalSpecialization.lean` in `EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/`.
  The count of the tableaux with a descent at `i` is the theorem
  `card_filter_mem_skewSytDescentSet_eq` there, and its proof here follows the same route, a sorted
  word with one repeated letter and the symmetry of `s_(λ/μ)`. The equidistribution of the mirror
  images is `card_filter_skewSytDescentSet_eq_image_tsub` there, proved by induction on the descent
  set instead of by the reversal of quasisymmetric functions, and `sum_image_descents` is the
  counterpart of `sum_comp_image_tsub`.
-/

public section

open Finset

namespace TauCeti

variable {inner outer : YoungDiagram}

namespace SkewStandardYoungTableau

/-! ### The number of tableaux with a descent at a given place -/

/-- The standard tableaux of shape `λ/μ` without a descent at `i` are as many as the semistandard
tableaux of shape `λ/μ` in which the letter `i` occurs twice and each other letter below
`|λ| - |μ| - 1` once. -/
theorem card_notMem_descents_eq_skewKostkaNumber {i : ℕ} (hi : i + 1 < outer.card - inner.card) :
    #{T : SkewStandardYoungTableau inner outer | i ∉ T.descents} =
      skewKostkaNumber inner outer fun k =>
        if k = i then 2 else if k < outer.card - inner.card - 1 then 1 else 0 := by
  -- The sorted word with these letters is `0, …, i, i, …, n - 2`, which increases after every
  -- position other than `i`.
  let f : Fin (outer.card - inner.card) → ℕ := fun k => if (k : ℕ) ≤ i then k else k - 1
  have hf : Monotone f := fun a b hab => by
    have : (a : ℕ) ≤ b := hab
    dsimp only [f]
    split_ifs <;> omega
  have hcontent (k : ℕ) : #{x | f x = k} =
      if k = i then 2 else if k < outer.card - inner.card - 1 then 1 else 0 := by
    split_ifs with hki hkn
    · have : ({x | f x = k} : Finset (Fin (outer.card - inner.card))) =
          {⟨i, by omega⟩, ⟨i + 1, hi⟩} := by
        ext x
        simp only [f, mem_filter_univ, mem_insert, mem_singleton, Fin.ext_iff]
        split_ifs <;> omega
      rw [this, card_pair (by simp [Fin.ext_iff])]
    · refine card_eq_one.mpr ⟨⟨if k < i then k else k + 1, by split_ifs <;> omega⟩, ?_⟩
      ext x
      simp only [f, mem_filter_univ, mem_singleton, Fin.ext_iff]
      split_ifs <;> omega
    · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x _ => ?_)
      dsimp only [f]
      split_ifs <;> omega
  rw [← funext hcontent, skewKostkaNumber_card_filter_eq hf]
  refine congrArg card (filter_congr fun T _ => ⟨fun hT a b ha hab => ?_, fun hT h => ?_⟩)
  · have hai : (a : ℕ) ≠ i := fun h => hT (h ▸ ha)
    dsimp only [f]
    split_ifs <;> omega
  · simpa [f] using hT ⟨i, by omega⟩ ⟨i + 1, hi⟩ h rfl

/-- **The descents of the standard tableaux of a skew shape are uniformly spread**: for a shape
`λ/μ` with `n` cells and any `i, j < n - 1`, there are as many standard tableaux of shape `λ/μ` with
a descent at `i` as there are with a descent at `j`. -/
theorem card_mem_descents_eq (inner outer : YoungDiagram) {i j : ℕ}
    (hi : i + 1 < outer.card - inner.card) (hj : j + 1 < outer.card - inner.card) :
    #{T : SkewStandardYoungTableau inner outer | i ∈ T.descents} =
      #{T : SkewStandardYoungTableau inner outer | j ∈ T.descents} := by
  -- Exchanging the letters `i` and `j` exchanges the two contents.
  have h : #{T : SkewStandardYoungTableau inner outer | i ∉ T.descents} =
      #{T : SkewStandardYoungTableau inner outer | j ∉ T.descents} := by
    rw [card_notMem_descents_eq_skewKostkaNumber hi, card_notMem_descents_eq_skewKostkaNumber hj,
      ← skewKostkaNumber_comp_perm inner outer _ (Equiv.swap i j)]
    congr 1
    funext k
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> omega
  have hi' := card_filter_add_card_filter_not (s := univ)
    fun T : SkewStandardYoungTableau inner outer => i ∈ T.descents
  have hj' := card_filter_add_card_filter_not (s := univ)
    fun T : SkewStandardYoungTableau inner outer => j ∈ T.descents
  omega

/-! ### The mirror image of the descent set -/

/-- The mirror image of the descent set of a standard skew tableau with `n` cells lies in
`{0, …, n - 2}`. -/
private theorem image_descents_subset_range (T : SkewStandardYoungTableau inner outer) :
    T.descents.image (outer.card - inner.card - 2 - ·) ⊆ range (outer.card - inner.card - 1) :=
  image_subset_iff.mpr fun d hd => by
    have := mem_range.mp (T.descents_subset_range hd)
    exact mem_range.mpr (by omega)

/-- **The descent sets of the standard tableaux of a skew shape and their mirror images are
equidistributed**: for a shape `λ/μ` with `n` cells and every set `S`, there are as many standard
tableaux `T` of shape `λ/μ` with `{n - 2 - d : d ∈ Des(T)} = S` as there are with `Des(T) = S`. -/
theorem card_image_descents_eq (inner outer : YoungDiagram) (S : Finset ℕ) :
    #{T : SkewStandardYoungTableau inner outer |
        T.descents.image (outer.card - inner.card - 2 - ·) = S} =
      #{T : SkewStandardYoungTableau inner outer | T.descents = S} := by
  classical
  by_cases hS : S ⊆ range (outer.card - inner.card - 1)
  swap
  · rw [filter_false_of_mem fun T _ h => hS (h.symm.trans_subset T.image_descents_subset_range),
      filter_false_of_mem fun T _ h => hS (h.symm.trans_subset T.descents_subset_range)]
  -- Compare the coordinates of `ι(s_(λ/μ))`, which the reversal fixes, at the fundamental
  -- quasisymmetric function of the composition cut after the positions in `S`.
  have h := congrArg (fun x => (QuasisymmetricFunction.fundamentalBasis ℤ).repr x
      ⟨outer.card - inner.card, Composition.ofDescentSet _ S⟩)
    (QuasisymmetricFunction.reverse_toQuasisymmetricFunction
      (SymmetricFunction.skewSchur ℤ inner outer))
  simp only [SymmetricFunction.toQuasisymmetricFunction_skewSchur, map_sum,
    QuasisymmetricFunction.reverse_of,
    stableQuasisymmetricReverse_stableFundamentalQuasisymmetric,
    descentComposition_eq_ofDescentSet,
    Composition.reverse_ofDescentSet (descents_subset_range _)] at h
  simpa [← stableFundamentalQuasisymmetricBasis_apply, Finsupp.single_apply, Finset.sum_boole,
    Composition.ofDescentSet_inj hS (image_descents_subset_range _),
    Composition.ofDescentSet_inj hS (descents_subset_range _), eq_comm (a := S)] using h

/-- **Statistics of the descent set and of its mirror image have the same sum** over the standard
tableaux of a skew shape `λ/μ` with `n` cells: `∑_T G({n - 2 - d : d ∈ Des(T)}) = ∑_T G(Des(T))`
for every function `G` of the descent set. -/
theorem sum_image_descents {M : Type*} [AddCommMonoid M] (inner outer : YoungDiagram)
    (G : Finset ℕ → M) :
    ∑ T : SkewStandardYoungTableau inner outer,
        G (T.descents.image (outer.card - inner.card - 2 - ·)) =
      ∑ T : SkewStandardYoungTableau inner outer, G T.descents := by
  have key (g : SkewStandardYoungTableau inner outer → Finset ℕ)
      (hg : ∀ T, g T ⊆ range (outer.card - inner.card - 1)) :
      ∑ T, G (g T) =
        ∑ S ∈ (range (outer.card - inner.card - 1)).powerset, #{T | g T = S} • G S := by
    rw [← sum_fiberwise_of_maps_to (g := g) fun T _ => mem_powerset.mpr (hg T)]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_congr rfl fun T hT => congrArg G (mem_filter.mp hT).2, sum_const]
  rw [key _ image_descents_subset_range, key _ descents_subset_range]
  simp only [card_image_descents_eq]

end SkewStandardYoungTableau

end TauCeti
