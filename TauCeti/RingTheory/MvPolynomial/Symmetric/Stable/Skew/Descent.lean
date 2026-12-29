/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.Kostka
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Descent
import TauCeti.Order.Monotone.FiberCard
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
where the sorted word of the entries increases. So the standard tableaux without a descent at `i`
are counted by the semistandard tableaux in which the letter `i` occurs twice and each of the other
letters below `n - 1` once, and by the symmetry of `s_(λ/μ)` this number does not depend on which
letter is repeated. The second one holds because reversing the order of the variables fixes
`s_(λ/μ)` and sends the fundamental quasisymmetric function `F_α` to `F_(αʳ)`.

For example, of the two standard tableaux of shape `(2, 1)` one has the descent set `{0}` and the
other the descent set `{1}`.

## Main results

* `TauCeti.skewKostkaNumber_card_filter_eq`: the number of semistandard tableaux whose entries are
  the letters of a weakly increasing word `f` is the number of standard tableaux `T` with
  `f i < f (i + 1)` at each descent `i` of `T`.
* `TauCeti.SkewStandardYoungTableau.card_mem_descents_eq`: the number of standard tableaux of a skew
  shape with a descent at `i` does not depend on `i`.
* `TauCeti.SkewStandardYoungTableau.card_image_descents_eq` and
  `TauCeti.SkewStandardYoungTableau.sum_image_descents`: the descent sets and their mirror images
  are equidistributed.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19, Proposition 7.19.9.
-/

public section

open Finset

namespace TauCeti

variable {inner outer : YoungDiagram}

/-! ### Standardization and contents -/

open MvPolynomial in
/-- **Semistandard tableaux of a given content, by standardization**: for a weakly increasing word
`f` of length `|λ| - |μ|`, the number of semistandard tableaux of shape `λ/μ` whose entries are the
letters of `f`, with multiplicities, is the number of standard tableaux `T` of shape `λ/μ` such that
`f i < f (i + 1)` for every descent `i` of `T`. -/
theorem skewKostkaNumber_card_filter_eq {f : Fin (outer.card - inner.card) → ℕ} (hf : Monotone f) :
    skewKostkaNumber inner outer (fun k => #{i | f i = k}) =
      #{T : SkewStandardYoungTableau inner outer | ∀ i j : Fin (outer.card - inner.card),
        (i : ℕ) ∈ T.descents → (j : ℕ) = i + 1 → f i < f j} := by
  classical
  obtain ⟨m, hm⟩ := (univ.image f).exists_nat_subset_range
  have hlt (i) : f i < m := mem_range.mp (hm (mem_image_of_mem f (mem_univ i)))
  -- Both sides are the coefficient of `x_(f 0) ⋯ x_(f (n - 1))` in `s_(λ/μ)`.
  let e (g : Fin (outer.card - inner.card) → Fin m) : Fin m →₀ ℕ := ∑ i, Finsupp.single (g i) 1
  have he (g) (k : Fin m) : e g k = #{i | g i = k} := by
    simp [e, Finsupp.single_apply, eq_comm (a := k)]
  let F : Fin (outer.card - inner.card) → Fin m := fun i => ⟨f i, hlt i⟩
  have hF : Monotone F := fun _ _ h => hf h
  have hcontent : ⇑(Finsupp.mapDomain Fin.val (e F)) = fun k => #{i | f i = k} := by
    funext k
    simp [e, F, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, Finsupp.single_apply,
      eq_comm (a := k)]
  have heF {g : Fin (outer.card - inner.card) → Fin m} (hg : Monotone g) : e F = e g ↔ g = F := by
    refine ⟨fun h => hg.eq_of_card_filter_eq hF fun k => ?_, fun h => h ▸ rfl⟩
    rw [← he, ← he, h]
  have hX (g : Fin (outer.card - inner.card) → Fin m) :
      ∏ i, X (g i) = (monomial (e g) 1 : MvPolynomial (Fin m) ℕ) := by
    simp only [e, monomial_sum_one, X]
  have h := coeff_skewSchurPoly_eq_skewKostkaNumber (R := ℕ) (inner := inner) (outer := outer) (e F)
  rw [hcontent, Nat.cast_id, skewSchurPoly_eq_sum_sum_prod_X] at h
  rw [← h, card_filter]
  simp only [hX, coeff_sum, coeff_monomial]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_congr rfl fun g hg => if_congr (heF (mem_filter.mp hg).2.1) rfl rfl, sum_ite_eq']
  simp only [mem_filter_univ, hF, true_and, F, Fin.mk_lt_mk]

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
