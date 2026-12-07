/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Monomial
import TauCeti.Combinatorics.Enumerative.Composition

/-!
# Fundamental quasisymmetric polynomials

For a composition `α` of `n` and a finite linearly ordered alphabet `σ`, the *fundamental
quasisymmetric polynomial* `F_α` is the sum of the monomial quasisymmetric polynomials `M_β` over
the compositions `β` of `n` that refine `α`, that is, whose set of partial sums contains that of
`α` (`TauCeti.fundamentalQuasisymmetric`).

It has a second description, as a sum of monomials `x_(f 0) ⋯ x_(f (n-1))`, one for each weakly
increasing word `f : Fin n → σ` that strictly increases at every partial sum of `α`: `f i < f k`
whenever `k = i + 1` is a partial sum `a_0 + ⋯ + a_j` of `α`
(`TauCeti.fundamentalQuasisymmetric_eq_sum_prod_X`). The two descriptions are matched by cutting
a weakly increasing word into its maximal constant runs: the run lengths form a composition `β`,
the run values are a strictly increasing map `Fin β.length → σ`, and `β` refines `α` exactly when
the word strictly increases at every partial sum of `α`.

The fundamental quasisymmetric polynomials are quasisymmetric and homogeneous of degree `n`, and
they are compatible with discarding letters, so that the `F_α` in the alphabets `Fin d` form
compatible families, the fundamental quasisymmetric functions. Over a commutative ring the
expansion inverts by inclusion–exclusion on the sets of partial sums:
`M_α = ∑_β (-1)^(ℓ(β) - ℓ(α)) F_β` over the `β` refining `α`
(`TauCeti.monomialQuasisymmetric_eq_sum_fundamentalQuasisymmetric`). For the composition `(n)`
the word condition is empty, so that `F_(n)` is the complete homogeneous symmetric polynomial
`h_n`, and for the composition `(1, …, 1)` it asks the word to be strictly increasing, so that
`F_(1, …, 1)` is the elementary symmetric polynomial `e_n`.

The `F_α` are the quasisymmetric functions in which Gessel's expansion of skew Schur functions over
standard tableaux and the fundamental theorem of `P`-partitions are stated.

## Main definitions

* `TauCeti.fundamentalQuasisymmetric σ R α`: the fundamental quasisymmetric polynomial `F_α`.

## Main results

* `TauCeti.fundamentalQuasisymmetric_eq_sum_monomialQuasisymmetric`: `F_α = ∑ M_β` over the `β`
  refining `α`.
* `TauCeti.fundamentalQuasisymmetric_eq_sum_prod_X`: `F_α` is the sum of the monomials of the
  weakly increasing words that strictly increase at the partial sums of `α`.
* `TauCeti.monomialQuasisymmetric_eq_sum_fundamentalQuasisymmetric`: the inverse expansion of
  `M_α` in the `F_β`.
* `TauCeti.fundamentalQuasisymmetric_single` and `TauCeti.fundamentalQuasisymmetric_ones`:
  `F_(n) = h_n` and `F_(1, …, 1) = e_n`.
* `TauCeti.isQuasisymmetric_fundamentalQuasisymmetric`,
  `TauCeti.isHomogeneous_fundamentalQuasisymmetric`,
  `TauCeti.killCompl_fundamentalQuasisymmetric` and
  `TauCeti.aeval_snoc_zero_fundamentalQuasisymmetric`.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, Definition 5.2.4 and
  Proposition 5.2.8.
-/

public section

namespace TauCeti

open Finset Finsupp MvPolynomial

variable (σ R : Type*) [Fintype σ] [LinearOrder σ] [CommSemiring R] {n : ℕ}

/-- The **fundamental quasisymmetric polynomial** `F_α` of a composition `α` of `n`: the sum of the
monomial quasisymmetric polynomials `M_β` over the compositions `β` of `n` refining `α`, that is,
whose boundaries (partial sums) contain those of `α`. -/
noncomputable def fundamentalQuasisymmetric (α : Composition n) : MvPolynomial σ R :=
  ∑ β with α.boundaries ⊆ β.boundaries, monomialQuasisymmetric σ R β

/-- `F_α` is the sum of the `M_β` over the compositions `β` refining `α`. -/
theorem fundamentalQuasisymmetric_eq_sum_monomialQuasisymmetric (α : Composition n) :
    fundamentalQuasisymmetric σ R α =
      ∑ β with α.boundaries ⊆ β.boundaries, monomialQuasisymmetric σ R β :=
  (rfl)

variable {σ R}

/-! ### Cutting a weakly increasing word into constant runs -/

section Runs

variable {τ : Type*} [LinearOrder τ]

open Classical in
/-- The composition of `n` that cuts a word `f : Fin n → τ` before each strict ascent: its
boundaries are `0`, `n` and the positions `k = i + 1` with `f i < f k`. For a weakly increasing
word, its blocks are the maximal constant runs of `f`. -/
private noncomputable def ascentComposition (f : Fin n → τ) : Composition n :=
  CompositionAsSet.toComposition
    { boundaries := univ.filter fun j => j = 0 ∨ j = Fin.last n ∨
        ∃ i k : Fin n, (k : ℕ) = i + 1 ∧ k.castSucc = j ∧ f i < f k
      zero_mem := by simp
      getLast_mem := by simp }

private theorem castSucc_mem_boundaries_ascentComposition {f : Fin n → τ} {i k : Fin n}
    (hik : (k : ℕ) = i + 1) : k.castSucc ∈ (ascentComposition f).boundaries ↔ f i < f k := by
  simp only [ascentComposition, CompositionAsSet.toComposition_boundaries, mem_filter, mem_univ,
    true_and]
  refine ⟨?_, fun h => Or.inr (Or.inr ⟨i, k, hik, rfl, h⟩)⟩
  rintro (h | h | ⟨i', k', hik', hk, h⟩)
  · exact absurd (congrArg Fin.val h) (by simp only [Fin.val_castSucc, Fin.val_zero]; omega)
  · exact absurd (congrArg Fin.val h) (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
  · obtain rfl := Fin.castSucc_injective _ hk
    obtain rfl : i' = i := Fin.ext (by omega)
    exact h

/-- Composing a strictly increasing map `φ` with the block index of `β` gives a word whose
ascent composition is `β`. -/
private theorem ascentComposition_comp_index (β : Composition n) {φ : Fin β.length → τ}
    (hφ : StrictMono φ) : ascentComposition (φ ∘ β.index) = β := by
  refine Composition.boundaries_injective (subset_antisymm ?_ ?_) <;>
    refine Composition.boundaries_subset_boundaries_iff.mpr fun i k hik hk => ?_
  · rw [← β.index_lt_index_iff_castSucc_mem_boundaries hik, ← hφ.lt_iff_lt]
    exact (castSucc_mem_boundaries_ascentComposition hik).mp hk
  · exact (castSucc_mem_boundaries_ascentComposition hik).mpr
      (hφ ((β.index_lt_index_iff_castSucc_mem_boundaries hik).mpr hk))

/-- The first position of the block `k` of a composition. -/
private def blockStart (β : Composition n) (k : Fin β.length) : Fin n :=
  β.embedding k ⟨0, β.one_le_blocksFun k⟩

private theorem val_blockStart (β : Composition n) (k : Fin β.length) :
    (blockStart β k : ℕ) = β.sizeUpTo k := by
  simp only [blockStart, Composition.coe_embedding, add_zero]

/-- A weakly increasing word with ascent composition `β` is constant on each block of `β`: its
letter at a position `i` is its letter at the first position of the block of `i`. -/
private theorem apply_blockStart_index {β : Composition n} {f : Fin n → τ} (hf : Monotone f)
    (hβ : ascentComposition f = β) (i : Fin n) : f (blockStart β (β.index i)) = f i := by
  obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing i with
  | _ m ih =>
  rcases (β.sizeUpTo_index_le i).eq_or_lt with h | h
  · rw [show blockStart β (β.index i) = i from Fin.ext (by rw [val_blockStart, h])]
  -- Otherwise the previous position `i'` lies in the same block and carries the same letter.
  let i' : Fin n := ⟨i - 1, by omega⟩
  have hii' : (i : ℕ) = i' + 1 := by simp only [i']; omega
  have hle : i' ≤ i := Fin.le_def.mpr (by simp only [i']; omega)
  have hidx : β.index i' = β.index i := by
    refine le_antisymm (β.index_mono hle) (not_lt.mp fun hlt => ?_)
    have := (β.index_lt_iff i' _).mp (Fin.lt_def.mp hlt)
    simp only [i'] at this
    omega
  have hnot : ¬ f i' < f i := fun hlt => by
    have hmem := (castSucc_mem_boundaries_ascentComposition hii').mpr hlt
    rw [hβ, ← β.index_lt_index_iff_castSucc_mem_boundaries hii', hidx] at hmem
    exact lt_irrefl _ hmem
  rw [← hidx, ih i' (by simp only [i']; omega) i' rfl]
  exact le_antisymm (hf hle) (not_lt.mp hnot)

/-- The letters of a weakly increasing word with ascent composition `β` at the first positions of
the blocks of `β` strictly increase. -/
private theorem strictMono_apply_blockStart {β : Composition n} {f : Fin n → τ} (hf : Monotone f)
    (hβ : ascentComposition f = β) : StrictMono fun k => f (blockStart β k) := by
  intro k k' hkk'
  -- The position `q` just before the start `p` of the block `k'` lies at or after the start of the
  -- block `k`, and `f` strictly ascends from `q` to `p`.
  have hlt : β.sizeUpTo k < β.sizeUpTo k' :=
    (β.sizeUpTo_strict_mono k.isLt).trans_le (β.monotone_sizeUpTo (Fin.lt_def.mp hkk'))
  have hp := val_blockStart β k'
  let q : Fin n := ⟨β.sizeUpTo k' - 1, by omega⟩
  have hpq : (blockStart β k' : ℕ) = q + 1 := by simp only [q]; omega
  have hmem : (blockStart β k').castSucc ∈ (ascentComposition f).boundaries := by
    rw [hβ, β.mem_boundaries_iff]
    exact ⟨k', by rw [Fin.val_castSucc, hp]⟩
  calc f (blockStart β k) ≤ f q :=
        hf (Fin.le_def.mpr (by simp only [q, val_blockStart]; omega))
    _ < f (blockStart β k') := (castSucc_mem_boundaries_ascentComposition hpq).mp hmem

/-- A word strictly increases at every interior boundary of `α` exactly when its ascent
composition refines `α`. -/
private theorem boundaries_subset_ascentComposition_iff {α : Composition n} {f : Fin n → τ} :
    α.boundaries ⊆ (ascentComposition f).boundaries ↔
      ∀ i k : Fin n, (k : ℕ) = i + 1 → k.castSucc ∈ α.boundaries → f i < f k := by
  rw [Composition.boundaries_subset_boundaries_iff]
  exact ⟨fun h i k hik hk => (castSucc_mem_boundaries_ascentComposition hik).mp (h i k hik hk),
    fun h i k hik hk => (castSucc_mem_boundaries_ascentComposition hik).mpr (h i k hik hk)⟩

end Runs

omit [Fintype σ] [LinearOrder σ] in
/-- The monomial of the word `φ ∘ β.index`, which repeats the letter `φ k` along the block `k` of
`β`, is `∏ₖ x_(φ k)^(β_k)`. -/
private theorem prod_X_comp_index (β : Composition n) (φ : Fin β.length → σ) :
    ∏ i, (X (φ (β.index i)) : MvPolynomial σ R) =
      monomial (∑ k, single (φ k) (β.blocksFun k)) 1 := by
  rw [← β.prod_prod_apply_embedding, monomial_sum_one]
  simp only [Composition.index_embedding, prod_const, card_univ, Fintype.card_fin,
    X_pow_eq_monomial]

open Classical in
/-- `M_β` is the sum of the monomials `x_(f 0) ⋯ x_(f (n-1))` over the weakly increasing words `f`
whose maximal constant runs are the blocks of `β`. -/
private theorem monomialQuasisymmetric_eq_sum_ascentComposition (β : Composition n) :
    monomialQuasisymmetric σ R β =
      ∑ f with Monotone f ∧ ascentComposition f = β, ∏ i, X (f i) := by
  rw [monomialQuasisymmetric_def]
  refine sum_nbij' (fun φ => φ ∘ β.index) (fun f k => f (blockStart β k)) ?_ ?_ ?_ ?_ ?_
  · intro φ hφ
    have hφ : StrictMono φ := (mem_filter.mp hφ).2
    exact mem_filter.mpr ⟨mem_univ _, hφ.monotone.comp β.index_mono,
      ascentComposition_comp_index β hφ⟩
  · intro f hf
    obtain ⟨-, hf, hβ⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_univ _, strictMono_apply_blockStart hf hβ⟩
  · intro φ _
    funext k
    simp only [Function.comp_apply, blockStart, Composition.index_embedding]
  · intro f hf
    obtain ⟨-, hf, hβ⟩ := mem_filter.mp hf
    funext i
    exact apply_blockStart_index hf hβ i
  · intro φ _
    exact (prod_X_comp_index β φ).symm

open Classical in
/-- **The monomial description of `F_α`**: `F_α` is the sum of the monomials
`x_(f 0) ⋯ x_(f (n-1))` over the weakly increasing words `f : Fin n → σ` with `f i < f k` whenever
`k = i + 1` is a boundary of `α`, that is, a partial sum of its parts. -/
theorem fundamentalQuasisymmetric_eq_sum_prod_X (α : Composition n) :
    fundamentalQuasisymmetric σ R α =
      ∑ f with Monotone f ∧
          ∀ i k : Fin n, (k : ℕ) = i + 1 → k.castSucc ∈ α.boundaries → f i < f k,
        ∏ i, X (f i) := by
  -- Group the words by their ascent compositions, which are exactly the compositions refining `α`.
  rw [fundamentalQuasisymmetric_eq_sum_monomialQuasisymmetric,
    ← sum_fiberwise_of_maps_to (g := ascentComposition)
      (t := univ.filter fun β : Composition n => α.boundaries ⊆ β.boundaries)
      fun f hf => mem_filter.mpr
        ⟨mem_univ _, boundaries_subset_ascentComposition_iff.mpr (mem_filter.mp hf).2.2⟩]
  refine sum_congr rfl fun β hβ => ?_
  rw [monomialQuasisymmetric_eq_sum_ascentComposition, filter_filter]
  refine sum_congr (filter_congr fun f _ => ?_) fun _ _ => rfl
  constructor
  · rintro ⟨hf, rfl⟩
    exact ⟨⟨hf, boundaries_subset_ascentComposition_iff.mp (mem_filter.mp hβ).2⟩, rfl⟩
  · rintro ⟨⟨hf, -⟩, h⟩
    exact ⟨hf, h⟩

/-- `F_α` is quasisymmetric. -/
theorem isQuasisymmetric_fundamentalQuasisymmetric (α : Composition n) :
    (fundamentalQuasisymmetric σ R α).IsQuasisymmetric :=
  (mem_quasisymmetricSubalgebra _).mp <| Subalgebra.sum_mem _ fun β _ =>
    (mem_quasisymmetricSubalgebra _).mpr (isQuasisymmetric_monomialQuasisymmetric β)

/-- `F_α` is homogeneous of degree `n`, the sum of the parts of `α`. -/
theorem isHomogeneous_fundamentalQuasisymmetric (α : Composition n) :
    (fundamentalQuasisymmetric σ R α).IsHomogeneous n :=
  IsHomogeneous.sum _ _ _ fun β _ => isHomogeneous_monomialQuasisymmetric β

/-- **Discarding letters preserves `F_α`**: for a strictly increasing map of finite alphabets
`f : τ → σ`, discarding the letters outside the range of `f`, and renaming `x_(f j)` to `x_j`, turns
`F_α` over `σ` into `F_α` over `τ`. -/
theorem killCompl_fundamentalQuasisymmetric {τ : Type*} [Fintype τ] [LinearOrder τ] {f : τ → σ}
    (hf : StrictMono f) (α : Composition n) :
    killCompl hf.injective (fundamentalQuasisymmetric σ R α) = fundamentalQuasisymmetric τ R α := by
  simp only [fundamentalQuasisymmetric_eq_sum_monomialQuasisymmetric, map_sum,
    killCompl_monomialQuasisymmetric hf]

/-- **Setting the last variable to zero preserves `F_α`**: evaluating `F_α` in `d + 1` variables at
`x_0, …, x_(d-1), 0` gives `F_α` in `d` variables. -/
@[simp]
theorem aeval_snoc_zero_fundamentalQuasisymmetric (d : ℕ) (α : Composition n) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
        (fundamentalQuasisymmetric (Fin (d + 1)) R α) =
      fundamentalQuasisymmetric (Fin d) R α := by
  simp only [fundamentalQuasisymmetric_eq_sum_monomialQuasisymmetric, map_sum,
    aeval_snoc_zero_monomialQuasisymmetric]

/-- Changing the coefficients along a ring homomorphism fixes `F_α`. -/
@[simp]
theorem map_fundamentalQuasisymmetric {S : Type*} [CommSemiring S] (f : R →+* S)
    (α : Composition n) :
    map f (fundamentalQuasisymmetric σ R α) = fundamentalQuasisymmetric σ S α := by
  simp only [fundamentalQuasisymmetric_eq_sum_monomialQuasisymmetric, map_sum,
    map_monomialQuasisymmetric]

/-! ### The compositions `(1, …, 1)` and `(n)` -/

open Classical in
/-- **`F_(1, …, 1)` is the elementary symmetric polynomial `e_n`**: every position is a boundary of
`(1, …, 1)`, so the words of `F_(1, …, 1)` are the strictly increasing ones, which correspond to
the `n`-element sets of letters. -/
@[simp]
theorem fundamentalQuasisymmetric_ones (n : ℕ) :
    fundamentalQuasisymmetric σ R (Composition.ones n) = esymm σ R n := by
  rw [fundamentalQuasisymmetric_eq_sum_prod_X, esymm]
  have hcond (f : Fin n → σ) : (Monotone f ∧ ∀ i k : Fin n, (k : ℕ) = i + 1 →
      k.castSucc ∈ (Composition.ones n).boundaries → f i < f k) ↔ StrictMono f := by
    simp only [Composition.boundaries_ones, mem_univ, forall_const]
    refine ⟨fun ⟨hf, h⟩ a b hab => ?_, fun hf => ⟨hf.monotone, fun i k hik => hf
      (Fin.lt_def.mpr (by omega))⟩⟩
    have := Fin.lt_def.mp hab
    have := b.isLt
    exact (h a ⟨a + 1, by omega⟩ rfl).trans_le (hf (Fin.le_def.mpr (by simp only; omega)))
  rw [filter_congr fun f _ => hcond f]
  refine sum_nbij (fun f => univ.image f) (fun f hf => ?_) (fun f hf g hg hfg => ?_)
    (fun t ht => ?_) (fun f hf => ?_)
  · rw [mem_powersetCard, card_image_of_injective _ (mem_filter.mp hf).2.injective, card_univ,
      Fintype.card_fin]
    exact ⟨subset_univ _, rfl⟩
  · refine Set.range_injOn_strictMono_of_wellFoundedLT (mem_filter.mp hf).2 (mem_filter.mp hg).2 ?_
    simpa only [coe_image, coe_univ, Set.image_univ] using congrArg ((↑) : Finset σ → Set σ) hfg
  · have ht := (mem_powersetCard.mp ht).2
    refine ⟨t.orderEmbOfFin ht, mem_filter.mpr ⟨mem_univ _, (t.orderEmbOfFin ht).strictMono⟩, ?_⟩
    simp only [image_orderEmbOfFin_univ]
  · exact (prod_image fun a _ b _ h => (mem_filter.mp hf).2.injective h).symm

open Classical in
/-- **`F_(n)` is the complete homogeneous symmetric polynomial `h_n`**: the composition `(n)` has no
interior boundaries, so the words of `F_(n)` are all the weakly increasing ones, which correspond to
the multisets of `n` letters. -/
@[simp]
theorem fundamentalQuasisymmetric_single (h : 0 < n) :
    fundamentalQuasisymmetric σ R (Composition.single n h) = hsymm σ R n := by
  rw [fundamentalQuasisymmetric_eq_sum_prod_X, hsymm]
  have hcond (f : Fin n → σ) : (Monotone f ∧ ∀ i k : Fin n, (k : ℕ) = i + 1 →
      k.castSucc ∈ (Composition.single n h).boundaries → f i < f k) ↔ Monotone f := by
    refine ⟨And.left, fun hf => ⟨hf, fun i k hik hk => ?_⟩⟩
    rw [Composition.boundaries_single, mem_insert, mem_singleton, Fin.ext_iff, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_zero, Fin.val_last] at hk
    have := k.isLt
    omega
  rw [filter_congr fun f _ => hcond f]
  -- A weakly increasing word is the sorted list of the multiset of its letters.
  refine sum_nbij (fun f => (⟨univ.val.map f, by simp⟩ : Sym σ n)) (fun _ _ => mem_univ _)
    (fun f hf g hg hfg => ?_) (fun s _ => ?_) (fun f _ => ?_)
  · have hfg : (List.ofFn f : Multiset σ) = List.ofFn g := by
      simpa only [Fin.univ_val_map] using congrArg Subtype.val hfg
    exact List.ofFn_injective (List.Perm.eq_of_sortedLE
      (List.sortedLE_ofFn_iff.mpr (mem_filter.mp hf).2)
      (List.sortedLE_ofFn_iff.mpr (mem_filter.mp hg).2) (Multiset.coe_eq_coe.mp hfg))
  · set l := s.val.sort
    have hl : l.length = n := by rw [Multiset.length_sort, s.property]
    have hof : List.ofFn (fun i : Fin n => l.get (Fin.cast hl.symm i)) = l := by
      rw [← List.ofFn_congr hl, List.ofFn_get]
    refine ⟨fun i => l.get (Fin.cast hl.symm i), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [← List.sortedLE_ofFn_iff, hof]
      exact (Multiset.pairwise_sort s.val _).sortedLE
    · refine Subtype.ext ?_
      simp only [Fin.univ_val_map, hof, l, Multiset.sort_eq]
  · simp only [prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]

/-! ### The inverse expansion -/

/-- The composition of `n` with boundaries `α.boundaries ∪ s`. -/
private noncomputable def unionBoundaries (α : Composition n) (s : Finset (Fin (n + 1))) :
    Composition n :=
  CompositionAsSet.toComposition
    { boundaries := α.boundaries ∪ s
      zero_mem := mem_union_left _ α.toCompositionAsSet.zero_mem
      getLast_mem := mem_union_left _ α.toCompositionAsSet.getLast_mem }

private theorem boundaries_unionBoundaries (α : Composition n) (s : Finset (Fin (n + 1))) :
    (unionBoundaries α s).boundaries = α.boundaries ∪ s :=
  CompositionAsSet.toComposition_boundaries _

/-- **Inclusion–exclusion over refinements**: for `γ` refining `α`, the alternating sum
`∑ (-1)^(ℓ(β) - ℓ(α))` over the compositions `β` refining `α` and refined by `γ` is `1` when
`γ = α` and `0` otherwise. -/
private theorem sum_neg_one_pow_length_sub_length {α γ : Composition n}
    (hαγ : α.boundaries ⊆ γ.boundaries) :
    ∑ β : Composition n with α.boundaries ⊆ β.boundaries ∧ β.boundaries ⊆ γ.boundaries,
        (-1 : ℤ) ^ (β.length - α.length) =
      if γ = α then 1 else 0 := by
  -- `β ↦ β.boundaries \ α.boundaries` is a bijection onto the subsets of
  -- `γ.boundaries \ α.boundaries`, and the difference of lengths is the size of that subset.
  have hiff : γ.boundaries \ α.boundaries = ∅ ↔ γ = α :=
    ⟨fun h => Composition.boundaries_injective
      (subset_antisymm (sdiff_eq_empty_iff_subset.mp h) hαγ), fun h => by rw [h, Finset.sdiff_self]⟩
  rw [← if_congr hiff rfl rfl, ← sum_powerset_neg_one_pow_card]
  refine sum_nbij' (fun β => β.boundaries \ α.boundaries) (unionBoundaries α) ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_filter.mp hβ).2.2 subset_rfl)
  · intro s hs
    have hs := mem_powerset.mp hs
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩ <;> rw [boundaries_unionBoundaries]
    · exact subset_union_left
    · exact union_subset hαγ (hs.trans sdiff_subset)
  · intro β hβ
    apply Composition.boundaries_injective
    rw [boundaries_unionBoundaries, union_sdiff_of_subset (mem_filter.mp hβ).2.1]
  · intro s hs
    rw [boundaries_unionBoundaries, union_sdiff_left, sdiff_eq_self_of_disjoint
      (disjoint_of_subset_left (mem_powerset.mp hs) disjoint_sdiff_self_left)]
  · intro β hβ
    have hβ := (mem_filter.mp hβ).2.1
    rw [card_sdiff_of_subset hβ, β.card_boundaries_eq_succ_length,
      α.card_boundaries_eq_succ_length, Nat.add_sub_add_right]

/-- **The monomial quasisymmetric polynomials in terms of the fundamental ones**: over a
commutative ring, `M_α = ∑_β (-1)^(ℓ(β) - ℓ(α)) F_β`, the sum over the compositions `β` refining
`α`. -/
theorem monomialQuasisymmetric_eq_sum_fundamentalQuasisymmetric {R : Type*} [CommRing R]
    (α : Composition n) :
    monomialQuasisymmetric σ R α =
      ∑ β with α.boundaries ⊆ β.boundaries,
        (-1 : ℤ) ^ (β.length - α.length) • fundamentalQuasisymmetric σ R β := by
  simp_rw [fundamentalQuasisymmetric_eq_sum_monomialQuasisymmetric, Finset.smul_sum]
  rw [sum_comm' (t' := univ.filter fun γ : Composition n => α.boundaries ⊆ γ.boundaries)
    (s' := fun γ => univ.filter fun β : Composition n =>
      α.boundaries ⊆ β.boundaries ∧ β.boundaries ⊆ γ.boundaries) fun β γ => by
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨h₁, h₂⟩ => ⟨⟨h₁, h₂⟩, h₁.trans h₂⟩, fun ⟨h, _⟩ => h⟩]
  simp_rw [← Finset.sum_smul]
  rw [sum_eq_single_of_mem α (mem_filter.mpr ⟨mem_univ _, Finset.Subset.rfl⟩) fun γ hγ hne => by
    rw [sum_neg_one_pow_length_sub_length (mem_filter.mp hγ).2, ite_eq_right hne, zero_smul],
    sum_neg_one_pow_length_sub_length Finset.Subset.rfl, ite_eq_left rfl, one_smul]

end TauCeti
