/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Algebra.MvPolynomial.Rename
public import TauCeti.Data.Finsupp.Multiset
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric
import TauCeti.Algebra.BigOperators.Finset.Erase
import TauCeti.Data.Fintype.Fiber

/-!
# The monomial expansion of a Schur polynomial

The Schur polynomial `s_μ` is a sum of one monomial per semistandard tableau, so its coefficient at
an exponent vector `d` is the Kostka number counting the tableaux of shape `μ` and content `d`
(`TauCeti.coeff_schurPoly`).  That content is a *function* on the alphabet, while the Kostka
numbers `TauCeti.kostkaNumber` are indexed by a *partition*: the two differ by sorting the
exponents into decreasing order.  This file closes that gap and reads off the expansion of a Schur
polynomial in the monomial symmetric polynomials `MvPolynomial.msymm`,

`s_μ = ∑_{ν ⊢ n} K_{μν} m_ν`,

with the Kostka numbers as its coefficients.

The bridge is the symmetry of `s_μ`.  Sorting the exponents of a monomial is a permutation of the
alphabet, and a permutation of the alphabet does not change the coefficients of a symmetric
polynomial, so the coefficient of `s_μ` at an arbitrary exponent vector of total degree `n` is its
coefficient at the sorted one, which `TauCeti.coeff_schurPoly_partWeight` already computes as a
Kostka number.  Concretely, `TauCeti.weightPartition` records the multiset of nonzero exponents of
a monomial, `TauCeti.exists_perm_mapDomain_eq_partWeight` produces the permutation that sorts them,
and `TauCeti.coeff_schurPoly_eq_kostkaNumber` is the resulting coefficient formula.

The sum runs over *all* partitions of `n`, with no bound relating the number of parts of `ν` to the
size of the alphabet: a partition with more parts than the alphabet has letters contributes nothing
because its monomial symmetric polynomial vanishes there (`TauCeti.msymm_eq_zero_of_card_lt`).
Over a nontrivial commutative semiring, it vanishes only in this case (`TauCeti.msymm_eq_zero_iff`),
exactly as the Schur polynomial itself vanishes for such a shape
(`TauCeti.schurPoly_eq_zero_iff`).

## Main definitions

* `TauCeti.weightSym`: the multiset of letters of a monomial of total degree `n`, as an element of
  `Sym σ n`.
* `TauCeti.weightPartition`: the partition of `n` recording the multiset of nonzero exponents of a
  monomial of total degree `n`.
* `TauCeti.symmetricMsymm`: the monomial symmetric polynomial `m_ν` as an element of the algebra of
  symmetric polynomials.

## Main results

* `TauCeti.exists_perm_mapDomain_eq_partWeight`: a monomial of total degree `n` is a permutation of
  the alphabet away from the sorted monomial `TauCeti.partWeight` of its
  `TauCeti.weightPartition`.
* `TauCeti.exists_perm_mapDomain_eq_of_weightPartition_eq`: over any alphabet, two monomials with
  the same partition of exponents differ by a permutation of the alphabet.
  `TauCeti.exists_perm_mapDomain_eq_of_sigma_eq` is the same statement for the index
  `⟨s.degree, weightPartition s rfl⟩ : Σ n, n.Partition` of a monomial, which renaming the letters
  injectively does not change (`TauCeti.sigma_mk_weightPartition_mapDomain`,
  `TauCeti.sigma_mk_weightPartition_embDomain`).
* `TauCeti.weightPartition_dominates_of_min_le`: moving a pair of exponents of a monomial closer
  together, keeping the degree, lowers the partition of its exponents in the dominance order.
  `TauCeti.sym2_eq_of_weightPartition_eq`: if the partition does not change, the pair is only
  exchanged.
* `TauCeti.coeff_msymm`: a monomial symmetric polynomial has coefficient `1` at the monomials of
  its shape and `0` at every other monomial.
  `TauCeti.coeff_msymm_eq_ite` states this with no hypothesis on the degree, using
  `TauCeti.degree_eq_of_map_support_eq`: the shape of a monomial determines its degree.
* `TauCeti.eq_sum_smul_msymm_of_coeff`: a homogeneous polynomial whose coefficients depend only on
  the partition of the exponents is the corresponding combination of monomial symmetric
  polynomials.
* `TauCeti.msymm_eq_zero_iff`: over a nontrivial coefficient semiring, a monomial symmetric
  polynomial vanishes exactly when its partition has more parts than the alphabet has letters.
  `TauCeti.symmetricMsymm_eq_zero_iff` is the same statement in the algebra of symmetric
  polynomials.
* `TauCeti.coeff_schurPoly_eq_kostkaNumber`: **the coefficient of `s_μ` at any monomial of degree
  `n` is a Kostka number**, that of `μ` and the partition of the monomial's exponents.
* `TauCeti.schurPoly_eq_sum_kostkaNumber_smul_msymm`: **the monomial expansion**
  `s_μ = ∑_ν K_{μν} m_ν`, writing a Schur polynomial as the combination of the monomial symmetric
  polynomials whose coefficients are the Kostka numbers.  This is the expansion only: neither family
  is linearly independent as indexed here, both containing zero terms whenever the partition has
  more parts than the alphabet has letters.  Restricted to the partitions the alphabet does record
  they *are* bases, and the Kostka numbers a genuine change-of-basis matrix, which is
  `TauCeti/RingTheory/MvPolynomial/Symmetric/Schur/Basis.lean`.
* `TauCeti.degree_partWeight`, `TauCeti.weightPartition_partWeight` and
  `TauCeti.coeff_msymm_partWeight`: the sorted monomial of a partition the alphabet records has
  degree `n` and shape that partition, so `m_ν` is the indicator of its own sorted monomial.  This
  is what makes the monomial symmetric polynomials independent.
* `TauCeti.symmetricMsymm_notMem_span`: if `ν` has at most as many parts as the alphabet has
  letters, then `m_ν` is not a combination of other monomial symmetric polynomials.
* `TauCeti.coeff_msymm_mapDomain_rowLenWeight`: in `Fin N`, every rearrangement of the monomial
  `x₀^{ν₀} x₁^{ν₁} ⋯` has coefficient `1` in `m_ν`.
* `TauCeti.coeff_sum_smul_msymm`: the coefficient of `∑_ν c ν • m_ν` at a monomial of degree `n`
  is `c` at the partition of its exponents.
* `TauCeti.prod_map_weightPartition_parts`, `TauCeti.sum_map_weightPartition_parts`: a product
  (sum) over the parts of the partition of the exponents of a monomial is the product (sum) over
  any finite set of letters containing those occurring in it.
* `TauCeti.isHomogeneous_msymm`: a monomial symmetric polynomial is homogeneous.
  `TauCeti.degree_eq_of_mem_support_msymm`, `TauCeti.weightPartition_eq_of_mem_support_msymm`:
  every monomial occurring in `m_ν` has degree `n` and exponents forming the partition `ν`.
* `TauCeti.weightPartition_mapDomain`, `TauCeti.weightPartition_rowLenWeight`: renaming the letters
  injectively keeps the partition of the exponents, and the exponents of `x₀^{ν₀} x₁^{ν₁} ⋯` have
  partition `ν`.
* `TauCeti.aeval_snoc_zero_msymm`: **stability**, setting the last variable to zero turns `m_ν` in
  `d + 1` variables into `m_ν` in `d` variables.
* `MvPolynomial.map_msymm`: changing the coefficients fixes `m_ν`.

## Implementation notes

One general fact is used and kept `private` here rather than stated for its own sake: that two
families on a finite type taking the same multiset of values differ by a permutation of the index
type.  It is the shape of the sorting argument in this file and has no other consumer yet.

## References

* [W. Fulton, *Young Tableaux*][fulton1997], Section 2.2, where `s_λ = ∑_μ K_{λμ} m_μ` is read off
  the tableau definition.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.10.
-/

public section

namespace TauCeti

open Finset MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}

/-! ### The partition of the exponents of a monomial -/

/-- **The multiset of letters of a monomial** of total degree `n`, read as an element of
`Sym σ n`: the letter `x` occurs as often as the exponent of `x` prescribes. -/
noncomputable def weightSym (d : σ →₀ ℕ) (h : d.degree = n) : Sym σ n :=
  ⟨d.toMultiset, (Finsupp.card_toMultiset_eq_degree d).trans h⟩

omit [Fintype σ] [DecidableEq σ] in
@[simp]
theorem coe_weightSym (d : σ →₀ ℕ) (h : d.degree = n) :
    (weightSym d h : Multiset σ) = d.toMultiset :=
  (rfl)

/-- **The partition of the exponents of a monomial** of total degree `n`: its parts are the nonzero
exponents, so it is the shape of the monomial once its exponents are sorted decreasingly. -/
noncomputable def weightPartition (d : σ →₀ ℕ) (h : d.degree = n) : n.Partition :=
  Nat.Partition.ofSym (weightSym d h)

omit [Fintype σ] in
/-- The parts of the partition of the exponents of a monomial are the exponents of the letters that
actually occur in it. -/
@[simp]
theorem weightPartition_parts (d : σ →₀ ℕ) (h : d.degree = n) :
    (weightPartition d h).parts = Multiset.map d d.support.val := by
  have hdedup : d.toMultiset.dedup = d.support.val :=
    congrArg Finset.val (Finsupp.toFinset_toMultiset d)
  -- `Nat.Partition.ofSym` is a bare structure instance, carrying no lemma for its `parts` field,
  -- so the only way in is to unfold it (and `weightPartition`) definitionally.
  change d.toMultiset.dedup.map (fun a => Multiset.count a d.toMultiset) = _
  rw [hdedup]
  exact Multiset.map_congr rfl fun a _ => Finsupp.count_toMultiset d a

omit [Fintype σ] in
/-- **The partition of the exponents of a squarefree monomial** `∏_{i ∈ S} xᵢ` is `(1^#S)`. -/
theorem weightPartition_sum_single_one (S : Finset σ)
    (h : (∑ i ∈ S, Finsupp.single i 1 : σ →₀ ℕ).degree = n) :
    weightPartition (∑ i ∈ S, Finsupp.single i 1) h = Nat.Partition.ones n := by
  have hsupp : (∑ i ∈ S, Finsupp.single i 1 : σ →₀ ℕ).support = S := by
    ext i
    simp [Finsupp.single_apply]
  have hn : #S = n := by simpa [map_sum] using h
  refine Nat.Partition.ext ?_
  rw [weightPartition_parts, Nat.Partition.ones_parts, hsupp, Multiset.eq_replicate]
  refine ⟨by rw [Multiset.card_map, card_val, hn], fun b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hb
  simp [Finsupp.single_apply, mem_val.mp hi]

/-- A monomial has one nonzero exponent per letter occurring in it, so the partition of its
exponents has no more parts than the alphabet has letters. -/
theorem card_parts_weightPartition_le (d : σ →₀ ℕ) (h : d.degree = n) :
    (weightPartition d h).parts.card ≤ Fintype.card σ := by
  rw [weightPartition_parts, Multiset.card_map]
  exact Finset.card_le_univ d.support

omit [Fintype σ] [DecidableEq σ] in
/-- **An exponent vector whose nonzero exponents are the parts of a partition of `n` has degree
`n`.** -/
theorem degree_eq_of_map_support_eq {d : σ →₀ ℕ} (ν : n.Partition)
    (h : d.support.val.map d = ν.parts) : d.degree = n := by
  rw [Finsupp.degree_apply, Finset.sum_eq_multiset_sum, h, ν.parts_sum]

omit [Fintype σ] in
/-- **A product over the parts of the partition of the exponents is a product over the letters**:
for `φ : ℕ → M` with `φ 0 = 1`, the product of `φ` over the parts of the partition of the exponents
of `d` is `∏ₓ φ (d x)`, over any finite set of letters containing those occurring in `d`, each
letter not occurring in `d` contributing `φ 0 = 1`. -/
@[to_additive /-- **A sum over the parts of the partition of the exponents is a sum over the
letters**: for `φ : ℕ → M` with `φ 0 = 0`, the sum of `φ` over the parts of the partition of the
exponents of `d` is `∑ₓ φ (d x)`, over any finite set of letters containing those occurring in
`d`, each letter not occurring in `d` contributing `φ 0 = 0`. -/]
theorem prod_map_weightPartition_parts {M : Type*} [CommMonoid M] {φ : ℕ → M} (hφ : φ 0 = 1)
    {s : Finset σ} (d : σ →₀ ℕ) (h : d.degree = n) (hs : d.support ⊆ s) :
    ((weightPartition d h).parts.map φ).prod = ∏ x ∈ s, φ (d x) := by
  rw [weightPartition_parts, Multiset.map_map, Finset.prod_map_val]
  exact Finsupp.prod_of_support_subset d hs (fun _ k => φ k) fun _ _ => hφ

omit [Fintype σ] in
/-- For `φ : ℕ → M` with `φ 0 = 0`, two exponent vectors agreeing away from `i ≠ j` have sums of
`φ` over the parts of their partitions differing only by the contributions of `i` and `j`. -/
private theorem sum_map_weightPartition_parts_add {M : Type*} [AddCommMonoid M] {φ : ℕ → M}
    (hφ : φ 0 = 0) {a e : σ →₀ ℕ} (ha : a.degree = n) (he : e.degree = n) {i j : σ} (hij : i ≠ j)
    (hl : ∀ l, l ≠ i → l ≠ j → e l = a l) :
    ((weightPartition e he).parts.map φ).sum + (φ (a i) + φ (a j)) =
      ((weightPartition a ha).parts.map φ).sum + (φ (e i) + φ (e j)) := by
  set s := a.support ∪ e.support ∪ {i, j}
  rw [sum_map_weightPartition_parts hφ e he (s := s) (by intro l; simp +contextual [s]),
    sum_map_weightPartition_parts hφ a ha (s := s) (by intro l; simp +contextual [s])]
  exact Finset.sum_add_add_eq_sum_add_add_of_eq_outside_two (s := s)
    (f := fun l ↦ φ (e l)) (g := fun l ↦ φ (a l)) (by simp [s]) (by simp [s]) hij
    fun l _ hi hj ↦ by rw [hl l hi hj]

omit [Fintype σ] in
/-- **Moving a pair of exponents closer together lowers the partition of the exponents** in the
dominance order: if two monomials `xᵃ` and `xᵉ` of the same degree agree away from `i ≠ j`, and
`min aᵢ aⱼ ≤ min eᵢ eⱼ`, then the partition of the exponents of `a` dominates that of `e`. -/
theorem weightPartition_dominates_of_min_le {a e : σ →₀ ℕ} (ha : a.degree = n)
    (he : e.degree = n) {i j : σ} (hij : i ≠ j) (hl : ∀ l, l ≠ i → l ≠ j → e l = a l)
    (hm : min (a i) (a j) ≤ min (e i) (e j)) :
    (weightPartition a ha).Dominates (weightPartition e he) := by
  -- The degrees agree, so `eᵢ + eⱼ = aᵢ + aⱼ`.
  have hs := sum_map_weightPartition_parts_add (φ := id) rfl ha he hij hl
  rw [Multiset.map_id, Multiset.map_id, Nat.Partition.parts_sum, Nat.Partition.parts_sum] at hs
  refine Nat.Partition.dominates_iff_forall_sum_map_min_le.2 fun k ↦ ?_
  have := sum_map_weightPartition_parts_add (Nat.min_zero k) ha he hij hl
  simp only [id] at hs
  -- For a fixed sum `x + y`, the value `min k x + min k y` can only grow with `min x y`.
  omega

omit [Fintype σ] in
/-- **Two monomials of the same shape that agree away from `i ≠ j` have the same pair of exponents
at `i` and `j`**, possibly exchanged. -/
theorem sym2_eq_of_weightPartition_eq {a b : σ →₀ ℕ} (ha : a.degree = n) (hb : b.degree = n)
    (h : weightPartition a ha = weightPartition b hb) {i j : σ} (hij : i ≠ j)
    (hl : ∀ l, l ≠ i → l ≠ j → b l = a l) : s(b i, b j) = s(a i, a j) := by
  -- The numbers of boxes in the first `k` columns agree, so the contributions of `i` and `j` do.
  have hcol (k : ℕ) : min k (a i) + min k (a j) = min k (b i) + min k (b j) := by
    have := sum_map_weightPartition_parts_add (Nat.min_zero k) ha hb hij hl
    rw [h] at this
    omega
  -- For `k` at least all four exponents, the contributions are the sums of the two pairs.
  have hsum : a i + a j = b i + b j := by
    have := hcol (a i + a j + b i + b j)
    omega
  -- Taking `k` to be the minimum of one pair shows that it is at most the minimum of the other.
  have hmin : min (a i) (a j) = min (b i) (b j) := by
    have := hcol (min (a i) (a j))
    have := hcol (min (b i) (b j))
    omega
  -- A pair of numbers is determined by its sum and its minimum, up to exchange.
  rw [Sym2.eq_iff]
  omega

omit [Fintype σ] in
/-- **Renaming the letters injectively does not change the partition of the exponents** of a
monomial: the nonzero exponents are carried along with their letters. -/
theorem weightPartition_mapDomain {τ : Type*} [DecidableEq τ] {f : σ → τ}
    (hf : Function.Injective f) (d : σ →₀ ℕ) (h : (d.mapDomain f).degree = n) :
    weightPartition (d.mapDomain f) h =
      weightPartition d ((Finsupp.degree_mapDomain f d).symm.trans h) := by
  refine Nat.Partition.ext ?_
  rw [weightPartition_parts, weightPartition_parts, Finsupp.mapDomain_support_of_injective hf,
    Finset.image_val_of_injOn hf.injOn, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => Finsupp.mapDomain_apply_of_injective hf d a

/-! ### Sorting the exponents of a monomial -/

omit [DecidableEq σ] in
/-- **The exponents of a monomial**, as a multiset: the exponents of the letters that occur,
together with a zero for each letter that does not. -/
private theorem map_univ_val (d : σ →₀ ℕ) :
    Multiset.map d univ.val
      = Multiset.map d d.support.val
        + Multiset.replicate (Fintype.card σ - d.support.card) 0 := by
  classical
  have hval : (univ : Finset σ).val = d.support.val + d.supportᶜ.val := by
    rw [Finset.compl_eq_univ_sdiff, Finset.sdiff_val,
      add_tsub_cancel_of_le (Finset.val_le_iff.mpr d.support.subset_univ)]
  have hzero : Multiset.map d d.supportᶜ.val
      = Multiset.replicate (Fintype.card σ - d.support.card) 0 := by
    rw [Multiset.map_congr rfl (g := fun _ => (0 : ℕ)) fun x hx =>
      Finsupp.notMem_support_iff.mp (Finset.mem_compl.mp hx), Multiset.map_const']
    exact congrArg (Multiset.replicate · 0) (Finset.card_compl d.support)
  rw [hval, Multiset.map_add, hzero]

omit [DecidableEq σ] in
/-- **The exponents of a sorted monomial**, as a multiset: the parts of the partition, together
with a zero for each letter beyond them.  The hypothesis is what keeps every part inside the
alphabet. -/
private theorem map_univ_val_partWeight (ν : n.Partition)
    (hν : ν.parts.card ≤ Fintype.card σ) :
    Multiset.map (partWeight σ ν) univ.val
      = ν.parts + Multiset.replicate (Fintype.card σ - ν.parts.card) 0 := by
  have hlen : (ν.parts.sort (· ≥ ·)).length = ν.parts.card := Multiset.length_sort _
  -- The alphabet is indexed by `Fin (Fintype.card σ)`, hence by `List.range (Fintype.card σ)`.
  have hval : Multiset.map (Fin.val : Fin (Fintype.card σ) → ℕ) (univ : Finset _).val
      = Multiset.range (Fintype.card σ) := by
    rw [← Finset.range_val, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, Finset.map_val]
    rfl
  have hreindex : Multiset.map (partWeight σ ν) univ.val
      = ((List.range (Fintype.card σ)).map
          fun i => (ν.parts.sort (· ≥ ·)).getD i 0 : List ℕ) := by
    calc Multiset.map (partWeight σ ν) univ.val
        = Multiset.map ((fun i : ℕ => (ν.parts.sort (· ≥ ·)).getD i 0) ∘
            ((Fin.val : Fin (Fintype.card σ) → ℕ) ∘ (Fintype.equivFin σ))) univ.val :=
          Multiset.map_congr rfl fun x _ => by
            rw [partWeight_apply, YoungDiagram.rowLen_ofPartition]; rfl
      _ = ((List.range (Fintype.card σ)).map
            fun i => (ν.parts.sort (· ≥ ·)).getD i 0 : List ℕ) := by
          rw [← Multiset.map_map, ← Multiset.map_map, Multiset.map_univ_val_equiv, hval]
          rfl
  -- Sorted decreasingly, the exponents are the parts of `ν` followed by zeros.
  have hlist : ((List.range (Fintype.card σ)).map fun i => (ν.parts.sort (· ≥ ·)).getD i 0)
      = ν.parts.sort (· ≥ ·)
        ++ List.replicate (Fintype.card σ - (ν.parts.sort (· ≥ ·)).length) 0 := by
    refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
    rw [List.getElem_map, List.getElem_range]
    rcases lt_or_ge i (ν.parts.sort (· ≥ ·)).length with hi | hi
    · rw [List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]
    · rw [List.getElem_append_right hi, List.getElem_replicate,
        List.getD_eq_default _ _ hi]
  rw [hreindex, hlist, ← Multiset.coe_add, Multiset.sort_eq, Multiset.coe_replicate, hlen]

/-- **A monomial of total degree `n` is a rearrangement of the sorted monomial of its shape**: some
permutation of the alphabet carries it to the exponent vector `TauCeti.partWeight` recording the
parts of its `TauCeti.weightPartition`. -/
theorem exists_perm_mapDomain_eq_partWeight (d : σ →₀ ℕ) (h : d.degree = n) :
    ∃ e : Equiv.Perm σ, Finsupp.mapDomain e d = partWeight σ (weightPartition d h) := by
  obtain ⟨e, he⟩ := Function.exists_perm_of_map_univ_eq (u := ⇑d)
    (v := ⇑(partWeight σ (weightPartition d h)))
    (by rw [map_univ_val d, map_univ_val_partWeight _ (card_parts_weightPartition_le d h),
      weightPartition_parts, Multiset.card_map]; rfl)
  refine ⟨e, Finsupp.ext fun y => ?_⟩
  rw [← Finsupp.equivMapDomain_eq_mapDomain (e : σ ≃ σ) d, Finsupp.equivMapDomain_apply]
  have hy := congrFun he (e.symm y)
  rw [Function.comp_apply, Equiv.apply_symm_apply] at hy
  exact hy.symm

/-- **Two monomials with the same partition of exponents are rearrangements of each other**: some
permutation of the alphabet, which need not be finite, carries the one exponent vector to the
other. -/
theorem exists_perm_mapDomain_eq_of_weightPartition_eq {α : Type*} [DecidableEq α]
    {d₁ d₂ : α →₀ ℕ} (h₁ : d₁.degree = n) (h₂ : d₂.degree = n)
    (h : weightPartition d₁ h₁ = weightPartition d₂ h₂) :
    ∃ e : Equiv.Perm α, Finsupp.mapDomain e d₁ = d₂ := by
  -- Both are supported in a common finite set of letters, where each is a rearrangement of the
  -- same sorted monomial.
  obtain ⟨s, hs₁, hs₂⟩ : ∃ s : Finset α, d₁.support ⊆ s ∧ d₂.support ⊆ s :=
    ⟨_, Finset.subset_union_left, Finset.subset_union_right⟩
  have hrange {d : α →₀ ℕ} (hd : d.support ⊆ s) : ∃ f : s →₀ ℕ, f.mapDomain (↑) = d :=
    ⟨_, Finsupp.mapDomain_comapDomain _ Subtype.val_injective d fun i hi => ⟨⟨i, hd hi⟩, rfl⟩⟩
  obtain ⟨f₁, rfl⟩ := hrange hs₁
  obtain ⟨f₂, rfl⟩ := hrange hs₂
  rw [weightPartition_mapDomain Subtype.val_injective,
    weightPartition_mapDomain Subtype.val_injective] at h
  obtain ⟨e₁, he₁⟩ := exists_perm_mapDomain_eq_partWeight f₁ _
  obtain ⟨e₂, he₂⟩ := exists_perm_mapDomain_eq_partWeight f₂ _
  rw [h, ← he₂] at he₁
  -- On the common letters, the permutation is `e₁` followed by the inverse of `e₂`.
  have hf : f₁.mapDomain (e₁.trans e₂.symm) = f₂ := by
    have := congrArg (Finsupp.mapDomain e₂.symm) he₁
    simpa only [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id,
      Equiv.coe_trans] using this
  refine ⟨Equiv.Perm.ofSubtype (e₁.trans e₂.symm), ?_⟩
  have hcomp : ⇑(Equiv.Perm.ofSubtype (e₁.trans e₂.symm)) ∘ ((↑) : s → α) =
      (↑) ∘ ⇑(e₁.trans e₂.symm) :=
    funext fun i => Equiv.Perm.ofSubtype_apply_coe _ i
  rw [← hf]
  simp only [← Finsupp.mapDomain_comp, hcomp]

/-! ### The partition of the exponents as a sigma index

The monomial basis of the symmetric functions is indexed by `Σ n, n.Partition`, and a monomial `s`
contributes to the index `⟨s.degree, weightPartition s rfl⟩`. The following lemmas move this index
along equalities of degrees, which the dependent pair absorbs. -/

/-- The index of a monomial `s` in `Σ n, n.Partition` may be written with any proof that `s` has
degree `n`. -/
theorem sigma_mk_weightPartition_eq {α : Type*} [DecidableEq α] (s : α →₀ ℕ) {n : ℕ}
    (h : s.degree = n) :
    (⟨s.degree, weightPartition s rfl⟩ : Σ n : ℕ, n.Partition) = ⟨n, weightPartition s h⟩ := by
  subst h
  rfl

/-- **Renaming the letters injectively does not change the index of a monomial** in
`Σ n, n.Partition`. -/
theorem sigma_mk_weightPartition_mapDomain {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (s : α →₀ ℕ) :
    (⟨(s.mapDomain f).degree, weightPartition (s.mapDomain f) rfl⟩ : Σ n : ℕ, n.Partition) =
      ⟨s.degree, weightPartition s rfl⟩ := by
  rw [sigma_mk_weightPartition_eq _ (Finsupp.degree_mapDomain f s), weightPartition_mapDomain hf]

/-- **Extending by zero along an embedding does not change the index of a monomial** in
`Σ n, n.Partition`. -/
theorem sigma_mk_weightPartition_embDomain {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (s : α →₀ ℕ) :
    (⟨(s.embDomain f).degree, weightPartition (s.embDomain f) rfl⟩ : Σ n : ℕ, n.Partition) =
      ⟨s.degree, weightPartition s rfl⟩ := by
  have h := sigma_mk_weightPartition_mapDomain f.injective s
  rw [← Finsupp.embDomain_eq_mapDomain] at h
  exact h

/-- **Two monomials with the same index in `Σ n, n.Partition` are rearrangements of each other**:
some permutation of the alphabet carries the one exponent vector to the other. -/
theorem exists_perm_mapDomain_eq_of_sigma_eq {α : Type*} [DecidableEq α] {s₁ s₂ : α →₀ ℕ}
    (h : (⟨s₁.degree, weightPartition s₁ rfl⟩ : Σ n : ℕ, n.Partition) =
      ⟨s₂.degree, weightPartition s₂ rfl⟩) :
    ∃ e : Equiv.Perm α, s₁.mapDomain e = s₂ := by
  have hdeg : s₁.degree = s₂.degree := congrArg Sigma.fst h
  rw [sigma_mk_weightPartition_eq s₁ hdeg] at h
  exact exists_perm_mapDomain_eq_of_weightPartition_eq hdeg rfl (sigma_mk_injective h)

/-! ### The coefficients of a monomial symmetric polynomial -/

variable (R : Type*) [CommSemiring R]

/-- **A monomial symmetric polynomial is homogeneous**: it has no monomial whose total degree is
not that of its partition. -/
@[simp]
theorem coeff_msymm_eq_zero_of_degree_ne (ν : n.Partition) {d : σ →₀ ℕ} (h : d.degree ≠ n) :
    (msymm σ R ν).coeff d = 0 := by
  rw [msymm, coeff_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [prod_map_X_eq_monomial, coeff_monomial, ite_eq_right]
  rintro rfl
  exact h (by rw [← Finsupp.card_toMultiset_eq_degree, Multiset.toFinsupp_toMultiset]; exact
      s.val.property)

/-- **The coefficients of a monomial symmetric polynomial are `0` and `1`**: `m_ν` is the sum of
the monomials of total degree `n` whose nonzero exponents are the parts of `ν`, each occurring
once. -/
@[simp]
theorem coeff_msymm (ν : n.Partition) {d : σ →₀ ℕ} (h : d.degree = n) :
    (msymm σ R ν).coeff d = if weightPartition d h = ν then 1 else 0 := by
  have hinj : ∀ s : Sym σ n, d = Multiset.toFinsupp (s : Multiset σ) ↔ s = weightSym d h :=
    fun s => by rw [eq_comm, Multiset.toFinsupp_eq_iff, ← Sym.coe_inj, coe_weightSym]
  rw [msymm, coeff_sum]
  simp only [prod_map_X_eq_monomial, coeff_monomial]
  by_cases hν : weightPartition d h = ν
  · rw [ite_eq_left hν,
      Finset.sum_eq_single (⟨weightSym d h, hν⟩ : {a : Sym σ n // Nat.Partition.ofSym a = ν})]
    · exact ite_eq_left ((hinj _).mpr rfl)
    · rintro ⟨s, hs⟩ - hne
      exact ite_eq_right fun hcoeff => hne (Subtype.ext ((hinj s).mp hcoeff))
    · exact fun hmem => absurd (Finset.mem_univ _) hmem
  · refine (Finset.sum_eq_zero fun s _ => ite_eq_right fun hcoeff => hν ?_).trans
      (ite_eq_right hν).symm
    -- `weightPartition d h` is `Nat.Partition.ofSym (weightSym d h)` by definition, and `s` ranges
    -- over the multisets of letters whose partition is `ν`.
    exact (congrArg (fun t : Sym σ n => Nat.Partition.ofSym t)
      ((hinj s.val).mp hcoeff)).symm.trans s.property

/-- **The coefficients of a monomial symmetric polynomial**, with no hypothesis on the degree: the
coefficient of `m_ν` at `x^d` is `1` when the nonzero exponents of `d` are the parts of `ν`, and
`0` otherwise. -/
theorem coeff_msymm_eq_ite (ν : n.Partition) (d : σ →₀ ℕ) :
    (msymm σ R ν).coeff d = if d.support.val.map d = ν.parts then 1 else 0 := by
  by_cases hd : d.degree = n
  · rw [coeff_msymm R ν hd, ← weightPartition_parts d hd]
    exact if_congr Nat.Partition.ext_iff rfl rfl
  · rw [coeff_msymm_eq_zero_of_degree_ne R ν hd, eq_comm, ite_eq_right_iff]
    exact fun h => absurd (degree_eq_of_map_support_eq ν h) hd

/-- **The coefficients of a combination of monomial symmetric polynomials**: at a monomial `x^d` of
degree `n`, the coefficient of `∑_ν c ν • m_ν` is `c` at the partition of the exponents of `d`, the
only `m_ν` not vanishing there. -/
theorem coeff_sum_smul_msymm (c : n.Partition → R) {d : σ →₀ ℕ} (h : d.degree = n) :
    (∑ ν : n.Partition, c ν • msymm σ R ν).coeff d = c (weightPartition d h) := by
  simp only [coeff_sum, AddMonoidAlgebra.coeff_smul_apply, coeff_msymm R _ h, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {R} in
/-- **A homogeneous polynomial whose coefficients depend only on the partition of the exponents is
a combination of monomial symmetric polynomials**: if `p` is homogeneous of degree `n` and its
coefficient at each monomial `x^d` of degree `n` is `c` at the partition of the exponents of `d`,
then `p = ∑_ν c ν • m_ν`, the sum running over every partition of `n`. -/
theorem eq_sum_smul_msymm_of_coeff {p : MvPolynomial σ R} (hp : p.IsHomogeneous n)
    (c : n.Partition → R)
    (h : ∀ (d : σ →₀ ℕ) (hd : d.degree = n), p.coeff d = c (weightPartition d hd)) :
    p = ∑ ν : n.Partition, c ν • msymm σ R ν := by
  ext d
  by_cases hd : d.degree = n
  · rw [h d hd, coeff_sum_smul_msymm R c hd]
  · rw [hp.coeff_eq_zero hd, coeff_sum]
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    exact (Finset.sum_eq_zero fun ν _ => by
      rw [coeff_msymm_eq_zero_of_degree_ne R ν hd, mul_zero]).symm

/-- **A monomial symmetric polynomial vanishes when its partition has more parts than the alphabet
has letters**: no monomial in that alphabet uses that many distinct letters. -/
@[simp]
theorem msymm_eq_zero_of_card_lt (ν : n.Partition) (h : Fintype.card σ < ν.parts.card) :
    msymm σ R ν = 0 := by
  rw [msymm]
  refine Finset.sum_eq_zero fun s _ => absurd h (not_lt.mpr ?_)
  obtain ⟨t, rfl⟩ := s
  exact le_of_eq_of_le (Multiset.card_map _ _) (Finset.card_le_univ (t : Multiset σ).toFinset)

/-- **A monomial symmetric polynomial is homogeneous** of degree the natural number its partition
partitions: every monomial occurring in it has the parts of the partition as its exponents. -/
theorem isHomogeneous_msymm (ν : n.Partition) : (msymm σ R ν).IsHomogeneous n := by
  intro d hd
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
  by_contra hne
  exact hd (coeff_msymm_eq_zero_of_degree_ne R ν hne)

/-- Every monomial occurring in the monomial symmetric polynomial `m_ν` has degree `n`. -/
theorem degree_eq_of_mem_support_msymm (ν : n.Partition) {d : σ →₀ ℕ}
    (hd : d ∈ (msymm σ R ν).support) : d.degree = n :=
  (Finsupp.degree_apply d).trans ((isHomogeneous_msymm R ν).degree_eq_sum_deg_support hd).symm

/-- Every monomial occurring in the monomial symmetric polynomial `m_ν` has exponents forming the
partition `ν`. -/
theorem weightPartition_eq_of_mem_support_msymm (ν : n.Partition) {d : σ →₀ ℕ}
    (hd : d ∈ (msymm σ R ν).support) :
    weightPartition d (degree_eq_of_mem_support_msymm R ν hd) = ν := by
  have h := MvPolynomial.mem_support_iff.1 hd
  rw [coeff_msymm R ν (degree_eq_of_mem_support_msymm R ν hd)] at h
  exact (ite_ne_right_iff.1 h).1

/-! ### The sorted monomial of a partition -/

omit [DecidableEq σ] in
/-- **The sorted monomial of a partition of `n` has total degree `n`**, its exponents being the
parts of the partition padded with zeros.  The hypothesis is what keeps every part inside the
alphabet: a longer partition would be truncated. -/
theorem degree_partWeight (ν : n.Partition) (hν : ν.parts.card ≤ Fintype.card σ) :
    (partWeight σ ν).degree = n := by
  rw [Finsupp.degree_eq_sum, Finset.sum_eq_multiset_sum, map_univ_val_partWeight ν hν,
    Multiset.sum_add, Multiset.sum_replicate, smul_zero, add_zero]
  exact ν.parts_sum

/-- **Sorting the exponents of an already sorted monomial changes nothing**: the partition of the
exponents of `TauCeti.partWeight σ ν` is `ν` itself.  Together with `TauCeti.coeff_msymm` this
says that the monomial symmetric polynomials take the value `1` at their own sorted monomial and
`0` at every other one. -/
theorem weightPartition_partWeight (ν : n.Partition)
    (h : (partWeight σ ν).degree = n) : weightPartition (partWeight σ ν) h = ν := by
  -- The degree of `partWeight σ ν` is `n` only if no part is truncated.
  have hν : ν.parts.card ≤ Fintype.card σ := by
    by_contra hlt
    have hlt' := degree_rowLenWeight_lt (N := Fintype.card σ) (μ := YoungDiagram.ofPartition ν)
      (by rwa [YoungDiagram.colLen_zero_ofPartition, ← not_le])
    have hdeg : (partWeight σ ν).degree = (rowLenWeight (Fintype.card σ)
        (YoungDiagram.ofPartition ν)).degree := by
      simpa only [partWeight_eq_mapDomain] using Finsupp.degree_mapDomain (Fintype.equivFin σ).symm
        (rowLenWeight (Fintype.card σ) (YoungDiagram.ofPartition ν))
    rw [YoungDiagram.card_ofPartition, ← hdeg] at hlt'
    exact hlt'.ne h
  refine Nat.Partition.ext ?_
  rw [weightPartition_parts]
  have hkey := (map_univ_val (partWeight σ ν)).symm.trans (map_univ_val_partWeight ν hν)
  have hpos : ∀ a ∈ Multiset.map (partWeight σ ν) (partWeight σ ν).support.val, 0 < a := by
    rintro a ha
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  have hzero : ∀ k : ℕ, Multiset.filter (0 < ·) (Multiset.replicate k 0) = 0 :=
    fun k => Multiset.filter_eq_nil.mpr fun a ha => by
      rw [Multiset.eq_of_mem_replicate ha]; exact lt_irrefl 0
  have := congrArg (Multiset.filter (0 < ·)) hkey
  rwa [Multiset.filter_add, Multiset.filter_add, hzero, hzero, add_zero, add_zero,
    Multiset.filter_eq_self.mpr hpos,
    Multiset.filter_eq_self.mpr fun a ha => ν.parts_pos ha] at this

/-- **A monomial symmetric polynomial is the indicator of its own sorted monomial**: `m_ν` has
coefficient `1` at the sorted monomial of `ν` and `0` at the sorted monomial of any other
partition.  This is the statement that the monomial symmetric polynomials are dual to the sorted
monomials, and the reason they are linearly independent. -/
@[simp]
theorem coeff_msymm_partWeight (ν ξ : n.Partition) (hξ : ξ.parts.card ≤ Fintype.card σ) :
    (msymm σ R ν).coeff (partWeight σ ξ) = if ξ = ν then 1 else 0 := by
  rw [coeff_msymm R ν (degree_partWeight ξ hξ), weightPartition_partWeight ξ]

/-- Over a nontrivial commutative semiring, `msymm σ R ν` is zero exactly when
`ν.parts.card` exceeds the size of the alphabet. -/
@[simp]
theorem msymm_eq_zero_iff [Nontrivial R] (ν : n.Partition) :
    msymm σ R ν = 0 ↔ Fintype.card σ < ν.parts.card := by
  refine ⟨?_, msymm_eq_zero_of_card_lt R ν⟩
  intro hzero
  by_contra! hν
  have hcoeff : (msymm σ R ν).coeff (partWeight σ ν) = 1 := by
    rw [coeff_msymm_partWeight R ν ν hν, ite_eq_left rfl]
  rw [hzero, AddMonoidAlgebra.coeff_zero, zero_apply] at hcoeff
  exact zero_ne_one hcoeff

omit [Fintype σ] [DecidableEq σ] in
/-- **The monomial `x₀^{ν₀} x₁^{ν₁} ⋯` has total degree `n`** in an alphabet `Fin N` with at least
as many letters as the partition `ν` of `n` has parts. -/
theorem degree_rowLenWeight_ofPartition {N : ℕ} (ν : n.Partition) (hν : ν.parts.card ≤ N) :
    (rowLenWeight N (YoungDiagram.ofPartition ν)).degree = n := by
  rw [degree_rowLenWeight (by rwa [YoungDiagram.colLen_zero_ofPartition]),
    YoungDiagram.card_ofPartition]

/-- **The partition of the exponents of `x₀^{ν₀} x₁^{ν₁} ⋯` is `ν`**: in an alphabet `Fin N` with
at least as many letters as `ν` has parts, the exponent vector `TauCeti.rowLenWeight` of the
diagram of `ν` lists the parts of `ν` in decreasing order. -/
theorem weightPartition_rowLenWeight {N : ℕ} (ν : n.Partition) (hν : ν.parts.card ≤ N)
    (h : (rowLenWeight N (YoungDiagram.ofPartition ν)).degree = n) :
    weightPartition (rowLenWeight N (YoungDiagram.ofPartition ν)) h = ν := by
  -- Read along `Fin.val`, both `rowLenWeight N` and the sorted monomial `partWeight (Fin N) ν` are
  -- the row lengths of the diagram of `ν`.
  have hlen : ∀ M, ν.parts.card ≤ M → (YoungDiagram.ofPartition ν).colLen 0 ≤ M := fun M hM => by
    rwa [YoungDiagram.colLen_zero_ofPartition]
  have key : (partWeight (Fin N) ν).mapDomain (Fin.val ∘ Fintype.equivFin (Fin N)) =
      (rowLenWeight N (YoungDiagram.ofPartition ν)).mapDomain Fin.val := by
    refine DFunLike.coe_injective ?_
    rw [mapDomain_rowLenWeight (hlen N hν), partWeight_eq_mapDomain, ← Finsupp.mapDomain_comp,
      Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
      mapDomain_rowLenWeight (hlen _ (by simpa using hν))]
  have hdeg : (partWeight (Fin N) ν).degree = n := degree_partWeight ν (by simpa using hν)
  calc weightPartition (rowLenWeight N (YoungDiagram.ofPartition ν)) h
      = weightPartition ((rowLenWeight N (YoungDiagram.ofPartition ν)).mapDomain Fin.val)
          ((Finsupp.degree_mapDomain _ _).trans h) :=
        (weightPartition_mapDomain Fin.val_injective _ _).symm
    _ = weightPartition ((partWeight (Fin N) ν).mapDomain (Fin.val ∘ Fintype.equivFin (Fin N)))
          ((Finsupp.degree_mapDomain _ _).trans hdeg) := by
        congr 1
        exact key.symm
    _ = ν := by
      rw [weightPartition_mapDomain (Fin.val_injective.comp (Fintype.equivFin (Fin N)).injective),
        weightPartition_partWeight]

/-- **The rearrangements of `x₀^{ν₀} x₁^{ν₁} ⋯` are monomials of `m_ν`, with coefficient `1`**:
in an alphabet `Fin N` with at least as many letters as `ν` has parts, permuting the letters of the
exponent vector `TauCeti.rowLenWeight` of the diagram of `ν` gives a monomial of `m_ν`. -/
theorem coeff_msymm_mapDomain_rowLenWeight {N : ℕ} (ν : n.Partition) (hν : ν.parts.card ≤ N)
    (e : Equiv.Perm (Fin N)) :
    (msymm (Fin N) R ν).coeff
      (Finsupp.mapDomain e (rowLenWeight N (YoungDiagram.ofPartition ν))) = 1 := by
  rw [coeff_msymm R ν ((Finsupp.degree_mapDomain _ _).trans (degree_rowLenWeight_ofPartition ν hν)),
    weightPartition_mapDomain e.injective, weightPartition_rowLenWeight ν hν, ite_eq_left rfl]

/-! ### The monomial symmetric polynomials in the algebra of symmetric polynomials -/

section symmetricMsymm

variable (σ) in
/-- The monomial symmetric polynomial `MvPolynomial.msymm σ R ν`, as an element of
`MvPolynomial.symmetricSubalgebra`. -/
noncomputable def symmetricMsymm (ν : n.Partition) : symmetricSubalgebra σ R :=
  ⟨msymm σ R ν, (mem_symmetricSubalgebra _).2 (msymm_isSymmetric σ R ν)⟩

variable {R}

@[simp, norm_cast]
theorem coe_symmetricMsymm (ν : n.Partition) :
    (symmetricMsymm σ R ν : MvPolynomial σ R) = msymm σ R ν :=
  (rfl)

/-- A combination of the `m_ν` in the algebra of symmetric polynomials is the same combination as a
polynomial. -/
theorem coe_sum_smul_symmetricMsymm (c : n.Partition → R) :
    ((∑ ν, c ν • symmetricMsymm σ R ν : symmetricSubalgebra σ R) : MvPolynomial σ R) =
      ∑ ν, c ν • msymm σ R ν := by
  simp

/-- The monomial symmetric polynomial `m_ν` in the symmetric subalgebra vanishes when `ν` has more
parts than the alphabet has letters. -/
@[simp]
theorem symmetricMsymm_eq_zero_of_card_lt {ν : n.Partition} (h : Fintype.card σ < ν.parts.card) :
    symmetricMsymm σ R ν = 0 :=
  Subtype.ext (msymm_eq_zero_of_card_lt R ν h)

/-- Over a nontrivial commutative semiring, the monomial symmetric polynomial `m_ν` in the symmetric
subalgebra vanishes exactly when `ν` has more parts than the alphabet has letters. -/
@[simp]
theorem symmetricMsymm_eq_zero_iff [Nontrivial R] (ν : n.Partition) :
    symmetricMsymm σ R ν = 0 ↔ Fintype.card σ < ν.parts.card := by
  rw [← msymm_eq_zero_iff R ν, ← coe_symmetricMsymm, ZeroMemClass.coe_eq_zero]

/-- **A nonzero monomial symmetric polynomial is not a combination of the others**: if `μ` has at
most as many parts as the alphabet has letters, then `m_μ` does not lie in the span of the `m_ν`
with `ν` in a set `s` of partitions not containing `μ`. -/
theorem symmetricMsymm_notMem_span [Nontrivial R] {μ : n.Partition}
    (hμ : μ.parts.card ≤ Fintype.card σ) {s : Set n.Partition} (hs : μ ∉ s) :
    symmetricMsymm σ R μ ∉ Submodule.span R (symmetricMsymm σ R '' s) := by
  intro h
  -- The coefficient at the sorted monomial of `μ` vanishes on every `m_ν` with `ν ≠ μ`.
  have hle : Submodule.span R (symmetricMsymm σ R '' s) ≤ LinearMap.ker
      ((lcoeff R (partWeight σ μ)).comp (symmetricSubalgebra σ R).val.toLinearMap) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ν, hν, rfl⟩
    simp [coeff_msymm_partWeight R ν μ hμ, (ne_of_mem_of_not_mem hν hs).symm]
  have h0 := hle h
  simp [coeff_msymm_partWeight R μ μ hμ] at h0

end symmetricMsymm

/-! ### Stability -/

/-- **Stability of the monomial symmetric polynomials**: setting the last of `d + 1` variables to
`0` turns `m_ν` in `d + 1` variables into `m_ν` in `d` variables.

Not a `simp` lemma, for the reason recorded at `TauCeti.aeval_snoc_zero_diagramSchurPoly`. -/
theorem aeval_snoc_zero_msymm (d : ℕ) (ν : n.Partition) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (msymm (Fin (d + 1)) R ν) =
      msymm (Fin d) R ν := by
  ext e
  rw [aeval_snoc_X_zero_eq_killCompl, coeff_killCompl]
  by_cases he : e.degree = n
  · rw [coeff_msymm R ν ((Finsupp.degree_mapDomain _ e).trans he), coeff_msymm R ν he,
      weightPartition_mapDomain (Fin.castSucc_injective d)]
  · rw [coeff_msymm_eq_zero_of_degree_ne R ν he, coeff_msymm_eq_zero_of_degree_ne R ν
      (by rwa [Finsupp.degree_mapDomain])]

/-! ### The monomial expansion -/

variable (μ : n.Partition)

/-- **The coefficient of a Schur polynomial at any monomial of degree `n` is a Kostka number**:
that of the shape `μ` and the partition of the monomial's exponents.  The exponents need not be
sorted, since sorting them is a permutation of the alphabet, which a symmetric polynomial does not
see. -/
@[simp]
theorem coeff_schurPoly_eq_kostkaNumber {d : σ →₀ ℕ} (h : d.degree = n) :
    (schurPoly σ R μ).coeff d = (kostkaNumber μ (weightPartition d h) : R) := by
  obtain ⟨e, he⟩ := exists_perm_mapDomain_eq_partWeight d h
  have hsymm : (schurPoly σ R μ).coeff (Finsupp.mapDomain e d) = (schurPoly σ R μ).coeff d := by
    conv_lhs => rw [← schurPoly_isSymmetric (R := R) μ e]
    exact coeff_rename_mapDomain _ e.injective _ _
  rw [← hsymm, he, coeff_schurPoly_partWeight μ _
    (by rw [YoungDiagram.colLen_zero_ofPartition]; exact card_parts_weightPartition_le d h)]

/-- **The monomial expansion of a Schur polynomial**: `s_μ = ∑_ν K_{μν} m_ν`, expanding `s_μ` in
the monomial symmetric polynomials with the Kostka numbers as its coefficients.  The sum runs over
every partition of `n`: those with more parts than the alphabet has letters contribute nothing,
their monomial symmetric polynomial vanishing there.  (Being an expansion, this does not by itself
say that the Kostka numbers are a change-of-basis matrix: no basis result is proved here.) -/
theorem schurPoly_eq_sum_kostkaNumber_smul_msymm :
    schurPoly σ R μ = ∑ ν : n.Partition, (kostkaNumber μ ν : R) • msymm σ R ν :=
  eq_sum_smul_msymm_of_coeff (isHomogeneous_schurPoly μ) _ fun _ hd =>
    coeff_schurPoly_eq_kostkaNumber R μ hd

end TauCeti

namespace MvPolynomial

/-- **Changing the coefficients fixes the monomial symmetric polynomials.** -/
@[simp]
theorem map_msymm {σ R S : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R] [CommSemiring S]
    {n : ℕ} (μ : n.Partition) (f : R →+* S) : map f (msymm σ R μ) = msymm σ S μ := by
  simp [msymm, map_multiset_prod]

end MvPolynomial
