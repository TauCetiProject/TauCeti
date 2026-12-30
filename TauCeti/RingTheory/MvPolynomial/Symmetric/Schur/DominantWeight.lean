/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns

/-!
# Schur polynomials of dominant weights and the vertical strip recursion

The dual Pieri rule `e_r · s_ν = ∑_μ s_μ` sums over the diagrams `μ` for which `μ / ν` is a vertical
strip with `r` cells. For dominant weights `λ ∈ ℤᴺ` instead of diagrams it reads

`e_r · s_λ = ∑_I s_{λ + 1_I}`,

over the `r`-element sets `I` of coordinates, where `s_{λ + 1_I}` is read as `0` if `λ + 1_I` is not
weakly decreasing. This is the form in which the rule arises from the action of Hecke operators on
functions on the torus of `GL_N`.

The rule determines the Schur polynomials. A function `f` on `ℤᴺ` that vanishes off the dominant
weights and satisfies `e_j(z) f(λ) = ∑_{#I = j} f(λ + 1_I)` for all dominant `λ` is
`f(λ) = s_λ(z) f(0)`. For weights with negative entries `s_λ` is the Laurent polynomial
`(x₁ ⋯ x_N)^m s_μ`, with `m = λ_N` and `μ = λ - (m, …, m)`.

## Main results

* `TauCeti.esymm_mul_diagramSchurPoly_shape`: the dual Pieri rule for polynomial dominant weights.
* `TauCeti.eval_diagramSchurPoly_shape`: the Schur polynomial of a polynomial dominant weight in
  terms of its determinant shift and its polynomial part.
* `TauCeti.eq_zero_of_isPolynomial_of_forall_smul_eq_sum_powersetCard`,
  `TauCeti.eq_zero_of_forall_smul_eq_sum_powersetCard`: a solution of a recursion of this shape is
  determined by its value at `0`.
* `TauCeti.eq_eval_diagramSchurPoly_shape_smul`,
  `TauCeti.eq_zpow_detShift_smul_eval_diagramSchurPoly_smul`: the solutions are the multiples of the
  Schur functions, on the polynomial and on all dominant weights.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5.
* T. Shintani, *On an explicit formula for class-1 Whittaker functions on `GLₙ` over `𝔓`-adic
  fields*, Proc. Japan Acad. 52 (1976), 180–182, for the use of the recursion.
-/

public section

open Finset MvPolynomial YoungDiagram

namespace TauCeti

variable {N : ℕ}

namespace DominantWeight

/-- Adding to a polynomial weight the indicator of a set `I` of coordinates lengthens by one cell
the rows of its Young diagram indexed by `I`. -/
theorem rowLen_shape_add_indicator {l : DominantWeight N} (hl : l.IsPolynomial)
    {I : Finset (Fin N)} (h : Antitone (l.val + fun i ↦ if i ∈ I then 1 else 0)) (i : Fin N) :
    (shape ⟨_, h⟩).rowLen i = l.shape.rowLen i + if i ∈ I then 1 else 0 := by
  have := l.isPolynomial_def.1 hl i
  rw [rowLen_shape, rowLen_shape]
  dsimp only [Pi.add_apply]
  split_ifs <;> omega

/-- Adding to a polynomial weight the indicator of a set of coordinates adds a vertical strip to its
Young diagram. -/
theorem isVerticalStrip_shape_add_indicator {l : DominantWeight N} (hl : l.IsPolynomial)
    {I : Finset (Fin N)} (h : Antitone (l.val + fun i ↦ if i ∈ I then 1 else 0)) :
    (shape ⟨_, h⟩).IsVerticalStrip l.shape := by
  refine isVerticalStrip_iff.2 fun i ↦ ?_
  by_cases hi : i < N
  · have := rowLen_shape_add_indicator hl h ⟨i, hi⟩
    dsimp only at this
    split_ifs at this <;> omega
  · simp [not_lt.1 hi]

/-- Adding to a polynomial weight the indicator of a set of `r` coordinates adds `r` cells to its
Young diagram. -/
theorem card_shape_add_indicator {l : DominantWeight N} (hl : l.IsPolynomial)
    {I : Finset (Fin N)} (h : Antitone (l.val + fun i ↦ if i ∈ I then 1 else 0)) :
    (shape ⟨_, h⟩).card = l.shape.card + #I := by
  rw [(isVerticalStrip_shape_add_indicator hl h).card_eq_add_card_lengthenedRows
    (colLen_zero_shape_le _)]
  congr 2 with i
  rw [mem_lengthenedRows, rowLen_shape_add_indicator hl h]
  split_ifs with hi <;> simp [hi]

end DominantWeight

open DominantWeight

/-- **The dual Pieri rule for dominant weights.** For a polynomial dominant weight `λ`, multiplying
its Schur polynomial by the elementary symmetric polynomial `e_r` gives the sum of the Schur
polynomials of `λ + 1_I`, over the `r`-element sets `I` of coordinates for which `λ + 1_I` is again
dominant. -/
theorem esymm_mul_diagramSchurPoly_shape {R : Type*} [CommSemiring R] {l : DominantWeight N}
    (hl : l.IsPolynomial) (r : ℕ) :
    esymm (Fin N) R r * diagramSchurPoly N R l.shape =
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard r,
        if h : Antitone (l.val + fun i ↦ if i ∈ I then 1 else 0) then
          diagramSchurPoly N R (shape ⟨_, h⟩) else 0 := by
  classical
  rw [esymm_mul_diagramSchurPoly]
  have hanti {I : Finset (Fin N)} (h : (if h : Antitone (l.val + fun i ↦ if i ∈ I then 1 else 0)
      then diagramSchurPoly N R (shape ⟨_, h⟩) else 0) ≠ 0) :
      Antitone (l.val + fun i ↦ if i ∈ I then 1 else 0) := by
    by_contra hI
    exact h (dite_eq_right hI)
  symm
  refine sum_bij_ne_zero (fun I hI h ↦ (shape ⟨_, hanti h⟩).toPartition
    (by rw [card_shape_add_indicator hl, (mem_powersetCard.1 hI).2])) (fun I hI h ↦ ?_)
    (fun I hI h J hJ h' hIJ ↦ ?_) (fun μ hμ hμ0 ↦ ?_) (fun I hI h ↦ ?_)
  · simpa only [mem_filter, mem_univ, true_and, ofPartition_toPartition] using
      isVerticalStrip_shape_add_indicator hl (hanti h)
  · have hshape := congrArg ofPartition hIJ
    simp only [ofPartition_toPartition] at hshape
    ext i
    have h1 := rowLen_shape_add_indicator hl (hanti h) i
    rw [hshape, rowLen_shape_add_indicator hl (hanti h') i] at h1
    split_ifs at h1 <;> simp_all
  · obtain ⟨-, hstrip⟩ := mem_filter.1 hμ
    have hN : (ofPartition μ).colLen 0 ≤ N :=
      not_lt.1 fun hlt ↦ hμ0 (diagramSchurPoly_eq_zero_of_lt_colLen hlt)
    have hrow (i : Fin N) : ((ofPartition μ).rowLen i : ℤ) =
        l.val i + if i ∈ lengthenedRows N (ofPartition μ) l.shape then 1 else 0 := by
      rw [hstrip.rowLen_eq_add_ite i, ← natCast_rowLen_shape hl i]
      simp
    have h : Antitone (l.val + fun i ↦
        if i ∈ lengthenedRows N (ofPartition μ) l.shape then 1 else 0) := fun a b hab ↦ by
      simpa only [Pi.add_apply, ← hrow, Nat.cast_le] using
        (ofPartition μ).rowLen_anti _ _ (Fin.val_le_of_le hab)
    have hshape : shape ⟨_, h⟩ = ofPartition μ := by
      refine Eq.trans ?_ (shape_weightOfShape hN)
      congr 1
      exact Subtype.ext (funext fun i ↦ (hrow i).symm)
    refine ⟨lengthenedRows N (ofPartition μ) l.shape, mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_,
      ofPartition_injective ?_⟩
    · have := hstrip.card_eq_add_card_lengthenedRows hN
      rw [card_ofPartition] at this
      omega
    · rwa [dite_eq_left h, hshape]
    · rw [ofPartition_toPartition, hshape]
  · rw [dite_eq_left (hanti h), ofPartition_toPartition]

/-- The Schur polynomial of a polynomial dominant weight `λ`, evaluated at a tuple `z` of units, is
`(z₁ ⋯ z_N)^m s_μ(z)`, where `m = λ_N` and `μ` is the Young diagram with rows `λᵢ - λ_N`. -/
theorem eval_diagramSchurPoly_shape {A : Type*} [CommSemiring A] {l : DominantWeight N}
    (hl : l.IsPolynomial) (z : Fin N → Aˣ) :
    eval (fun i ↦ (z i : A)) (diagramSchurPoly N A l.shape) =
      (((∏ i, z i) ^ l.detShift : Aˣ) : A) *
        eval (fun i ↦ (z i : A)) (diagramSchurPoly N A l.detShiftShape) := by
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (l.isPolynomial_iff_zero_le_detShift.1 hl)
  rw [diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add A (c := c)
    l.colLen_zero_detShiftShape_le l.colLen_zero_shape_le fun j hj ↦ ?_, hc]
  · simp
  · have h := l.natCast_rowLen_detShiftShape_add_detShift ⟨j, hj⟩
    rw [← natCast_rowLen_shape hl, hc] at h
    exact_mod_cast h.symm

/-! ### The recursion determines the Schur functions -/

section Recursion

variable {A M : Type*}

/-- The only `N`-element subset of `Fin N` is the full one. -/
private theorem powersetCard_univ_self : (univ : Finset (Fin N)).powersetCard N = {univ} := by
  simpa using powersetCard_self (univ : Finset (Fin N))

/-- Adding the indicator of all coordinates is the shift by one. -/
private theorem add_indicator_univ (l : DominantWeight N) :
    (l.val + fun i ↦ if i ∈ (univ : Finset (Fin N)) then 1 else 0) = (l.shift 1).val := by
  ext i
  simp

/-- Let `λ` be a dominant weight with `j` positive entries and `μ` a vector with nonnegative
entries. If `μ + 1_I` is dominant for a set `I` of `j` coordinates that are not the ones where `λ`
is positive, then `μ + 1_I` has more than `j` positive entries. -/
private theorem card_pos_lt_card_pos_add_indicator {l : DominantWeight N} {μ : Fin N → ℤ}
    (hμ : ∀ i, 0 ≤ μ i) {I : Finset (Fin N)} (hcard : #I = #{i | 0 < l.val i})
    (hI : I ≠ ({i | 0 < l.val i} : Finset (Fin N)))
    (hanti : Antitone (μ + fun i ↦ if i ∈ I then 1 else 0)) :
    #{i | 0 < l.val i} < #{i | 0 < (μ + fun i ↦ if i ∈ I then 1 else 0 : Fin N → ℤ) i} := by
  -- `I` contains some `i` with `λᵢ ≤ 0`; then `μ + 1_I` is positive at `i` and at all `a ≤ i`,
  -- hence wherever `λ` is positive
  obtain ⟨i, hiI, hi⟩ := not_subset.1 fun h ↦ hI (eq_of_subset_of_card_le h hcard.ge)
  have hpos : 0 < (μ + fun i ↦ if i ∈ I then 1 else 0 : Fin N → ℤ) i := by
    have := hμ i
    simp only [Pi.add_apply, hiI, ite_true]
    omega
  rw [Nat.lt_iff_add_one_le, ← card_insert_of_notMem hi]
  refine card_le_card fun a ha ↦ mem_filter.2 ⟨mem_univ _, hpos.trans_le (hanti ?_)⟩
  rcases mem_insert.1 ha with rfl | ha
  · exact le_rfl
  · refine le_of_not_gt fun hia ↦ hi (mem_filter.2 ⟨mem_univ _, ?_⟩)
    exact (mem_filter.1 ha).2.trans_le (l.antitone hia.le)

/-- **A solution of the vertical strip recursion is determined by its value at `0`.** Let `f` be a
function on `ℤᴺ` that vanishes at the vectors that are not weakly decreasing, and suppose that
`c_j • f(λ) = ∑_{#I = j} a_I • f(λ + 1_I)` for all polynomial dominant weights `λ`, with scalars
`c_j` and `a_I` such that `a_I` is a unit for `I = {0, …, j - 1}`. If `f(0) = 0`, then `f` vanishes
at all polynomial dominant weights.

The proof is an induction on `∑ λᵢ` and, for a given sum, a descending induction on the number of
nonzero entries: if `λ` has `j` nonzero entries and `μ` is obtained by lowering each of them by one,
then `λ` is the term `I = {0, …, j - 1}` of the recursion at `μ`, and the other dominant terms have
more than `j` nonzero entries. -/
theorem eq_zero_of_isPolynomial_of_forall_smul_eq_sum_powersetCard [Monoid A] [AddCommMonoid M]
    [DistribMulAction A M] {f : (Fin N → ℤ) → M} (hf : ∀ l, ¬ Antitone l → f l = 0) {c : ℕ → A}
    {a : Finset (Fin N) → A}
    (ha : ∀ I : Finset (Fin N), IsLowerSet (I : Set (Fin N)) → IsUnit (a I))
    (hc : ∀ l : DominantWeight N, l.IsPolynomial → ∀ j ≤ N, c j • f l.val =
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard j,
        a I • f (l.val + fun i ↦ if i ∈ I then 1 else 0))
    (h0 : f 0 = 0) {l : DominantWeight N} (hl : l.IsPolynomial) : f l.val = 0 := by
  induction hs : (∑ i, l.val i).toNat using Nat.strong_induction_on generalizing l with
  | _ s ihs =>
  induction hm : N - #{i | 0 < l.val i} using Nat.strong_induction_on generalizing l with
  | _ m ihm =>
  have hl' := l.isPolynomial_def.1 hl
  set S : Finset (Fin N) := {i | 0 < l.val i} with hS
  rcases S.eq_empty_or_nonempty with hempty | hne
  · convert h0
    ext i
    have : ¬ 0 < l.val i := fun hi ↦ by simpa [hempty] using (show i ∈ S by simp [hS, hi])
    have := hl' i
    simp only [Pi.zero_apply]
    omega
  -- lower the nonzero entries of `l` by one
  let μ : DominantWeight N := ⟨fun i ↦ l.val i - if i ∈ S then 1 else 0, fun a b hab ↦ by
    have := l.antitone hab
    have := hl' b
    simp only [hS, mem_filter, mem_univ, true_and]
    split_ifs <;> omega⟩
  have hμ : μ.IsPolynomial := μ.isPolynomial_def.2 fun i ↦ by
    have := hl' i
    simp only [μ, hS, mem_filter, mem_univ, true_and]
    split_ifs <;> omega
  have hlμ : l.val = μ.val + fun i ↦ if i ∈ S then 1 else 0 := by ext i; simp [μ]
  have hsum (I : Finset (Fin N)) : ∑ i, (μ.val + fun i ↦ if i ∈ I then 1 else 0 : Fin N → ℤ) i =
      ∑ i, μ.val i + #I := by simp [sum_add_distrib]
  have hμ0 : 0 ≤ ∑ i, μ.val i := sum_nonneg fun i _ ↦ μ.isPolynomial_def.1 hμ i
  have hlsum : ∑ i, l.val i = ∑ i, μ.val i + #S := by rw [hlμ, hsum]
  have hrec := hc μ hμ #S (card_finset_fin_le S)
  rw [ihs _ (by have := hne.card_pos; omega) hμ rfl, smul_zero, sum_eq_single S, ← hlμ] at hrec
  · have hS' : IsLowerSet (S : Set (Fin N)) := fun x y hyx hx ↦
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.trans_le (l.antitone hyx)⟩
    exact ((ha S hS').smul_eq_zero).1 hrec.symm
  · intro I hI hIS
    refine (congrArg _ ?_).trans (smul_zero _)
    by_cases hanti : Antitone (μ.val + fun i ↦ if i ∈ I then 1 else 0)
    swap
    · exact hf _ hanti
    have hcard := (mem_powersetCard.1 hI).2
    have hlt :=
      card_pos_lt_card_pos_add_indicator (l := l) (μ.isPolynomial_def.1 hμ) hcard hIS hanti
    have hle := card_finset_fin_le {i | 0 < (μ.val + fun i ↦ if i ∈ I then 1 else 0 : Fin N → ℤ) i}
    refine ihm _ ?_ (l := ⟨_, hanti⟩) (isPolynomial_def _ |>.2 fun a ↦ ?_) ?_ rfl
    · exact (Nat.sub_lt_sub_left (hlt.trans_le hle) hlt).trans_eq hm
    · have := μ.isPolynomial_def.1 hμ a
      dsimp only [Pi.add_apply]
      split_ifs <;> omega
    · dsimp only
      rw [hsum, hcard, ← hlsum, hs]
  · simp [mem_powersetCard]

/-- **A solution of the vertical strip recursion on all dominant weights is determined by its value
at `0`**, if the scalar `c_N` acts injectively. This is
`TauCeti.eq_zero_of_isPolynomial_of_forall_smul_eq_sum_powersetCard` without the restriction to
polynomial weights: for `j = N` the recursion reads `c_N • f(λ) = a • f(λ + (1, …, 1))`. -/
theorem eq_zero_of_forall_smul_eq_sum_powersetCard [Monoid A] [AddCommMonoid M]
    [DistribMulAction A M] {f : (Fin N → ℤ) → M} (hf : ∀ l, ¬ Antitone l → f l = 0) {c : ℕ → A}
    (hcN : IsSMulRegular M (c N)) {a : Finset (Fin N) → A}
    (ha : ∀ I : Finset (Fin N), IsLowerSet (I : Set (Fin N)) → IsUnit (a I))
    (hc : ∀ l : DominantWeight N, ∀ j ≤ N, c j • f l.val =
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard j,
        a I • f (l.val + fun i ↦ if i ∈ I then 1 else 0))
    (h0 : f 0 = 0) (l : DominantWeight N) : f l.val = 0 := by
  have hstep (l : DominantWeight N) (h : f (l.shift 1).val = 0) : f l.val = 0 := by
    have hl := hc l N le_rfl
    rw [powersetCard_univ_self, sum_singleton, add_indicator_univ, h, smul_zero] at hl
    exact hcN (hl.trans (smul_zero _).symm)
  have hshift (m : ℕ) (l : DominantWeight N) (h : f (l.shift m).val = 0) : f l.val = 0 := by
    induction m generalizing l with
    | zero => simpa using h
    | succ m ih => exact hstep l (ih _ (by rwa [shift_shift, add_comm, ← Nat.cast_succ]))
  refine hshift (-l.detShift).toNat l
    (eq_zero_of_isPolynomial_of_forall_smul_eq_sum_powersetCard hf ha (fun l _ ↦ hc l) h0
      ((isPolynomial_def _).2 fun i ↦ ?_))
  have := l.detShift_le i
  rw [shift_apply]
  omega

/-- **The Schur functions are the solution of the vertical strip recursion.** Let `f` be a function
on `ℤᴺ` that vanishes at the vectors that are not weakly decreasing, and suppose that
`e_j(z) • f(λ) = ∑_{#I = j} f(λ + 1_I)` for a tuple `z` of scalars and all polynomial dominant
weights `λ`. Then `f(λ) = s_λ(z) • f(0)` for all polynomial dominant weights `λ`. -/
theorem eq_eval_diagramSchurPoly_shape_smul [CommRing A] [AddCommGroup M] [Module A M]
    {f : (Fin N → ℤ) → M} (hf : ∀ l, ¬ Antitone l → f l = 0) (z : Fin N → A)
    (hz : ∀ l : DominantWeight N, l.IsPolynomial → ∀ j ≤ N, eval z (esymm (Fin N) A j) • f l.val =
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard j, f (l.val + fun i ↦ if i ∈ I then 1 else 0))
    {l : DominantWeight N} (hl : l.IsPolynomial) :
    f l.val = eval z (diagramSchurPoly N A l.shape) • f 0 := by
  classical
  let g (l : Fin N → ℤ) : M :=
    if h : Antitone l then eval z (diagramSchurPoly N A (shape ⟨l, h⟩)) • f 0 else 0
  have hg (l : DominantWeight N) : g l.val = eval z (diagramSchurPoly N A l.shape) • f 0 :=
    dite_eq_left l.antitone
  rw [← hg, ← sub_eq_zero]
  refine eq_zero_of_isPolynomial_of_forall_smul_eq_sum_powersetCard (f := fun l ↦ f l - g l)
    (fun l h ↦ ?_) (c := fun j ↦ eval z (esymm (Fin N) A j)) (a := 1) (fun _ _ ↦ isUnit_one)
    (fun l hl j hj ↦ ?_) ?_ hl
  · simp [g, h, hf l h]
  · simp only [Pi.one_apply, one_smul]
    rw [smul_sub, hz l hl j hj, sum_sub_distrib, hg, smul_smul, ← eval_mul,
      esymm_mul_diagramSchurPoly_shape hl, map_sum, sum_smul]
    refine congrArg _ (sum_congr rfl fun I _ ↦ ?_)
    simp only [g]
    split_ifs <;> simp
  · have h := hg 0
    rw [shape_zero, diagramSchurPoly_bot, map_one, one_smul] at h
    exact sub_eq_zero.2 h.symm

/-- **The Schur functions of all dominant weights are the solution of the vertical strip
recursion.** Let `f` be a function on `ℤᴺ` that vanishes at the vectors that are not weakly
decreasing, and suppose that `e_j(z) • f(λ) = ∑_{#I = j} f(λ + 1_I)` for a tuple `z` of units and
all dominant weights `λ`. Then `f(λ) = (z₁ ⋯ z_N)^m s_μ(z) • f(0)`, where `m = λ_N` and `μ` is the
Young diagram with rows `λᵢ - λ_N`. -/
theorem eq_zpow_detShift_smul_eval_diagramSchurPoly_smul [CommRing A] [AddCommGroup M] [Module A M]
    {f : (Fin N → ℤ) → M} (hf : ∀ l, ¬ Antitone l → f l = 0) (z : Fin N → Aˣ)
    (hz : ∀ l : DominantWeight N, ∀ j ≤ N, eval (fun i ↦ (z i : A)) (esymm (Fin N) A j) • f l.val =
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard j, f (l.val + fun i ↦ if i ∈ I then 1 else 0))
    (l : DominantWeight N) :
    f l.val = (∏ i, z i) ^ l.detShift •
      eval (fun i ↦ (z i : A)) (diagramSchurPoly N A l.detShiftShape) • f 0 := by
  have hstep (l : DominantWeight N) : (∏ i, z i) • f l.val = f (l.shift 1).val := by
    have h := hz l N le_rfl
    rw [powersetCard_univ_self, sum_singleton, add_indicator_univ] at h
    rw [← h, Units.smul_def]
    simp [esymm, powersetCard_univ_self]
  have hshift (l : DominantWeight N) (m : ℤ) : f (l.shift m).val = (∏ i, z i) ^ m • f l.val := by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [← shift_shift, ← hstep, ih, smul_smul, zpow_add_one, mul_comm]
    | pred m ih =>
      rw [← inv_smul_eq_iff.2 (hstep (l.shift (-m - 1))).symm, shift_shift, sub_add_cancel, ih,
        smul_smul, zpow_sub_one, mul_comm]
  have hpoly := eq_eval_diagramSchurPoly_shape_smul hf (fun i ↦ (z i : A)) (fun l _ ↦ hz l)
    (isPolynomial_weightOfShape N l.detShiftShape)
  rw [shape_weightOfShape l.colLen_zero_detShiftShape_le] at hpoly
  rw [← hpoly, ← hshift, shift_weightOfShape_detShiftShape]

end Recursion

end TauCeti
