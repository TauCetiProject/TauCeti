/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.PPartition
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Descent
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.PPartition
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew
import TauCeti.Order.Monotone.FiberCard

/-!
# Gessel's expansion of skew Schur polynomials

The semistandard tableaux of a skew shape `outer / inner` are the P-partitions of its cells,
ordered componentwise, for any labelling `γ` of the cells that never decreases from left to right
along a row and decreases down each column (`TauCeti.BoundedSkewSSYT.pPartitionEquiv`). So, for
`inner ≤ outer`, the skew Schur polynomial in `n` variables is the P-partition enumerator of the
labelled cell poset (`TauCeti.skewSchurPoly_eq_pPartitionEnumerator`). Since the linear extensions
of the cell poset are the standard skew tableaux
(`TauCeti.SkewStandardYoungTableau.linearExtensionEquiv`), the expansion of a P-partition enumerator
over linear extensions becomes a sum over the standard tableaux `T` of shape `outer / inner`
(`TauCeti.skewSchurPoly_eq_sum_pPartitionEnumerator`).

For the labelling that reads the rows from the bottom up, each from left to right, the chain
enumerator of `T` is the sum of the monomials `x_(f 0) ⋯ x_(f (m - 1))`, for `m` the number of
skew cells, over the weakly increasing `f : Fin m → Fin n` with `f i < f (i + 1)` at every descent
`i` of `T`. This is **Gessel's expansion**
`s_(outer / inner) = Σ_T F_(Des T)` (`TauCeti.skewSchurPoly_eq_sum_sum_prod_X`), where for a set
`D` of zero-indexed descent positions the fundamental quasisymmetric polynomial `F_D` is exactly
the inner sum. In terms of the fundamental quasisymmetric polynomials `F_α` of compositions, this
is the sum of `F_α` for `α` the descent composition of `T`
(`TauCeti.skewSchurPoly_eq_sum_fundamentalQuasisymmetric`). For an empty inner diagram the
standard skew tableaux are the standard Young tableaux, with the same descents, which gives
Gessel's expansion of the Schur polynomial of a Young diagram
(`TauCeti.diagramSchurPoly_eq_sum_fundamentalQuasisymmetric`).

Comparing the coefficients of a monomial in Gessel's expansion counts the semistandard tableaux of a
given content by their standardizations (`TauCeti.skewKostkaNumber_card_filter_eq`).

## Main results

* `TauCeti.skewSchurPoly_eq_pPartitionEnumerator`: a skew Schur polynomial is the P-partition
  enumerator of its cells.
* `TauCeti.skewSchurPoly_eq_sum_pPartitionEnumerator`: the expansion over standard skew tableaux
  of the chain enumerators.
* `TauCeti.skewSchurPoly_eq_sum_sum_prod_X`: Gessel's expansion over the standard skew tableaux,
  through their descent sets.
* `TauCeti.skewSchurPoly_eq_sum_fundamentalQuasisymmetric`: the same, through the fundamental
  quasisymmetric polynomials `F_α`.
* `TauCeti.diagramSchurPoly_eq_sum_fundamentalQuasisymmetric`: Gessel's expansion of a Schur
  polynomial over the standard Young tableaux.
* `TauCeti.skewKostkaNumber_card_filter_eq`: the number of semistandard tableaux whose entries are
  the letters of a weakly increasing word `f` is the number of standard tableaux `T` with
  `f i < f (i + 1)` at each descent `i` of `T`.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19, Theorem 7.19.7.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.2.
* C. Defant (AxiomProver), AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0), file
  `EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/DescentSymmetry.lean`:
  `TauCeti.skewKostkaNumber_card_filter_eq` is the counterpart, for skew Kostka numbers, of its
  theorem `coeff_funContent_skewSchurFun`, also obtained there from Gessel's expansion.
-/

public section

namespace TauCeti

open Finsupp MvPolynomial Function

variable {n : ℕ} {R : Type*} [CommSemiring R] {inner outer : YoungDiagram}

/-- **A skew Schur polynomial is a P-partition enumerator**: for `inner ≤ outer` and a labelling
`γ` of the skew cells that never decreases from left to right along a row and decreases down each
column, the skew Schur polynomial of `outer / inner` in `n` variables is the P-partition enumerator
`K_(P,γ)` of the skew cells `P`, ordered componentwise. -/
theorem skewSchurPoly_eq_pPartitionEnumerator (hle : inner ≤ outer) {L : Type*} [LT L]
    {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      ¬ γ b < γ a)
    (hcol : ∀ a b : ↥(outer.cells \ inner.cells), a.val.2 = b.val.2 → a.val.1 < b.val.1 →
      γ b < γ a) :
    skewSchurPoly n R inner outer = pPartitionEnumerator (Fin n) R γ := by
  rw [skewSchurPoly_eq_sum, pPartitionEnumerator_def]
  conv_rhs => rw [← Finset.sum_coe_sort]
  refine Fintype.sum_equiv ((BoundedSkewSSYT.pPartitionEquiv hle hrow hcol).trans
    (Equiv.subtypeEquivRight fun f => ?_)) _ _ fun T => ?_
  · simp
  · rw [T.monomial_weight_eq_prod_X, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe,
      BoundedSkewSSYT.coe_pPartitionEquiv_apply]
    exact Finset.prod_congr rfl fun c _ =>
      congrArg X (Fin.ext (BoundedSkewSSYT.coe_toFilling T c).symm)

open Classical in
/-- A sum over the linear extensions of a finite poset `P`, indexed by `Fin (Fintype.card P)`, is
a sum over any type `ι` equivalent to the linear extensions indexed by `Fin N`, for `N` the
cardinality of `P`. -/
private theorem sum_linearExtension_eq_sum {P M ι : Type*} [PartialOrder P] [Fintype P]
    [AddCommMonoid M] [Fintype ι] {N : ℕ} (h : Fintype.card P = N)
    (e : ι ≃ {w : Fin N ≃ P // StrictMono w.symm}) (G : ∀ k, (Fin k ≃ P) → M) :
    ∑ w : {w : Fin (Fintype.card P) ≃ P // StrictMono w.symm}, G _ w.val =
      ∑ i, G N (e i).val := by
  subst h
  exact Fintype.sum_equiv e.symm _ _ fun w => by rw [Equiv.apply_symm_apply]

/-- **The expansion of a skew Schur polynomial over standard skew tableaux**: for an injective
labelling `γ` of the skew cells that increases along each row and decreases down each column, the
skew Schur polynomial of `outer / inner` is the sum, over the standard tableaux
`T` of shape `outer / inner`, of the P-partition enumerators of the chain `Fin m` labelled by
`γ ∘ T⁻¹`, where `m` is the number of skew cells and `T⁻¹` sends a label to its cell. -/
theorem skewSchurPoly_eq_sum_pPartitionEnumerator {L : Type*} [LinearOrder L]
    {γ : ↥(outer.cells \ inner.cells) → L} (hγ : Injective γ)
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      γ a < γ b)
    (hcol : ∀ a b : ↥(outer.cells \ inner.cells), a.val.2 = b.val.2 → a.val.1 < b.val.1 →
      γ b < γ a) :
    skewSchurPoly n R inner outer =
      ∑ T : SkewStandardYoungTableau inner outer,
        pPartitionEnumerator (Fin n) R (γ ∘ T.labeling.symm) := by
  by_cases hle : inner ≤ outer
  swap
  · have : IsEmpty (SkewStandardYoungTableau inner outer) := ⟨fun T => hle T.le⟩
    simp [skewSchurPoly_eq_zero_of_not_le hle]
  have hcard : Fintype.card ↥(outer.cells \ inner.cells) = outer.card - inner.card := by
    rw [Fintype.card_coe, YoungDiagram.card_cells_sdiff hle]
  rw [skewSchurPoly_eq_pPartitionEnumerator hle (fun a b h h' => (hrow a b h h').not_gt) hcol,
    pPartitionEnumerator_eq_sum_pPartitionEnumerator_comp hγ,
    sum_linearExtension_eq_sum hcard (SkewStandardYoungTableau.linearExtensionEquiv hle)
      fun _ w => pPartitionEnumerator (Fin n) R (γ ∘ w)]
  simp only [SkewStandardYoungTableau.coe_linearExtensionEquiv_apply]

/-- The labelling of the cells that reads the rows from the bottom up, each from left to right. -/
private def readingLabel (c : ℕ × ℕ) : ℕᵒᵈ ×ₗ ℕ :=
  toLex (OrderDual.toDual c.1, c.2)

private theorem readingLabel_lt_readingLabel_iff {c c' : ℕ × ℕ} :
    readingLabel c < readingLabel c' ↔ c'.1 < c.1 ∨ c.1 = c'.1 ∧ c.2 < c'.2 := by
  simp only [readingLabel, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual,
    OrderDual.toDual_inj]

/-- For consecutive labels `i` and `j = i + 1` of a standard skew tableau `T`, the reading label
decreases from the cell of `i` to the cell of `j` exactly when `i` is a descent of `T`. -/
private theorem readingLabel_lt_readingLabel_iff_mem_descents
    (T : SkewStandardYoungTableau inner outer) {i j : Fin (outer.card - inner.card)}
    (hij : (j : ℕ) = i + 1) :
    readingLabel (T.labeling.symm j).val < readingLabel (T.labeling.symm i).val ↔
      (i : ℕ) ∈ T.descents := by
  rw [readingLabel_lt_readingLabel_iff, T.mem_descents_iff_labeling_symm hij, or_iff_left_iff_imp]
  -- If the cell of `j` lies to the left of the cell of `i`, it lies in a row strictly below.
  exact fun ⟨_, hcol⟩ => (T.row_lt_iff_col_le (by
    simpa only [SkewStandardYoungTableau.apply_labeling_symm] using hij)).mpr hcol.le

open Classical in
/-- **Gessel's expansion** of a skew Schur polynomial: in `n` variables, the skew Schur polynomial
of `outer / inner` is the sum, over the standard tableaux `T` of shape `outer / inner`, of the
fundamental quasisymmetric polynomial `F_(Des T)` of the descent set of `T`. Here, for `m` the
number of skew cells, `F_(Des T)` is the sum of the monomials `x_(f 0) ⋯ x_(f (m - 1))` over the
weakly increasing `f : Fin m → Fin n` with `f i < f (i + 1)` whenever `i` is a descent of `T`. -/
theorem skewSchurPoly_eq_sum_sum_prod_X :
    skewSchurPoly n R inner outer =
      ∑ T : SkewStandardYoungTableau inner outer,
        ∑ f ∈ (Finset.univ : Finset (Fin (outer.card - inner.card) → Fin n)).filter fun f =>
            Monotone f ∧ ∀ i j : Fin (outer.card - inner.card),
              (i : ℕ) ∈ T.descents → (j : ℕ) = i + 1 → f i < f j,
          ∏ i, X (f i) := by
  by_cases hle : inner ≤ outer
  swap
  · have : IsEmpty (SkewStandardYoungTableau inner outer) := ⟨fun T => hle T.le⟩
    simp [skewSchurPoly_eq_zero_of_not_le hle]
  have hγ : Injective fun c : ↥(outer.cells \ inner.cells) => readingLabel c.val := fun a b h =>
    Subtype.ext (Prod.ext (OrderDual.toDual_inj.mp (congrArg (fun x => (ofLex x).1) h))
      (congrArg (fun x => (ofLex x).2) h))
  rw [skewSchurPoly_eq_sum_pPartitionEnumerator hγ
    (fun _ _ hi hj => readingLabel_lt_readingLabel_iff.mpr (Or.inr ⟨hi, hj⟩))
    (fun _ _ _ hi => readingLabel_lt_readingLabel_iff.mpr (Or.inl hi))]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [pPartitionEnumerator_def]
  refine Finset.sum_congr (Finset.ext fun f => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    isPPartition_fin_iff_monotone_descentSet]
  refine and_congr_right fun _ => forall₂_congr fun i j => ?_
  -- At an adjacent pair, a descent of the label word is a descent of `T`.
  exact ⟨fun h hi hij => h ((mem_descentSet_iff_lt hij).mpr
      ((readingLabel_lt_readingLabel_iff_mem_descents T hij).mpr hi)) hij,
    fun h hi hij => h ((readingLabel_lt_readingLabel_iff_mem_descents T hij).mp
      ((mem_descentSet_iff_lt hij).mp hi)) hij⟩

open Finset in
/-- **Semistandard tableaux of a given content, by standardization**: for a weakly increasing word
`f` of length `|outer| - |inner|`, the number of semistandard tableaux of shape `outer / inner`
whose entries are the letters of `f`, with multiplicities, is the number of standard tableaux `T` of
shape `outer / inner` such that `f i < f (i + 1)` for every descent `i` of `T`. -/
theorem skewKostkaNumber_card_filter_eq {f : Fin (outer.card - inner.card) → ℕ} (hf : Monotone f) :
    skewKostkaNumber inner outer (fun k => #{i | f i = k}) =
      #{T : SkewStandardYoungTableau inner outer | ∀ i j : Fin (outer.card - inner.card),
        (i : ℕ) ∈ T.descents → (j : ℕ) = i + 1 → f i < f j} := by
  classical
  obtain ⟨m, hm⟩ := (univ.image f).exists_nat_subset_range
  have hlt (i) : f i < m := mem_range.mp (hm (mem_image_of_mem f (mem_univ i)))
  -- Both sides are the coefficient of `x_(f 0) ⋯ x_(f (n - 1))` in `s_(outer / inner)`.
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
  rw [sum_congr rfl fun g hg => if_congr (heF (mem_filter.mp hg).2.1) rfl rfl,
    Finset.sum_ite_eq']
  simp only [mem_filter_univ, hF, true_and, F, Fin.mk_lt_mk]

/-- **Gessel's expansion through the fundamental quasisymmetric polynomials**: in `n` variables,
the skew Schur polynomial of `outer / inner` is the sum, over the standard tableaux `T` of shape
`outer / inner`, of the fundamental quasisymmetric polynomial `F_α` of the descent composition `α`
of `T`. -/
theorem skewSchurPoly_eq_sum_fundamentalQuasisymmetric :
    skewSchurPoly n R inner outer =
      ∑ T : SkewStandardYoungTableau inner outer,
        fundamentalQuasisymmetric (Fin n) R T.descentComposition := by
  simp only [SkewStandardYoungTableau.descentComposition_eq_ofDescentSet,
    fundamentalQuasisymmetric_ofDescentSet]
  exact skewSchurPoly_eq_sum_sum_prod_X

/-- **Gessel's expansion of a Schur polynomial**: in `n` variables, the Schur polynomial of a
Young diagram `μ` is the sum, over the standard Young tableaux `T` of shape `μ`, of the fundamental
quasisymmetric polynomial `F_α` of the composition `α` of `|μ|` whose descent positions are the
descents of `T`. -/
theorem diagramSchurPoly_eq_sum_fundamentalQuasisymmetric (μ : YoungDiagram) :
    diagramSchurPoly n R μ =
      ∑ T : StandardYoungTableau μ,
        fundamentalQuasisymmetric (Fin n) R (Composition.ofDescentSet μ.card T.descents) := by
  have hcard : μ.card - (⊥ : YoungDiagram).card = μ.card := by simp [YoungDiagram.card]
  rw [← skewSchurPoly_bot, skewSchurPoly_eq_sum_fundamentalQuasisymmetric]
  refine Fintype.sum_equiv (SkewStandardYoungTableau.botEquiv μ) _ _ fun T => ?_
  rw [SkewStandardYoungTableau.descentComposition_eq_ofDescentSet,
    SkewStandardYoungTableau.descents_botEquiv, hcard]

end TauCeti
