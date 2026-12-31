/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.Interlacing
public import TauCeti.Combinatorics.Young.SkewTableau.Kostka
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

/-!
# Skew Schur polynomials

The skew Schur polynomial of `outer / inner` is the weight generating function of its
semistandard tableaux in a finite alphabet. This file supplies the tableau-sum definition over
any commutative semiring, its coefficients and homogeneity, its agreement with the native Schur
polynomial on straight shapes, and stability under setting the last variable to zero. The weight
monomial of a tableau is the product of the variables given by its entries
(`TauCeti.BoundedSkewSSYT.monomial_weight_eq_prod_X`).
These identities allow straight and skew tableau generating functions to be used together.

Containment is built into the tableau type: if `inner ≤ outer` fails the polynomial is zero.
For `inner = outer` there is one empty tableau, contributing `1`, including in zero variables;
in zero variables there is no other (`TauCeti.skewSchurPoly_zero`).

Splitting off the largest letter of the skew tableaux, that is splitting the alphabet at its last
letter (`TauCeti.BoundedSkewSSYT.sum_eq_sum_Icc`), gives the branching rule for the coefficients
(`TauCeti.coeff_skewSchurPoly_succ`): the coefficient of `x^a` in `n + 1` variables is the sum,
over the diagrams `ν` with `outer / ν` a horizontal strip of `a n` cells, of the coefficient of the
first `n` exponents of `a` in the skew Schur polynomial of `ν / inner` in `n` variables. This is the
recursion that identifies the skew Schur polynomials with the specializations of the skew Schur
functions.

The file closes with the splitting of the alphabet. Cutting a tableau in `d + e` letters at the
letter `d` (`TauCeti.BoundedSkewSSYT.sum_eq_sum_Icc`) gives
`s_(λ/μ)(x, y) = ∑_ν s_(ν/μ)(x) s_(λ/ν)(y)`, the sum over the diagrams `μ ≤ ν ≤ λ`, for the
alphabets `x` of `d` letters and `y` of `e` letters. In particular
`s_λ(x, y) = ∑_(ν ≤ λ) s_ν(x) s_(λ/ν)(y)`. These are the identities that the comultiplication of
the symmetric functions, which also splits the alphabet, turns into coproduct formulas for Schur
and skew Schur functions.

## Main results

* `TauCeti.coeff_skewSchurPoly_eq_skewKostkaNumber`: the coefficient of `x^d` is the skew Kostka
  number of `d`, the number of semistandard tableaux of shape `outer / inner` and content `d`.
* `TauCeti.aeval_pow_skewSchurPoly`: the principal specialization `xᵢ = qⁱ` is the generating
  function of the tableaux by the sum of their entries.
* `TauCeti.skewSchurPoly_add_eq_sum`: the skew Schur polynomial in the letters `Fin (d + e)` as a
  sum of products of skew Schur polynomials in the first `d` and the last `e` letters.
* `TauCeti.rename_finSumFinEquiv_symm_skewSchurPoly`,
  `TauCeti.rename_finSumFinEquiv_symm_diagramSchurPoly`: the same identity on the disjoint alphabet
  `Fin d ⊕ Fin e`, for skew and for straight shapes.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), §5.1.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Chapter I, §5,
  including the splitting of the alphabet.
-/

public section

namespace TauCeti

open Finset MvPolynomial

namespace BoundedSkewSSYT

variable {n m : ℕ} {inner outer : YoungDiagram}

/-- The weight of a bounded skew tableau, as a monomial exponent on its finite alphabet. -/
noncomputable def weight (T : BoundedSkewSSYT n inner outer) : Fin n →₀ ℕ :=
  Finsupp.comapDomain Fin.val T.val.content Fin.val_injective.injOn

/-- Weight coordinates are the multiplicities of the corresponding letters. -/
@[simp]
theorem weight_apply (T : BoundedSkewSSYT n inner outer) (i : Fin n) :
    T.weight i = T.val.content i :=
  Finsupp.comapDomain_apply _ _ _ _

/-- Extending the finite weight by zero recovers the natural-number content. -/
theorem mapDomain_weight (T : BoundedSkewSSYT n inner outer) :
    Finsupp.mapDomain Fin.val T.weight = T.val.content := by
  apply Finsupp.mapDomain_comapDomain _ Fin.val_injective
  intro k hk
  refine ⟨⟨k, ?_⟩, rfl⟩
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hk) (T.content_eq_zero (by omega))

/-- Every skew cell contributes exactly one to the sum of the weight. -/
theorem sum_weight (T : BoundedSkewSSYT n inner outer) :
    ∑ i, T.weight i = outer.card - inner.card := by
  have h := T.val.sum_content
  rw [← T.mapDomain_weight, Finsupp.sum_mapDomain_index (fun _ => rfl)
    (fun _ _ _ => rfl)] at h
  exact (Finsupp.sum_fintype _ _ (fun _ => rfl)).symm.trans h

/-- A weight coordinate is positive exactly when some skew cell carries that letter. -/
theorem weight_pos_iff (T : BoundedSkewSSYT n inner outer) (k : Fin n) :
    0 < T.weight k ↔ ∃ c ∈ outer.cells \ inner.cells, T.val c.1 c.2 = k := by
  rw [weight_apply, SkewSemistandardYoungTableau.content_apply, Finset.card_pos]
  exact Finset.filter_nonempty_iff

/-- Enlarging the alphabet extends the weight by zero. -/
theorem weight_castLE (h : n ≤ m) (T : BoundedSkewSSYT n inner outer) :
    (T.castLE h).weight = Finsupp.mapDomain (Fin.castLE h) T.weight := by
  apply (Finsupp.mapDomain_injective Fin.val_injective)
  rw [mapDomain_weight, coe_castLE, ← Finsupp.mapDomain_comp]
  exact T.mapDomain_weight.symm

/-- The straight-shape comparison preserves weight. -/
@[simp]
theorem weight_botEquiv (T : BoundedSkewSSYT n ⊥ outer) :
    BoundedSSYT.weight (botEquiv n outer T) = T.weight := by
  ext i
  simp only [BoundedSSYT.weight_apply, weight_apply,
    SemistandardYoungTableau.content_apply, SkewSemistandardYoungTableau.content_apply,
    botEquiv_apply, YoungDiagram.cells_bot, Finset.sdiff_empty]

/-- **The number of bounded skew tableaux of a given weight is a skew Kostka number**: that of the
weight extended by zero. Boundedness is no extra condition on a tableau of that content, since the
letter on a skew cell occurs in the content, where the extension by zero vanishes outside the
alphabet. -/
theorem card_weight_eq (d : Fin n →₀ ℕ) :
    Nat.card {T : BoundedSkewSSYT n inner outer // T.weight = d} =
      skewKostkaNumber inner outer (Finsupp.mapDomain Fin.val d) := by
  have hlt (T : SkewSemistandardYoungTableau inner outer)
      (hT : ⇑T.content = ⇑(Finsupp.mapDomain Fin.val d)) (i j : ℕ)
      (hc : (i, j) ∈ outer.cells \ inner.cells) : T i j < n := by
    by_contra hn
    have hpos := T.content_apply_pos hc
    rw [hT, Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k, hk⟩ => hn (hk ▸ k.isLt)] at hpos
    exact hpos.false
  have hw (T : BoundedSkewSSYT n inner outer)
      (hT : ⇑T.val.content = ⇑(Finsupp.mapDomain Fin.val d)) : T.weight = d := by
    ext k
    rw [weight_apply, hT, Finsupp.mapDomain_apply_of_injective Fin.val_injective]
  refine (Nat.card_congr ?_).trans (skewKostkaNumber_def _ _ _).symm
  exact
    { toFun T := ⟨T.val.val, by rw [← mapDomain_weight, T.property]⟩
      invFun T := ⟨⟨T.val, hlt T.val T.property⟩, hw _ T.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The weight monomial of a bounded skew tableau is the product of the variables given by its
entries on the skew cells. -/
theorem monomial_weight_eq_prod_X {R : Type*} [CommSemiring R]
    (T : BoundedSkewSSYT n inner outer) :
    monomial T.weight (1 : R) = ∏ c : (outer.cells \ inner.cells : Finset (ℕ × ℕ)),
      X ⟨T.val c.val.1 c.val.2, T.entry_lt c.property⟩ := by
  classical
  have hw : T.weight = ∑ c : (outer.cells \ inner.cells : Finset (ℕ × ℕ)),
      Finsupp.single ⟨T.val c.val.1 c.val.2, T.entry_lt c.property⟩ 1 := by
    ext k
    rw [weight_apply, SkewSemistandardYoungTableau.content_apply]
    simp [sum_apply, Finsupp.single_apply, Fin.ext_iff, sum_boole,
      filter_attach fun c : ℕ × ℕ => T.val c.1 c.2 = k, @eq_comm ℕ k]
  rw [hw, monomial_sum_one]
  exact prod_congr rfl fun c _ => (X_pow_eq_monomial.symm.trans (pow_one _))

/-! ### Splitting the alphabet -/

variable {d e : ℕ} {ν : YoungDiagram}

/-- The lower part of a tableau split at `d` carries the weight of the first `d` letters.

Not a `simp` lemma: `simp` proves it from `TauCeti.BoundedSkewSSYT.weight_apply` and
`TauCeti.BoundedSkewSSYT.content_lowerPart`. -/
theorem weight_lowerPart (T : BoundedSkewSSYT (d + e) inner outer)
    (hν : T.val.splitShape d = ν) (i : Fin d) :
    (lowerPart T ν hν).weight i = T.weight (Fin.castAdd e i) := by
  simp [weight_apply, content_lowerPart _ _ i.isLt]

/-- The upper part of a tableau split at `d` carries the weight of the last `e` letters.

Not a `simp` lemma: `simp` proves it from `TauCeti.BoundedSkewSSYT.weight_apply` and
`TauCeti.BoundedSkewSSYT.content_upperPart`. -/
theorem weight_upperPart (T : BoundedSkewSSYT (d + e) inner outer)
    (hν : T.val.splitShape d = ν) (j : Fin e) :
    (upperPart T ν hν).weight j = T.weight (Fin.natAdd d j) := by
  simp [weight_apply]

/-- **The weight of a tableau split at `d`** is the weight of its lower part on the first `d`
letters plus the weight of its upper part on the last `e` letters. -/
theorem weight_eq_mapDomain_lowerPart_add_mapDomain_upperPart
    (T : BoundedSkewSSYT (d + e) inner outer) (hν : T.val.splitShape d = ν) :
    T.weight = Finsupp.mapDomain (Fin.castAdd e) (lowerPart T ν hν).weight +
      Finsupp.mapDomain (Fin.natAdd d) (upperPart T ν hν).weight := by
  ext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [add_apply, Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective _ _),
      Finsupp.mapDomain_of_notMem_range _ _ (by simp [Fin.ext_iff]; omega), weight_lowerPart,
      add_zero]
  · rw [add_apply, Finsupp.mapDomain_apply_of_injective (Fin.natAdd_injective _ _),
      Finsupp.mapDomain_of_notMem_range _ _ (by simp [Fin.ext_iff]; omega), weight_upperPart,
      zero_add]

end BoundedSkewSSYT

variable (n : ℕ) (R : Type*) [CommSemiring R] (inner outer : YoungDiagram)

/-- The skew Schur polynomial of `outer / inner` in `n` variables: one weight monomial
for each bounded semistandard skew tableau. -/
noncomputable def skewSchurPoly : MvPolynomial (Fin n) R :=
  ∑ T : BoundedSkewSSYT n inner outer, monomial T.weight 1

/-- The tableau-sum characterization of a skew Schur polynomial. -/
theorem skewSchurPoly_eq_sum :
    skewSchurPoly n R inner outer =
      ∑ T : BoundedSkewSSYT n inner outer, monomial T.weight 1 :=
  (rfl)

variable {n R inner outer}

/-- A skew Schur coefficient counts bounded tableaux of the given weight. -/
theorem coeff_skewSchurPoly (d : Fin n →₀ ℕ) :
    (skewSchurPoly n R inner outer).coeff d =
      (Nat.card {T : BoundedSkewSSYT n inner outer // T.weight = d} : R) := by
  classical
  simp [skewSchurPoly_eq_sum, coeff_monomial, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.sum_boole, eq_comm]

/-- **The coefficients of a skew Schur polynomial are skew Kostka numbers**: the coefficient of
`x^d` is the number of semistandard tableaux of shape `outer / inner` whose content is `d`
extended by zero. -/
theorem coeff_skewSchurPoly_eq_skewKostkaNumber (d : Fin n →₀ ℕ) :
    (skewSchurPoly n R inner outer).coeff d =
      (skewKostkaNumber inner outer (Finsupp.mapDomain Fin.val d) : R) := by
  rw [coeff_skewSchurPoly, BoundedSkewSSYT.card_weight_eq]

/-- Skew Schur polynomials are homogeneous of degree the number of skew cells. -/
theorem isHomogeneous_skewSchurPoly :
    (skewSchurPoly n R inner outer).IsHomogeneous (outer.card - inner.card) :=
  IsHomogeneous.sum _ _ _ fun T _ =>
    isHomogeneous_monomial _ ((Finsupp.degree_eq_sum _).trans T.sum_weight)

/-- Changing coefficients commutes with the skew Schur polynomial. -/
@[simp]
theorem map_skewSchurPoly {S : Type*} [CommSemiring S] (f : R →+* S) :
    MvPolynomial.map f (skewSchurPoly n R inner outer) = skewSchurPoly n S inner outer := by
  simp [skewSchurPoly_eq_sum, map_sum, map_monomial]

/-- Evaluation of a skew Schur polynomial is the sum of its tableau weights. -/
theorem eval_skewSchurPoly (x : Fin n → R) :
    eval x (skewSchurPoly n R inner outer) =
      ∑ T : BoundedSkewSSYT n inner outer, ∏ i, x i ^ T.weight i := by
  rw [skewSchurPoly_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun T _ => by
    rw [eval_monomial, one_mul]
    exact Finsupp.prod_fintype _ _ fun _ => pow_zero _

/-- **The principal specialization of a skew Schur polynomial** is the generating function of its
tableaux by the sum of their entries: at `xᵢ = qⁱ`, the skew Schur polynomial of `outer / inner` in
`n` variables is the sum of `q ^ (∑_c T c)` over the semistandard tableaux `T` of shape
`outer / inner` in the alphabet `{0, …, n - 1}`. -/
theorem aeval_pow_skewSchurPoly {A : Type*} [CommSemiring A] [Algebra R A] (q : A) :
    aeval (fun i : Fin n => q ^ (i : ℕ)) (skewSchurPoly n R inner outer) =
      ∑ T : BoundedSkewSSYT n inner outer, q ^ ∑ c ∈ outer.cells \ inner.cells, T.val c.1 c.2 := by
  rw [skewSchurPoly_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [T.monomial_weight_eq_prod_X, map_prod]
  simp only [aeval_X]
  exact (prod_coe_sort (outer.cells \ inner.cells) fun c => q ^ T.val c.1 c.2).trans
    (prod_pow_eq_pow_sum _ _ _)

/-- Evaluation at one counts the bounded skew tableaux. -/
@[simp]
theorem eval_one_skewSchurPoly :
    eval (fun _ => (1 : R)) (skewSchurPoly n R inner outer) =
      (Nat.card (BoundedSkewSSYT n inner outer) : R) := by
  simp [eval_skewSchurPoly, Nat.card_eq_fintype_card]

/-- A nonexistent skew shape has no tableau monomials. -/
theorem skewSchurPoly_eq_zero_of_not_le (h : ¬ inner ≤ outer) :
    skewSchurPoly n R inner outer = 0 := by
  have : IsEmpty (BoundedSkewSSYT n inner outer) := BoundedSkewSSYT.isEmpty_of_not_le h
  simp [skewSchurPoly_eq_sum]

/-- The empty skew shape contributes the constant polynomial one. -/
@[simp]
theorem skewSchurPoly_self (μ : YoungDiagram) : skewSchurPoly n R μ μ = 1 := by
  have hw (T : BoundedSkewSSYT n μ μ) : T.weight = 0 := by
    ext i
    simp [BoundedSkewSSYT.weight_apply, SkewSemistandardYoungTableau.content_apply]
  simp [skewSchurPoly_eq_sum, hw]

/-- A straight skew Schur polynomial is the native diagram-indexed Schur polynomial. -/
@[simp]
theorem skewSchurPoly_bot : skewSchurPoly n R ⊥ outer = diagramSchurPoly n R outer := by
  rw [skewSchurPoly_eq_sum, diagramSchurPoly_eq_sum]
  exact (Fintype.sum_equiv (BoundedSkewSSYT.botEquiv n outer) _ _
    fun T => by rw [BoundedSkewSSYT.weight_botEquiv])

/-- Setting the last variable to zero discards exactly the tableaux using the last letter,
leaving the skew Schur polynomial in the smaller alphabet.

Not a `simp` lemma: substituting polynomials for the variables, `simp` rewrites `aeval` to
`bind₁` by `MvPolynomial.aeval_eq_bind₁`, so this left-hand side is not in `simp`-normal form. -/
theorem aeval_snoc_zero_skewSchurPoly :
    aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) R) 0)
      (skewSchurPoly (n + 1) R inner outer) = skewSchurPoly n R inner outer := by
  classical
  rw [skewSchurPoly_eq_sum, map_sum, skewSchurPoly_eq_sum]
  symm
  apply Fintype.sum_of_injective (BoundedSkewSSYT.castLE (Nat.le_succ n))
    (BoundedSkewSSYT.castLE_injective _) _ _
  · intro T hT
    have hw : T.weight (Fin.last n) ≠ 0 := by
      intro hw
      apply hT
      apply (BoundedSkewSSYT.exists_castLE_iff _ T).mpr
      intro i j hc
      have hne : T.val i j ≠ n := fun he =>
        (Nat.ne_of_gt ((T.weight_pos_iff (Fin.last n)).mpr ⟨(i, j), hc, he⟩)) hw
      have := T.entry_lt hc
      omega
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    exact Finset.prod_eq_zero (Finset.mem_univ (Fin.last n))
      (by rw [Fin.snoc_last, zero_pow hw])
  · intro T
    rw [BoundedSkewSSYT.weight_castLE, ← rename_monomial, aeval_rename]
    have hx : Fin.snoc (X : Fin n → MvPolynomial (Fin n) R) 0 ∘
        Fin.castLE (Nat.le_succ n) = X := by
      funext i
      have hi : Fin.castLE (Nat.le_succ n) i = i.castSucc := Fin.ext rfl
      simp only [Function.comp_apply, hi, Fin.snoc_castSucc]
    rw [hx, aeval_X_left_apply]

open scoped Classical in
/-- **With no letters there is only the empty skew shape**: in zero variables the skew Schur
polynomial of `outer / inner` is `1` when the two diagrams agree and `0` otherwise, since a skew
cell would need a letter. -/
theorem skewSchurPoly_zero :
    skewSchurPoly 0 R inner outer = if inner = outer then 1 else 0 := by
  split_ifs with h
  · subst h
    exact skewSchurPoly_self inner
  · have : IsEmpty (BoundedSkewSSYT 0 inner outer) := ⟨fun T => h (le_antisymm T.val.le
      fun c hc => by
        by_contra hci
        have := T.entry_lt_of_mem (i := c.1) (j := c.2) hc hci
        omega)⟩
    simp [skewSchurPoly_eq_sum]

namespace BoundedSkewSSYT

variable {n : ℕ}

/-- **The top letter fills exactly the cells outside the split shape**: splitting a skew tableau in
the letters `{0, …, n}` at its top letter `n`, the multiplicity of `n` is `|outer| - |ν|`, where
`ν` is the split shape. -/
theorem card_splitShape_add_weight_last {inner outer : YoungDiagram}
    (T : BoundedSkewSSYT (n + 1) inner outer) :
    (T.val.splitShape n).card + T.weight (Fin.last n) = outer.card := by
  rw [weight_apply, Fin.val_last, ← T.val.card_splitShape_succ, T.splitShape_eq_outer le_rfl]

/-- **The weight-refined branching rule for skew tableaux.** The skew tableaux of shape
`outer / inner` in the letters `{0, …, n}` with weight `c` are counted by the skew tableaux of
shape `ν / inner` with weight `c` restricted to the letters `{0, …, n - 1}`, over the shapes `ν`
interlacing `outer` whose size falls short of `|outer|` by the multiplicity `c n` of the top
letter. This splits the alphabet at the top letter (`TauCeti.BoundedSkewSSYT.sum_eq_sum_Icc`); the
upper parts are the skew tableaux in one letter, which exist, uniquely, exactly on the horizontal
strips (`TauCeti.BoundedSkewSSYT.card_one`). -/
theorem card_weight_eq_sum_interlacingShapes (inner outer : YoungDiagram)
    (c : Fin (n + 1) → ℕ) :
    Nat.card {T : BoundedSkewSSYT (n + 1) inner outer // ⇑T.weight = c} =
      ∑ ν ∈ YoungDiagram.interlacingShapes (outer.colLen 0) outer with
          ν.card + c (Fin.last n) = outer.card,
        Nat.card {T : BoundedSkewSSYT n inner ν // ⇑T.weight = fun i => c i.castSucc} := by
  classical
  let g (ν : YoungDiagram) (U : BoundedSkewSSYT n inner ν) : ℕ :=
    if (⇑U.weight = fun i => c i.castSucc) ∧ ν.card + c (Fin.last n) = outer.card then 1 else 0
  have key (T : BoundedSkewSSYT (n + 1) inner outer) : ⇑T.weight = c ↔
      (⇑(lowerPart T _ rfl).weight = fun i => c i.castSucc) ∧
        (T.val.splitShape n).card + c (Fin.last n) = outer.card := by
    have hlast := card_splitShape_add_weight_last T
    simp only [funext_iff, Fin.forall_fin_succ', weight_lowerPart]
    exact and_congr_right fun _ => by omega
  -- The shapes between `inner` and `outer` interlacing `outer` are the interlacing shapes
  -- containing `inner`.
  have hshapes : {ν ∈ Finset.Icc inner outer | YoungDiagram.InterlacedBy outer ν} =
      {ν ∈ YoungDiagram.interlacingShapes (outer.colLen 0) outer | inner ≤ ν} := by
    ext ν
    simp only [Finset.mem_filter, Finset.mem_Icc, YoungDiagram.mem_interlacingShapes]
    exact ⟨fun ⟨⟨hi, _⟩, h⟩ => ⟨⟨h, YoungDiagram.colLen_le_of_le h.le 0⟩, hi⟩,
      fun ⟨⟨h, _⟩, hi⟩ => ⟨⟨hi, h.le⟩, h⟩⟩
  calc Nat.card {T : BoundedSkewSSYT (n + 1) inner outer // ⇑T.weight = c}
      = ∑ T : BoundedSkewSSYT (n + 1) inner outer,
          g (T.val.splitShape n) (lowerPart T _ rfl) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
        exact Finset.sum_congr rfl fun T _ => if_congr (key T) rfl rfl
    _ = ∑ ν ∈ Finset.Icc inner outer, ∑ U : BoundedSkewSSYT n inner ν,
          ∑ _V : BoundedSkewSSYT 1 ν outer, g ν U :=
        sum_eq_sum_Icc n 1 inner outer fun ν U _ => g ν U
    -- The upper parts are the skew tableaux in one letter: one on a horizontal strip, else none.
    _ = ∑ ν ∈ Finset.Icc inner outer with YoungDiagram.InterlacedBy outer ν,
          ∑ U : BoundedSkewSSYT n inner ν, g ν U := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ν _ => ?_
        simp only [Finset.sum_const, Finset.card_univ, card_one]
        split_ifs <;> simp
    _ = ∑ ν ∈ YoungDiagram.interlacingShapes (outer.colLen 0) outer,
          ∑ U : BoundedSkewSSYT n inner ν, g ν U := by
        rw [hshapes]
        refine Finset.sum_filter_of_ne fun ν _ hne => ?_
        by_contra hi
        have := isEmpty_of_not_le (n := n) hi
        exact hne (Finset.sum_of_isEmpty _)
    _ = _ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ν _ => ?_
        by_cases h : ν.card + c (Fin.last n) = outer.card
        · simp only [g, h, and_true, ↓reduceIte]
          rw [← Finset.card_filter, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
        · simp [g, h]

end BoundedSkewSSYT

/-- **The branching rule for the coefficients of skew Schur polynomials.** The coefficient of
`x^a` in the skew Schur polynomial of `outer / inner` in `n + 1` variables is the sum, over the
shapes `ν` interlacing `outer` with `|ν| + a n = |outer|`, of the coefficient of `x^a` with its
last exponent dropped in the skew Schur polynomial of `ν / inner` in `n` variables. -/
theorem coeff_skewSchurPoly_succ (a : Fin (n + 1) →₀ ℕ) :
    (skewSchurPoly (n + 1) R inner outer).coeff a =
      ∑ ν ∈ YoungDiagram.interlacingShapes (outer.colLen 0) outer with
          ν.card + a (Fin.last n) = outer.card,
        (skewSchurPoly n R inner ν).coeff
          (Finsupp.equivFunOnFinite.symm fun i => a i.castSucc) := by
  simp only [coeff_skewSchurPoly, ← DFunLike.coe_fn_eq, Finsupp.coe_equivFunOnFinite_symm]
  rw [BoundedSkewSSYT.card_weight_eq_sum_interlacingShapes inner outer a, Nat.cast_sum]

/-! ### Splitting the alphabet -/

section Split

variable (R) (d e : ℕ)

/-- **A skew Schur polynomial in two consecutive alphabets.** In the letters `x₀, …, x_(d+e-1)`,
the skew Schur polynomial of `outer / inner` is the sum, over the diagrams `ν` between `inner` and
`outer`, of the skew Schur polynomial of `ν / inner` in the first `d` letters times that of
`outer / ν` in the last `e` letters. -/
theorem skewSchurPoly_add_eq_sum (inner outer : YoungDiagram) :
    skewSchurPoly (d + e) R inner outer =
      ∑ ν ∈ Finset.Icc inner outer, rename (Fin.castAdd e) (skewSchurPoly d R inner ν) *
        rename (Fin.natAdd d) (skewSchurPoly e R ν outer) := by
  calc skewSchurPoly (d + e) R inner outer
      = ∑ T : BoundedSkewSSYT (d + e) inner outer,
          monomial (Finsupp.mapDomain (Fin.castAdd e)
              (BoundedSkewSSYT.lowerPart T _ rfl).weight +
            Finsupp.mapDomain (Fin.natAdd d) (BoundedSkewSSYT.upperPart T _ rfl).weight) 1 :=
        (skewSchurPoly_eq_sum _ _ _ _).trans <| Finset.sum_congr rfl fun T _ => by
          rw [← BoundedSkewSSYT.weight_eq_mapDomain_lowerPart_add_mapDomain_upperPart]
    _ = ∑ ν ∈ Finset.Icc inner outer, ∑ U : BoundedSkewSSYT d inner ν,
          ∑ V : BoundedSkewSSYT e ν outer,
            monomial (Finsupp.mapDomain (Fin.castAdd e) U.weight +
              Finsupp.mapDomain (Fin.natAdd d) V.weight) (1 : R) :=
        BoundedSkewSSYT.sum_eq_sum_Icc d e inner outer fun _ U V =>
          monomial (Finsupp.mapDomain (Fin.castAdd e) U.weight +
            Finsupp.mapDomain (Fin.natAdd d) V.weight) (1 : R)
    _ = _ := by
      simp only [skewSchurPoly_eq_sum, map_sum, Finset.sum_mul_sum, rename_monomial,
        monomial_mul_monomial, mul_one]

/-- **A skew Schur polynomial in two disjoint alphabets**: on the alphabet `Fin d ⊕ Fin e`, the
skew Schur polynomial of `outer / inner` is `∑_ν s_(ν/inner)(x) s_(outer/ν)(y)`, the sum over the
diagrams `ν` between `inner` and `outer`. -/
theorem rename_finSumFinEquiv_symm_skewSchurPoly (inner outer : YoungDiagram) :
    rename finSumFinEquiv.symm (skewSchurPoly (d + e) R inner outer) =
      ∑ ν ∈ Finset.Icc inner outer, rename Sum.inl (skewSchurPoly d R inner ν) *
        rename Sum.inr (skewSchurPoly e R ν outer) := by
  have hl : (finSumFinEquiv.symm ∘ Fin.castAdd e : Fin d → Fin d ⊕ Fin e) = Sum.inl :=
    funext finSumFinEquiv_symm_apply_castAdd
  have hr : (finSumFinEquiv.symm ∘ Fin.natAdd d : Fin e → Fin d ⊕ Fin e) = Sum.inr :=
    funext finSumFinEquiv_symm_apply_natAdd
  simp only [skewSchurPoly_add_eq_sum, map_sum, map_mul, rename_rename, hl, hr]

/-- **A Schur polynomial in two disjoint alphabets**: on the alphabet `Fin d ⊕ Fin e`,
`s_μ(x, y) = ∑_(ν ≤ μ) s_ν(x) s_(μ/ν)(y)`. -/
theorem rename_finSumFinEquiv_symm_diagramSchurPoly (μ : YoungDiagram) :
    rename finSumFinEquiv.symm (diagramSchurPoly (d + e) R μ) =
      ∑ ν ∈ Finset.Icc ⊥ μ, rename Sum.inl (diagramSchurPoly d R ν) *
        rename Sum.inr (skewSchurPoly e R ν μ) := by
  simpa only [skewSchurPoly_bot] using rename_finSumFinEquiv_symm_skewSchurPoly R d e ⊥ μ

end Split

end TauCeti
