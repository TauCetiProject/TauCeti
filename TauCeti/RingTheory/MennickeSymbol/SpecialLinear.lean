/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Extend
public import TauCeti.RingTheory.MennickeSymbol.Matrix
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Permutation

/-!
# Mennicke symbols from homomorphisms on `SLₙ(A, I)`, `n ≥ 3`

Let `A` be a commutative ring, `I` an ideal of `A`, and `n` a finite index type with at least three
elements. Write `SLₙ(A, I)` for the principal congruence subgroup of level `I`, the kernel of
reduction `SLₙ(A) → SLₙ(A ⧸ I)`. Let `κ : SLₙ(A, I) →* C` be a homomorphism to an arbitrary group
which is invariant under conjugation by elementary matrices: `κ (x g x⁻¹) = κ g` whenever the
image of `x ∈ SLₙ(A)` in `GLₙ(A)` lies in the elementary subgroup `Eₙ(A)`. Fix an embedding
`e : Fin 2 ↪ n`, such as the inclusion of the first two indices, and write `g ⊕ 1` for the extension
by the identity along `e` of `g ∈ SL₂(A, I)`.

Bass, Milnor and Serre prove that `(a, b) ↦ κ (g ⊕ 1)`, for any `g ∈ SL₂(A, I)` with first row
`(a, b)`, is a well-defined Mennicke symbol on `W(A, I)` (Theorem 5.4). Such homomorphisms include
the class map of `SLₙ(A, I)` into relative `K₁(A, I)`, by the relative Whitehead lemma, and the
projection onto `SLₙ(A, I) / Eₙ(A, I)` whenever `⁅Eₙ(A), SLₙ(A, I)⁆ ≤ Eₙ(A, I)`. The induced
Mennicke symbol factors through the universal Mennicke group (`Ideal.MennickeGroup.lift`), which is
how Bass, Milnor and Serre compute these groups.

The argument only uses three-by-three products.

* `κ` kills every transvection `eᵢⱼ(t)` of `SLₙ(A, I)`: it is the commutator of `eᵢₗ(t)`, for a
  third index `l`, with the elementary matrix `eₗⱼ(1)`.
* Two matrices of `SL₂(A, I)` with the same first row differ by a lower transvection with parameter
  in `I` (`Ideal.MennickePair.ofSL_eq_ofSL_iff`), so the value does not depend on the completion.
* The first Mennicke move `(a, b) ↦ (a, b + t a)`, `t ∈ I`, is right multiplication by `e₀₁(t)`; the
  second, `(a, b) ↦ (a + t b, b)` with `t ∈ A`, is conjugation by `e₁₀(-t)`.
* For `α₁ = [[a, b₁], [c₁, d₁]]` and `α₂ = [[a, b₂], [c₂, d₂]]` in `SL₂(A, I)`, in `SL₃(A)`
  `(α₁ ⊕ 1) (1 ⊕ α₂) = e₂₁(c₂) F e₁₀(c₁) e₁₂(d₁ b₂) e₀₁(b₁)`, where `F` is the matrix
  `β = [[a, b₁ b₂], [-c₁ c₂, d₂ - c₂ d₁ b₂]]` of `SL₂(A, I)` placed on the coordinates `0` and `2`.
  Since `1 ⊕ α₂` is conjugate to `α₂ ⊕ 1` by a cyclic permutation matrix and `F` to `β ⊕ 1` by a
  signed permutation matrix, both elementary, this gives `[b₁ b₂/a] = [b₁/a] [b₂/a]`.

## Main definitions

* `Ideal.mennickeSymbolOfSL`: the first-row symbol `(a, b) ↦ κ (g ⊕ 1)` of `κ`, evaluated on the
  Bézout completion `Ideal.MennickePair.toSL`.

## Main results

* `Ideal.map_eq_one_of_coe_eq_transvection`: `κ` kills the transvections of `SLₙ(A, I)`.
* `Ideal.mennickeSymbolOfSL_ofSL`: the symbol does not depend on the completion.
* `Ideal.eq_mennickeSymbolOfSL`: it is the only function on `W(A, I)` with these values.
* `Ideal.isMennickeSymbol_mennickeSymbolOfSL`: it is a Mennicke symbol (Bass–Milnor–Serre,
  Theorem 5.4).

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §5, Theorem 5.4,
  pp. 101–103.
-/

public section

open Matrix (SpecialLinearGroup GeneralLinearGroup)
open TauCeti

namespace Ideal

variable {A : Type*} [CommRing A] {I : Ideal A} {C : Type*} [Group C]

/-! ### Transvections in `SLι(A, I)` -/

section Transvection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An off-diagonal entry of a matrix of `SLι(A, I)` lies in `I`. -/
private theorem apply_mem_of_ne (g : (SpecialLinearGroup.map (n := ι) (Ideal.Quotient.mk I)).ker)
    {i j : ι} (hij : i ≠ j) : (g : SpecialLinearGroup ι A) i j ∈ I := by
  simpa [Matrix.one_apply_ne hij] using
    SpecialLinearGroup.mem_ker_map_quotientMk_iff.1 g.property i j

/-- A diagonal entry of a matrix of `SLι(A, I)` is congruent to `1` modulo `I`. -/
private theorem apply_self_sub_one_mem
    (g : (SpecialLinearGroup.map (n := ι) (Ideal.Quotient.mk I)).ker) (i : ι) :
    (g : SpecialLinearGroup ι A) i i - 1 ∈ I := by
  simpa using SpecialLinearGroup.mem_ker_map_quotientMk_iff.1 g.property i i

/-- The transvection `eᵢⱼ(t) = 1 + t Eᵢⱼ` with `t ∈ I`, as an element of `SLι(A, I)`. -/
private def transvectionKer {i j : ι} (hij : i ≠ j) {t : A} (ht : t ∈ I) :
    (SpecialLinearGroup.map (n := ι) (Ideal.Quotient.mk I)).ker :=
  ⟨SpecialLinearGroup.transvection hij t, SpecialLinearGroup.mem_ker_map_quotientMk_iff.2
    fun a b ↦ by
      rw [SpecialLinearGroup.transvection_coe, Matrix.add_apply, add_sub_cancel_left,
        Matrix.single_apply]
      split_ifs
      exacts [ht, I.zero_mem]⟩

private theorem coe_transvectionKer {i j : ι} (hij : i ≠ j) {t : A} (ht : t ∈ I) :
    ((transvectionKer hij ht : (SpecialLinearGroup.map (n := ι) (Ideal.Quotient.mk I)).ker) :
      SpecialLinearGroup ι A) = SpecialLinearGroup.transvection hij t :=
  (rfl)

private theorem map_transvectionKer_eq_one
    {κ : (SpecialLinearGroup.map (n := ι) (Ideal.Quotient.mk I)).ker →* C}
    (hκ : ∀ x : SpecialLinearGroup ι A, SpecialLinearGroup.toGL x ∈ elementarySubgroup ι A →
      ∀ g, κ (MulAut.conjNormal x g) = κ g)
    {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hlj : l ≠ j) {t : A} (ht : t ∈ I) :
    κ (transvectionKer hij ht) = 1 := by
  have hy : SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hlj (1 : A)) ∈
      elementarySubgroup ι A := by
    rw [toGL_transvection_eq_transvectionUnit]
    exact transvectionUnit_mem_elementarySubgroup _ _
  -- `eᵢⱼ(t) = ⁅eᵢₗ(t), eₗⱼ(1)⁆ = eᵢₗ(t) · (eₗⱼ(1) eᵢₗ(t)⁻¹ eₗⱼ(1)⁻¹)`
  have h : transvectionKer hij ht = transvectionKer hil ht *
      MulAut.conjNormal (SpecialLinearGroup.transvection hlj (1 : A))
        (transvectionKer hil ht)⁻¹ := by
    refine Subtype.ext (SpecialLinearGroup.toGL_injective ?_)
    simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, Subgroup.coe_inv, map_mul, map_inv,
      coe_transvectionKer, toGL_transvection_eq_transvectionUnit]
    rw [← mul_one t, ← commutatorElement_transvectionUnit hil hlj hij, mul_one,
      commutatorElement_def]
    group
  rw [h, map_mul, hκ _ hy, map_inv, mul_inv_cancel]

/-- **Relative elementary matrices are killed.** A homomorphism on `SLι(A, I)` invariant under
conjugation by elementary matrices kills every transvection `eᵢⱼ(t)` of `SLι(A, I)` (so `t ∈ I`),
provided there is a third index `l`. -/
theorem map_eq_one_of_coe_eq_transvection
    {κ : (SpecialLinearGroup.map (n := ι) (Ideal.Quotient.mk I)).ker →* C}
    (hκ : ∀ x : SpecialLinearGroup ι A, SpecialLinearGroup.toGL x ∈ elementarySubgroup ι A →
      ∀ g, κ (MulAut.conjNormal x g) = κ g)
    {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hlj : l ≠ j) {t : A}
    {g : (SpecialLinearGroup.map (n := ι) (Ideal.Quotient.mk I)).ker}
    (hg : (g : SpecialLinearGroup ι A) = SpecialLinearGroup.transvection hij t) : κ g = 1 := by
  have ht : t ∈ I := by
    simpa [hg, SpecialLinearGroup.transvection_coe, Matrix.one_apply_ne hij] using
      apply_mem_of_ne g hij
  rw [show g = transvectionKer hij ht from Subtype.ext hg]
  exact map_transvectionKer_eq_one hκ hij hil hlj ht

/-- Extension by the identity sends a transvection of `SLι(A, I)` to the transvection at the image
indices. -/
private theorem extendSLKer_transvectionKer {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ↪ κ)
    {i j : ι} (hij : i ≠ j) {t : A} (ht : t ∈ I) :
    e.extendSLKer (Ideal.Quotient.mk I) (transvectionKer hij ht) =
      transvectionKer (e.injective.ne hij) ht :=
  Subtype.ext <| by
    rw [Function.Embedding.coe_extendSLKer, coe_transvectionKer, coe_transvectionKer]
    exact Function.Embedding.extendSL_transvection hij t

/-- Extension by the identity preserves having an elementary image in `GL`. -/
private theorem toGL_extendSL_mem {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ↪ κ)
    {x : SpecialLinearGroup ι A} (hx : SpecialLinearGroup.toGL x ∈ elementarySubgroup ι A) :
    SpecialLinearGroup.toGL (e.extendSL A x) ∈ elementarySubgroup κ A := by
  rw [Function.Embedding.toGL_extendSL]
  exact Function.Embedding.map_extendGL_elementarySubgroup_le e A (Subgroup.mem_map_of_mem _ hx)

end Transvection

/-! ### The block computation in `SL₃` -/

section FinThree

/-- The inclusion `Fin 2 ↪ Fin 3` of the first two indices. -/
private abbrev incl : Fin 2 ↪ Fin 3 :=
  Fin.castLEEmb (by decide)

private theorem coe_extendSL_incl (g : SpecialLinearGroup (Fin 2) A) :
    ((incl.extendSL A g : SpecialLinearGroup (Fin 3) A) : Matrix (Fin 3) (Fin 3) A) =
      !![g 0 0, g 0 1, 0; g 1 0, g 1 1, 0; 0, 0, 1] := by
  have h2 : (2 : Fin 3) ∉ Set.range incl := by
    rintro ⟨k, hk⟩
    have := congrArg Fin.val hk
    simp at this
    omega
  ext i j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact Function.Embedding.coe_extendSL_apply_apply g 0 0
    | exact Function.Embedding.coe_extendSL_apply_apply g 0 1
    | exact Function.Embedding.coe_extendSL_apply_apply g 1 0
    | exact Function.Embedding.coe_extendSL_apply_apply g 1 1
    | exact Function.Embedding.coe_extendSL_apply_of_notMem_left g h2 _
    | exact Function.Embedding.coe_extendSL_apply_of_notMem_right g _ h2

/-- The permutation matrix of the cycle `0 ↦ 1 ↦ 2 ↦ 0`. -/
private def cycleSL : SpecialLinearGroup (Fin 3) A :=
  ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], by simp [Matrix.det_fin_three]⟩

/-- The signed permutation matrix `e₁ ↦ e₂ ↦ -e₁`. -/
private def swapSL : SpecialLinearGroup (Fin 3) A :=
  ⟨!![1, 0, 0; 0, 0, -1; 0, 1, 0], by simp [Matrix.det_fin_three]⟩

private theorem coe_cycleSL_inv :
    ((cycleSL⁻¹ : SpecialLinearGroup (Fin 3) A) : Matrix (Fin 3) (Fin 3) A) =
      !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_three]
  simp [cycleSL]

private theorem coe_swapSL_inv :
    ((swapSL⁻¹ : SpecialLinearGroup (Fin 3) A) : Matrix (Fin 3) (Fin 3) A) =
      !![1, 0, 0; 0, 0, 1; 0, -1, 0] := by
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_three]
  simp [swapSL]

/-- The cyclic permutation matrix is the product `n₀₂ n₁₀` of two signed Weyl words. -/
private theorem toGL_cycleSL_mem :
    SpecialLinearGroup.toGL (cycleSL : SpecialLinearGroup (Fin 3) A) ∈
      elementarySubgroup (Fin 3) A := by
  have h : SpecialLinearGroup.toGL (cycleSL : SpecialLinearGroup (Fin 3) A) =
      transvectionWeylElement (show (0 : Fin 3) ≠ 2 by decide) *
        transvectionWeylElement (show (1 : Fin 3) ≠ 0 by decide) := by
    refine Units.ext ?_
    rw [SpecialLinearGroup.coe_GL_coe_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cycleSL, transvectionWeylElement_def, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.transvection, Matrix.single_apply, Matrix.one_apply]
  rw [h]
  exact mul_mem (transvectionWeylElement_mem_elementarySubgroup _)
    (transvectionWeylElement_mem_elementarySubgroup _)

/-- The signed permutation matrix is the signed Weyl word `n₂₁`. -/
private theorem toGL_swapSL_mem :
    SpecialLinearGroup.toGL (swapSL : SpecialLinearGroup (Fin 3) A) ∈
      elementarySubgroup (Fin 3) A := by
  have h : SpecialLinearGroup.toGL (swapSL : SpecialLinearGroup (Fin 3) A) =
      transvectionWeylElement (show (2 : Fin 3) ≠ 1 by decide) := by
    refine Units.ext ?_
    rw [SpecialLinearGroup.coe_GL_coe_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [swapSL, transvectionWeylElement_def, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.transvection, Matrix.single_apply, Matrix.one_apply]
  rw [h]
  exact transvectionWeylElement_mem_elementarySubgroup _

/-- For `α₁ = [[a, b₁], [c₁, d₁]]` and `α₂ = [[a, b₂], [c₂, d₂]]` in `SL₂(A, I)` with the same
upper-left entry, the matrix `[[a, b₁ b₂], [-c₁ c₂, d₂ - c₂ d₁ b₂]]` of `SL₂(A, I)`, whose first row
is `(a, b₁ b₂)`. -/
private def mulSndSL (α₁ α₂ : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (h : (α₁ : SpecialLinearGroup (Fin 2) A) 0 0 = (α₂ : SpecialLinearGroup (Fin 2) A) 0 0) :
    (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
  ⟨⟨!![(α₁ : SpecialLinearGroup (Fin 2) A) 0 0,
      (α₁ : SpecialLinearGroup (Fin 2) A) 0 1 * (α₂ : SpecialLinearGroup (Fin 2) A) 0 1;
      -((α₁ : SpecialLinearGroup (Fin 2) A) 1 0 * (α₂ : SpecialLinearGroup (Fin 2) A) 1 0),
      (α₂ : SpecialLinearGroup (Fin 2) A) 1 1 - (α₂ : SpecialLinearGroup (Fin 2) A) 1 0 *
        (α₁ : SpecialLinearGroup (Fin 2) A) 1 1 * (α₂ : SpecialLinearGroup (Fin 2) A) 0 1], by
    have d₁ := (α₁ : SpecialLinearGroup (Fin 2) A).det_coe
    have d₂ := (α₂ : SpecialLinearGroup (Fin 2) A).det_coe
    rw [Matrix.det_fin_two] at d₁ d₂
    rw [Matrix.det_fin_two_of]
    linear_combination d₂ - (α₂ : SpecialLinearGroup (Fin 2) A) 0 1 *
      (α₂ : SpecialLinearGroup (Fin 2) A) 1 0 * d₁ + (α₂ : SpecialLinearGroup (Fin 2) A) 1 1 * h⟩,
    SpecialLinearGroup.mem_ker_map_quotientMk_iff.2 fun i j ↦ by
      fin_cases i <;> fin_cases j
      · simpa using apply_self_sub_one_mem α₁ 0
      · simpa using I.mul_mem_right _ (apply_mem_of_ne α₁ zero_ne_one)
      · simpa using I.neg_mem (I.mul_mem_right _ (apply_mem_of_ne α₁ one_ne_zero))
      · -- `d₂ - c₂ d₁ b₂ - 1 = (d₂ - 1) - c₂ d₁ b₂`
        simpa [sub_right_comm] using I.sub_mem (apply_self_sub_one_mem α₂ 1)
          (I.mul_mem_right _ (I.mul_mem_right _ (apply_mem_of_ne α₂ one_ne_zero)))⟩

private theorem coe_mulSndSL
    (α₁ α₂ : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (h : (α₁ : SpecialLinearGroup (Fin 2) A) 0 0 = (α₂ : SpecialLinearGroup (Fin 2) A) 0 0) :
    ((mulSndSL α₁ α₂ h : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
      Matrix (Fin 2) (Fin 2) A) =
      !![(α₁ : SpecialLinearGroup (Fin 2) A) 0 0,
        (α₁ : SpecialLinearGroup (Fin 2) A) 0 1 * (α₂ : SpecialLinearGroup (Fin 2) A) 0 1;
        -((α₁ : SpecialLinearGroup (Fin 2) A) 1 0 * (α₂ : SpecialLinearGroup (Fin 2) A) 1 0),
        (α₂ : SpecialLinearGroup (Fin 2) A) 1 1 - (α₂ : SpecialLinearGroup (Fin 2) A) 1 0 *
          (α₁ : SpecialLinearGroup (Fin 2) A) 1 1 * (α₂ : SpecialLinearGroup (Fin 2) A) 0 1] :=
  (rfl)

/-- The block identity behind multiplicativity:
`(α₁ ⊕ 1) · cycle (α₂ ⊕ 1) cycle⁻¹ = e₂₁(c₂) · swap (β ⊕ 1) swap⁻¹ · e₁₀(c₁) e₁₂(d₁ b₂) e₀₁(b₁)`
in `SL₃(A, I)`, for `β = Ideal.mulSndSL α₁ α₂`. -/
private theorem mulSndSL_identity
    (α₁ α₂ : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (h : (α₁ : SpecialLinearGroup (Fin 2) A) 0 0 = (α₂ : SpecialLinearGroup (Fin 2) A) 0 0) :
    incl.extendSLKer (Ideal.Quotient.mk I) α₁ *
        MulAut.conjNormal cycleSL (incl.extendSLKer (Ideal.Quotient.mk I) α₂) =
      transvectionKer (show (2 : Fin 3) ≠ 1 by decide) (apply_mem_of_ne α₂ one_ne_zero) *
        MulAut.conjNormal swapSL (incl.extendSLKer (Ideal.Quotient.mk I) (mulSndSL α₁ α₂ h)) *
        transvectionKer (show (1 : Fin 3) ≠ 0 by decide) (apply_mem_of_ne α₁ one_ne_zero) *
        transvectionKer (show (1 : Fin 3) ≠ 2 by decide)
          (I.mul_mem_left ((α₁ : SpecialLinearGroup (Fin 2) A) 1 1)
            (apply_mem_of_ne α₂ zero_ne_one)) *
        transvectionKer (show (0 : Fin 3) ≠ 1 by decide) (apply_mem_of_ne α₁ zero_ne_one) := by
  have d₁ := (α₁ : SpecialLinearGroup (Fin 2) A).det_coe
  rw [Matrix.det_fin_two] at d₁
  refine Subtype.ext (Subtype.ext ?_)
  simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, SpecialLinearGroup.coe_mul,
    Function.Embedding.coe_extendSLKer, coe_extendSL_incl, coe_cycleSL_inv,
    coe_swapSL_inv, coe_transvectionKer, SpecialLinearGroup.transvection_coe, coe_mulSndSL]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycleSL, swapSL, h, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply,
      Matrix.one_apply] <;>
    grind

end FinThree

/-! ### The first-row symbol of a homomorphism on `SLₙ(A, I)` -/

section Symbol

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- An embedding of `Fin 2` into an index type with at least three elements extends to an
embedding of `Fin 3`. -/
private theorem exists_trans_eq (hn : 3 ≤ Fintype.card n) (e : Fin 2 ↪ n) :
    ∃ f : Fin 3 ↪ n, incl.trans f = e := by
  obtain ⟨l, hl⟩ : ∃ l, l ∉ Set.range e := by
    by_contra! h
    have := Fintype.card_le_of_surjective e h
    simp only [Fintype.card_fin] at this
    omega
  simp only [Set.mem_range, not_exists] at hl
  refine ⟨⟨![e 0, e 1, l], fun i j hij ↦ ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [e.injective.eq_iff, eq_comm (a := l)]
  · ext i
    fin_cases i <;> rfl

variable (I) in
/-- **The first-row symbol of a homomorphism on `SLₙ(A, I)`.** For an embedding `e : Fin 2 ↪ n`
and a homomorphism `κ : SLₙ(A, I) →* C`, the value at `(a, b) ∈ W(A, I)` is `κ` of the extension
by the identity along `e` of the Bézout completion `Ideal.MennickePair.toSL` of `(a, b)` in
`SL₂(A, I)`. When `n` has at least three elements and `κ` is invariant under conjugation by
elementary matrices, any other completion gives the same value (`Ideal.mennickeSymbolOfSL_ofSL`)
and this is a Mennicke symbol (`Ideal.isMennickeSymbol_mennickeSymbolOfSL`). -/
noncomputable def mennickeSymbolOfSL (e : Fin 2 ↪ n)
    (κ : (SpecialLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker →* C)
    (p : MennickePair I) : C :=
  κ (e.extendSLKer (Ideal.Quotient.mk I) p.toSL)

theorem mennickeSymbolOfSL_def (e : Fin 2 ↪ n)
    (κ : (SpecialLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker →* C) (p : MennickePair I) :
    I.mennickeSymbolOfSL e κ p = κ (e.extendSLKer (Ideal.Quotient.mk I) p.toSL) :=
  (rfl)

variable {e : Fin 2 ↪ n} {κ : (SpecialLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker →* C}

/-- **Independence of the completion.** If `n` has at least three elements and `κ` is invariant
under conjugation by elementary matrices, the first-row symbol of `κ` takes the value `κ (g ⊕ 1)`
on the first row of every `g ∈ SL₂(A, I)`. -/
theorem mennickeSymbolOfSL_ofSL (hn : 3 ≤ Fintype.card n)
    (hκ : ∀ x : SpecialLinearGroup n A, SpecialLinearGroup.toGL x ∈ elementarySubgroup n A →
      ∀ g, κ (MulAut.conjNormal x g) = κ g)
    (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    I.mennickeSymbolOfSL e κ (MennickePair.ofSL g) =
      κ (e.extendSLKer (Ideal.Quotient.mk I) g) := by
  obtain ⟨f, rfl⟩ := exists_trans_eq hn e
  -- `g = τ c` for the chosen completion `c` and a lower transvection `τ` at level `I`
  obtain ⟨t, ht, hτ⟩ := MennickePair.mem_stabilizerSL_iff.1
    (MennickePair.ofSL_eq_ofSL_iff.1 (MennickePair.ofSL_toSL (MennickePair.ofSL g)))
  have hτ' : g * (MennickePair.ofSL g).toSL⁻¹ = transvectionKer one_ne_zero ht := Subtype.ext hτ
  have hg : g = transvectionKer one_ne_zero ht * (MennickePair.ofSL g).toSL := by
    rw [← hτ', inv_mul_cancel_right]
  rw [mennickeSymbolOfSL_def]
  conv_rhs => rw [hg]
  rw [map_mul, map_mul, extendSLKer_transvectionKer, map_transvectionKer_eq_one hκ (l := f 2),
    one_mul]
  exacts [f.injective.ne (show (1 : Fin 3) ≠ 2 by decide),
    f.injective.ne (show (2 : Fin 3) ≠ 0 by decide)]

/-- **Uniqueness of the first-row symbol.** A function on `W(A, I)` taking the value `κ (g ⊕ 1)`
on the first row of every `g ∈ SL₂(A, I)` is the first-row symbol of `κ`. -/
theorem eq_mennickeSymbolOfSL {s : MennickePair I → C}
    (hs : ∀ g, s (MennickePair.ofSL g) = κ (e.extendSLKer (Ideal.Quotient.mk I) g)) :
    s = I.mennickeSymbolOfSL e κ :=
  funext fun p ↦ by rw [← MennickePair.ofSL_toSL p, hs, MennickePair.ofSL_toSL, mennickeSymbolOfSL]

/-- The first Mennicke move: `(a, b + t a)` with `t ∈ I` is the first row of `g e₀₁(t)`. -/
private theorem mennickeSymbolOfSL_shiftSnd (hn : 3 ≤ Fintype.card n)
    (hκ : ∀ x : SpecialLinearGroup n A, SpecialLinearGroup.toGL x ∈ elementarySubgroup n A →
      ∀ g, κ (MulAut.conjNormal x g) = κ g)
    (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) (t : A) (ht : t ∈ I) :
    I.mennickeSymbolOfSL e κ ((MennickePair.ofSL g).shiftSnd t ht) =
      I.mennickeSymbolOfSL e κ (MennickePair.ofSL g) := by
  obtain ⟨f, rfl⟩ := exists_trans_eq hn e
  have hrow : MennickePair.ofSL (g * transvectionKer zero_ne_one ht) =
      (MennickePair.ofSL g).shiftSnd t ht := by
    ext <;> simp [coe_transvectionKer, SpecialLinearGroup.transvection_coe, Matrix.mul_apply,
      Fin.sum_univ_two, add_comm, mul_comm]
  rw [← hrow, mennickeSymbolOfSL_ofSL hn hκ, mennickeSymbolOfSL_ofSL hn hκ, map_mul, map_mul,
    extendSLKer_transvectionKer, map_transvectionKer_eq_one hκ (l := f 2), mul_one]
  exacts [f.injective.ne (show (0 : Fin 3) ≠ 2 by decide),
    f.injective.ne (show (2 : Fin 3) ≠ 1 by decide)]

/-- The second Mennicke move: `(a + t b, b)` is the first row of `e₁₀(-t) g e₁₀(-t)⁻¹`. -/
private theorem mennickeSymbolOfSL_shiftFst (hn : 3 ≤ Fintype.card n)
    (hκ : ∀ x : SpecialLinearGroup n A, SpecialLinearGroup.toGL x ∈ elementarySubgroup n A →
      ∀ g, κ (MulAut.conjNormal x g) = κ g)
    (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) (t : A) :
    I.mennickeSymbolOfSL e κ ((MennickePair.ofSL g).shiftFst t) =
      I.mennickeSymbolOfSL e κ (MennickePair.ofSL g) := by
  have hL : SpecialLinearGroup.toGL (SpecialLinearGroup.transvection
      (one_ne_zero : (1 : Fin 2) ≠ 0) (-t)) ∈ elementarySubgroup (Fin 2) A := by
    rw [toGL_transvection_eq_transvectionUnit]
    exact transvectionUnit_mem_elementarySubgroup _ _
  have hrow : MennickePair.ofSL (MulAut.conjNormal (SpecialLinearGroup.transvection
      (one_ne_zero : (1 : Fin 2) ≠ 0) (-t)) g) = (MennickePair.ofSL g).shiftFst t := by
    ext <;> simp [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  rw [← hrow, mennickeSymbolOfSL_ofSL hn hκ, mennickeSymbolOfSL_ofSL hn hκ,
    Function.Embedding.extendSLKer_conjNormal, hκ _ (toGL_extendSL_mem _ hL)]

/-- Multiplicativity in the second entry, from the block identity `Ideal.mulSndSL_identity`. -/
private theorem mennickeSymbolOfSL_mulSnd (hn : 3 ≤ Fintype.card n)
    (hκ : ∀ x : SpecialLinearGroup n A, SpecialLinearGroup.toGL x ∈ elementarySubgroup n A →
      ∀ g, κ (MulAut.conjNormal x g) = κ g)
    (g₁ g₂ : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (h : (MennickePair.ofSL g₁).fst = (MennickePair.ofSL g₂).fst) :
    I.mennickeSymbolOfSL e κ ((MennickePair.ofSL g₁).mulSnd (MennickePair.ofSL g₂) h) =
      I.mennickeSymbolOfSL e κ (MennickePair.ofSL g₁) *
        I.mennickeSymbolOfSL e κ (MennickePair.ofSL g₂) := by
  obtain ⟨f, rfl⟩ := exists_trans_eq hn e
  have h' : (g₁ : SpecialLinearGroup (Fin 2) A) 0 0 = (g₂ : SpecialLinearGroup (Fin 2) A) 0 0 := by
    simpa using h
  have hrow : MennickePair.ofSL (mulSndSL g₁ g₂ h') =
      (MennickePair.ofSL g₁).mulSnd (MennickePair.ofSL g₂) h := by
    ext <;> simp [coe_mulSndSL]
  have key := congrArg (κ ∘ f.extendSLKer (Ideal.Quotient.mk I)) (mulSndSL_identity g₁ g₂ h')
  simp only [Function.comp_apply, map_mul, Function.Embedding.extendSLKer_conjNormal,
    hκ _ (toGL_extendSL_mem f toGL_cycleSL_mem), hκ _ (toGL_extendSL_mem f toGL_swapSL_mem),
    extendSLKer_transvectionKer,
    map_transvectionKer_eq_one hκ _ (f.injective.ne (show (2 : Fin 3) ≠ 0 by decide))
      (f.injective.ne (show (0 : Fin 3) ≠ 1 by decide)),
    map_transvectionKer_eq_one hκ _ (f.injective.ne (show (1 : Fin 3) ≠ 2 by decide))
      (f.injective.ne (show (2 : Fin 3) ≠ 0 by decide)),
    map_transvectionKer_eq_one hκ _ (f.injective.ne (show (1 : Fin 3) ≠ 0 by decide))
      (f.injective.ne (show (0 : Fin 3) ≠ 2 by decide)),
    map_transvectionKer_eq_one hκ _ (f.injective.ne (show (0 : Fin 3) ≠ 2 by decide))
      (f.injective.ne (show (2 : Fin 3) ≠ 1 by decide)),
    one_mul, mul_one, Function.Embedding.extendSLKer_extendSLKer] at key
  rw [← hrow, mennickeSymbolOfSL_ofSL hn hκ, mennickeSymbolOfSL_ofSL hn hκ,
    mennickeSymbolOfSL_ofSL hn hκ, key]

/-- **The first-row symbol is a Mennicke symbol** (Bass–Milnor–Serre, Theorem 5.4). If `n` has at
least three elements and `κ : SLₙ(A, I) →* C` is invariant under conjugation by elementary matrices,
then `(a, b) ↦ κ (g ⊕ 1)`, for `g ∈ SL₂(A, I)` with first row `(a, b)`, is a Mennicke symbol on
`W(A, I)`. -/
theorem isMennickeSymbol_mennickeSymbolOfSL (hn : 3 ≤ Fintype.card n)
    (hκ : ∀ x : SpecialLinearGroup n A, SpecialLinearGroup.toGL x ∈ elementarySubgroup n A →
      ∀ g, κ (MulAut.conjNormal x g) = κ g) :
    IsMennickeSymbol (I.mennickeSymbolOfSL e κ) where
  map_shiftSnd p t ht := by
    obtain ⟨g, rfl⟩ := MennickePair.ofSL_surjective p
    exact mennickeSymbolOfSL_shiftSnd hn hκ g t ht
  map_shiftFst p t := by
    obtain ⟨g, rfl⟩ := MennickePair.ofSL_surjective p
    exact mennickeSymbolOfSL_shiftFst hn hκ g t
  map_mulSnd p q h := by
    obtain ⟨g₁, rfl⟩ := MennickePair.ofSL_surjective p
    obtain ⟨g₂, rfl⟩ := MennickePair.ofSL_surjective q
    exact mennickeSymbolOfSL_mulSnd hn hκ g₁ g₂ h

end Symbol

end Ideal
