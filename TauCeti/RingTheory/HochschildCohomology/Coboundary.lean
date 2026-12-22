/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.BilinearMap
public import TauCeti.LinearAlgebra.Graded.Insertion
public import TauCeti.LinearAlgebra.Multilinear.Curry
public import TauCeti.RingTheory.CyclicCohomology.Cochain
public import TauCeti.RingTheory.Derivation.Bimodule
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.AlternatingSum
import Mathlib.Tactic.FinCases
import TauCeti.Data.Fin.SuccAbove
import TauCeti.Data.Fin.Tuple.Basic

/-!
# The Hochschild coboundary with coefficients in a bimodule

Let `A` be an algebra over a commutative semiring `R` and `M` an `A`-bimodule, written as a left
`A`-module and a left `Aᵐᵒᵖ`-module whose actions commute, the right action of `x` being
`op x • m`. A Hochschild `n`-cochain of `A` with coefficients in `M` is an `R`-multilinear map
`ψ : Aⁿ → M`; the `0`-cochains are the constant maps, i.e. the elements of `M`. This file
constructs the Hochschild coboundary `δ : Cⁿ(A, M) → Cⁿ⁺¹(A, M)`,

`(δψ)(a₀, …, aₙ) = a₀ ψ(a₁, …, aₙ) + ∑_{j < n} (-1)ʲ⁺¹ ψ(a₀, …, aⱼaⱼ₊₁, …, aₙ)`
`  + (-1)ⁿ⁺¹ ψ(a₀, …, aₙ₋₁) aₙ`,

as the alternating sum of its cofaces `∂ᵢ`, proves the cosimplicial identities between the
cofaces, and deduces `δ ∘ δ = 0`. The degree-zero cocycles are the central elements of `M`, the
coboundary of `m : M` is the inner derivation `a ↦ a m - m a`, and the degree-one cocycles are the
derivations `A → M`. The codegeneracies `σⱼ : Cⁿ⁺¹(A, M) → Cⁿ(A, M)`, which insert the unit as the
argument at position `j`, satisfy the remaining cosimplicial identities.

The degree of a cochain here is its number of arguments. The scalar cochains of
`TauCeti.RingTheory.CyclicCohomology.Cochain`, whose coboundary `b` closes with the cyclic face
`(aₙ₊₁ a₀, a₁, …, aₙ)`, are instead indexed by one less than their number of arguments; they are
the cochains with coefficients in the dual bimodule, see
`TauCeti.RingTheory.HochschildCohomology.Dual`.

## Main definitions

* `TauCeti.hochschildBimoduleCofaceFun`: the coface formulas on plain functions of tuples, for any
  left and right actions of `A`.
* `TauCeti.hochschildBimoduleCoface`: the cofaces `∂ᵢ`.
* `TauCeti.hochschildBimoduleCoboundary`: the Hochschild coboundary `δ = ∑ᵢ (-1)ⁱ ∂ᵢ`.
* `TauCeti.hochschildBimoduleCodegeneracy`: the codegeneracies `σⱼ`, inserting the unit as an
  argument.

## Main results

* `TauCeti.hochschildBimoduleCofaceFun_hochschildBimoduleCofaceFun`: the cosimplicial identities
  for the coface formulas, from the associativity and commutation laws of the actions; they give
  both the algebraic cosimplicial identities here and the bounded ones of
  `ContinuousLinearMap.hochschildBimoduleCoface_hochschildBimoduleCoface`.
* `TauCeti.hochschildBimoduleCofaceFun_castSucc_insertNth_succ`,
  `TauCeti.hochschildBimoduleCofaceFun_succ_insertNth_castSucc`,
  `TauCeti.hochschildBimoduleCofaceFun_castSucc_of_apply_eq_one` and
  `TauCeti.hochschildBimoduleCofaceFun_succ_of_apply_eq_one`: the coface formulas commute with
  inserting an entry away from the entries they act on, and on a tuple with a unit entry the two
  cofaces next to it remove that entry. These are the identities between cofaces and
  codegeneracies, and transposed, between faces and degeneracies of the Hochschild chains of
  `TauCeti.RingTheory.HochschildHomology.Basic`.
* `TauCeti.comp_hochschildBimoduleCofaceFun`: the coface formulas commute with maps intertwining
  the actions.
* `TauCeti.hochschildBimoduleCoface_hochschildBimoduleCoface`: the cosimplicial identities
  `∂_{j+1} ∘ ∂ᵢ = ∂ᵢ ∘ ∂_j` for `i ≤ j`.
* `TauCeti.hochschildBimoduleCodegeneracy_comp_hochschildBimoduleCodegeneracy` and the four
  lemmas `TauCeti.hochschildBimoduleCodegeneracy_comp_hochschildBimoduleCoface_*`: the
  cosimplicial identities involving the codegeneracies. With the identities between cofaces they
  make the cochains a cosimplicial module, `TauCeti.hochschildBimoduleCosimplicial`.
* `TauCeti.hochschildBimoduleCoface_castSucc_apply_eq_succ_apply_of_apply_eq_one`: on a tuple
  with `aⱼ = 1`, the cofaces `∂ⱼ` and `∂ⱼ₊₁` agree.
* `TauCeti.hochschildBimoduleCoboundary_hochschildBimoduleCoboundary`: `δ (δ ψ) = 0`.
* `TauCeti.hochschildBimoduleCoboundary_apply_eq_add_sum_add`: the explicit formula for `δ`,
  `TauCeti.hochschildBimoduleCoboundary_apply_seq` on an initial segment of a sequence, and
  `TauCeti.hochschildBimoduleCoboundary_three_apply` in degree three.
* `TauCeti.hochschildBimoduleCoboundary_constOfIsEmpty_eq_zero_iff`: the degree-zero cocycles
  are the central elements.
* `TauCeti.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff`: the degree-one cocycles
  are the derivations.
* `TauCeti.BimoduleDerivation.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero`: a
  `TauCeti.BimoduleDerivation` is a degree-one cocycle.
* `TauCeti.hochschildBimoduleCoboundary_two_apply`: the explicit formula for `δ` in degree two.
* `TauCeti.hochschildBimoduleCoboundary_eq_zero_of_update_mul`: with coefficients in a symmetric
  bimodule, a cochain satisfying the Leibniz rule in each argument is a cocycle.

## References

* G. Hochschild, *On the cohomology groups of an associative algebra*, Ann. of Math. 46 (1945).
* J.-L. Loday, *Cyclic Homology*, §1.5.
-/

public section

open MulOpposite

namespace TauCeti

section Tuple

variable {A M : Type*} [Semigroup A] {n : ℕ}

/-- The `i`-th Hochschild coface of a function `f` of `n` entries of `A`, valued in a type `M` with
a left action `l` and a right action `r` of `A`: the zeroth coface is `l (a 0) (f (a₁, …, aₙ))`,
the last coface is `r aₙ (f (a₀, …, aₙ₋₁))`, and the others multiply two adjacent entries. This
is the formula shared by `TauCeti.hochschildBimoduleCoface` and its bounded analogue
`ContinuousLinearMap.hochschildBimoduleCoface`; it needs no linear structure on `M`. -/
def hochschildBimoduleCofaceFun (l r : A → M → M) (f : (Fin n → A) → M) (i : Fin (n + 2))
    (a : Fin (n + 1) → A) : M :=
  Fin.cases (l (a 0) (f (Fin.tail a)))
    (Fin.lastCases (r (a (Fin.last n)) (f (Fin.init a)))
      fun j ↦ f (Fin.contractNth j.castSucc (· * ·) a)) i

variable (l r : A → M → M) (f : (Fin n → A) → M) (a : Fin (n + 1) → A)

/-- The zeroth coface acts by the first entry on the left. -/
@[simp]
theorem hochschildBimoduleCofaceFun_zero :
    hochschildBimoduleCofaceFun l r f 0 a = l (a 0) (f (Fin.tail a)) := by
  simp [hochschildBimoduleCofaceFun]

/-- The last coface acts by the last entry on the right. -/
@[simp]
theorem hochschildBimoduleCofaceFun_last :
    hochschildBimoduleCofaceFun l r f (Fin.last (n + 1)) a =
      r (a (Fin.last n)) (f (Fin.init a)) := by
  rw [hochschildBimoduleCofaceFun, ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]

/-- The inner cofaces multiply two adjacent entries. -/
@[simp]
theorem hochschildBimoduleCofaceFun_castSucc_succ (j : Fin n) :
    hochschildBimoduleCofaceFun l r f j.castSucc.succ a =
      f (Fin.contractNth j.castSucc (· * ·) a) := by
  rw [hochschildBimoduleCofaceFun, Fin.cases_succ, Fin.lastCases_castSucc]

/-- The inner cofaces multiply two adjacent entries, with the index written as `j.succ.castSucc`
rather than `j.castSucc.succ`. -/
theorem hochschildBimoduleCofaceFun_succ_castSucc (j : Fin n) :
    hochschildBimoduleCofaceFun l r f j.succ.castSucc a =
      f (Fin.contractNth j.castSucc (· * ·) a) := by
  rw [← Fin.succ_castSucc, hochschildBimoduleCofaceFun_castSucc_succ]

variable {l r} in
/-- The cosimplicial identity of `hochschildBimoduleCofaceFun_hochschildBimoduleCofaceFun` for
`i = 0`, which only needs `l (a * b) = l a ∘ l b` and `l a ∘ r b = r b ∘ l a`. -/
private theorem cofaceFun_cofaceFun_zero
    (hl : ∀ a b x, l (a * b) x = l a (l b x)) (hlr : ∀ a b x, l a (r b x) = r b (l a x))
    (j : Fin (n + 2)) :
    hochschildBimoduleCofaceFun l r (hochschildBimoduleCofaceFun l r f 0) j.succ =
      hochschildBimoduleCofaceFun l r (hochschildBimoduleCofaceFun l r f j)
        (0 : Fin (n + 2)).castSucc := by
  funext a
  induction j using Fin.cases with
  | zero =>
    -- `l (a₀ a₁) (f (a₂, …)) = l a₀ (l a₁ (f (a₂, …)))`
    rw [← Fin.castSucc_zero (n := n + 1), hochschildBimoduleCofaceFun_castSucc_succ]
    simp only [Fin.castSucc_zero, hochschildBimoduleCofaceFun_zero]
    rw [← Fin.cons_self_tail a, Fin.contractNth_zero_cons]
    simp only [Fin.cons_zero, Fin.tail_cons, hl]
  | succ j =>
    induction j using Fin.lastCases with
    | last =>
      -- the left and right actions commute
      simp only [Fin.succ_last, hochschildBimoduleCofaceFun_last,
        Fin.castSucc_zero, hochschildBimoduleCofaceFun_zero]
      rw [Fin.tail_init_eq_init_tail]
      exact (hlr _ _ _).symm
    | cast j =>
      -- an inner contraction commutes with dropping the first entry
      rw [Fin.succ_castSucc, hochschildBimoduleCofaceFun_castSucc_succ]
      simp only [Fin.castSucc_zero, hochschildBimoduleCofaceFun_zero,
        hochschildBimoduleCofaceFun_succ_castSucc]
      rw [Fin.contractNth_apply_of_lt _ _ _ _ (Nat.succ_pos _), Fin.castSucc_zero,
        ← Fin.succ_castSucc, Fin.tail_contractNth_succ]

variable {l r} in
/-- The cosimplicial identity `∂_{j+1} ∘ ∂ᵢ = ∂ᵢ ∘ ∂_j` for `i ≤ j` between the coface formulas,
for actions `l` and `r` satisfying `l (a * b) = l a ∘ l b`, `r (a * b) = r b ∘ r a` and
`l a ∘ r b = r b ∘ l a`. -/
theorem hochschildBimoduleCofaceFun_hochschildBimoduleCofaceFun
    (hl : ∀ a b x, l (a * b) x = l a (l b x)) (hr : ∀ a b x, r (a * b) x = r b (r a x))
    (hlr : ∀ a b x, l a (r b x) = r b (l a x)) {i j : Fin (n + 2)} (hij : i ≤ j) :
    hochschildBimoduleCofaceFun l r (hochschildBimoduleCofaceFun l r f i) j.succ =
      hochschildBimoduleCofaceFun l r (hochschildBimoduleCofaceFun l r f j) i.castSucc := by
  -- Each of `i` and `j` is the left coface `0`, an inner coface `k.castSucc.succ` or the right
  -- coface `Fin.last`; the six cases with `i ≤ j` reduce to identities between tuples, after
  -- rewriting each inner index into the shape `k.castSucc.succ` of
  -- `hochschildBimoduleCofaceFun_castSucc_succ`.
  funext a
  induction i using Fin.cases with
  | zero => exact congrFun (cofaceFun_cofaceFun_zero f hl hlr j) a
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      -- `r (aₙ aₙ₊₁) (f (…)) = r aₙ₊₁ (r aₙ (f (…)))`
      rw [Fin.succ_last] at hij ⊢
      obtain rfl : j = Fin.last (n + 1) := le_antisymm (Fin.le_last _) hij
      rw [Fin.succ_last, show (Fin.last (n + 1)).castSucc = (Fin.last n).castSucc.succ by
        rw [Fin.succ_castSucc, Fin.succ_last], hochschildBimoduleCofaceFun_castSucc_succ]
      simp only [hochschildBimoduleCofaceFun_last]
      rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.init_contractNth_castSucc_last, hr,
        Fin.succ_last, Fin.init_def]
    | cast i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (not_le.2 (Fin.succ_pos _))
      | succ j =>
        induction j using Fin.lastCases with
        | last =>
          -- an inner contraction commutes with dropping the last entry
          rw [Fin.succ_last, Fin.succ_last, hochschildBimoduleCofaceFun_succ_castSucc]
          simp only [hochschildBimoduleCofaceFun_last,
            hochschildBimoduleCofaceFun_castSucc_succ]
          rw [Fin.contractNth_apply_of_gt _ _ _ _ i.isLt, Fin.init_contractNth_castSucc,
            Fin.succ_last]
        | cast j =>
          -- two inner contractions: the simplicial identity of `hochschildFace`
          rw [Fin.succ_castSucc j]
          simp only [hochschildBimoduleCofaceFun_castSucc_succ,
            hochschildBimoduleCofaceFun_succ_castSucc]
          cases n with
          | zero => exact i.elim0
          | succ n =>
            have h := hochschildFace_hochschildFace (i := i.castSucc) (j := j.castSucc)
              (by simpa using hij) a
            simp only [Fin.succ_castSucc, hochschildFace_castSucc] at h
            rw [h]

/-- Composing with a map that intertwines the actions commutes with the coface formulas. -/
theorem comp_hochschildBimoduleCofaceFun {N : Type*} {l r : A → M → M} {l' r' : A → N → N}
    (φ : M → N) (hl : ∀ a x, φ (l a x) = l' a (φ x)) (hr : ∀ a x, φ (r a x) = r' a (φ x))
    (f : (Fin n → A) → M) (i : Fin (n + 2)) :
    φ ∘ hochschildBimoduleCofaceFun l r f i = hochschildBimoduleCofaceFun l' r' (φ ∘ f) i := by
  funext a
  induction i using Fin.cases with
  | zero => simp [hl]
  | succ i =>
    induction i using Fin.lastCases with
    | last => simp [Fin.succ_last, hr]
    | cast j => simp

variable {l r} in
/-- Inserting an entry after the entries that the coface `∂ᵢ` acts on commutes with `∂ᵢ`. This is
the identity `σ_{j+1} ∘ ∂ᵢ = ∂ᵢ ∘ σ_j` for `i ≤ j` between cofaces and codegeneracies, the
codegeneracy `σ_j` precomposing with the insertion of `x` at position `j`. -/
theorem hochschildBimoduleCofaceFun_castSucc_insertNth_succ (f : (Fin (n + 1) → A) → M) (x : A)
    {i : Fin (n + 2)} {j : Fin (n + 1)} (hij : i ≤ j.castSucc) (a : Fin (n + 1) → A) :
    hochschildBimoduleCofaceFun l r f i.castSucc (j.succ.insertNth x a) =
      hochschildBimoduleCofaceFun l r (fun b ↦ f (j.insertNth x b)) i a := by
  induction i using Fin.cases with
  | zero =>
    simp only [Fin.castSucc_zero, hochschildBimoduleCofaceFun_zero,
      Fin.insertNth_apply_zero_of_ne_zero (Fin.succ_ne_zero j), Fin.tail_insertNth_succ]
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      exact absurd hij (not_le.2 (by rw [Fin.succ_last]; exact Fin.castSucc_lt_last j))
    | cast k =>
      rw [← Fin.succ_castSucc, hochschildBimoduleCofaceFun_castSucc_succ,
        hochschildBimoduleCofaceFun_castSucc_succ,
        Fin.contractNth_castSucc_castSucc_insertNth_succ _ (Fin.lt_def.2 (by
          simpa [Fin.le_def, Nat.succ_le_iff] using hij))]

variable {l r} in
/-- Inserting an entry before the entries that the coface `∂ᵢ` acts on commutes with `∂ᵢ`, up to
the shift of `i`. This is the identity `σ_j ∘ ∂ᵢ₊₁ = ∂ᵢ ∘ σ_j` for `j < i` between cofaces and
codegeneracies, the codegeneracy `σ_j` precomposing with the insertion of `x` at position `j`. -/
theorem hochschildBimoduleCofaceFun_succ_insertNth_castSucc (f : (Fin (n + 1) → A) → M) (x : A)
    {i : Fin (n + 2)} {j : Fin (n + 1)} (hji : j.castSucc < i) (a : Fin (n + 1) → A) :
    hochschildBimoduleCofaceFun l r f i.succ (j.castSucc.insertNth x a) =
      hochschildBimoduleCofaceFun l r (fun b ↦ f (j.insertNth x b)) i a := by
  induction i using Fin.cases with
  | zero => exact absurd hji (Fin.not_lt_zero _)
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.succ_last, hochschildBimoduleCofaceFun_last,
        Fin.insertNth_apply_last_of_ne_last (Fin.castSucc_lt_last j).ne,
        Fin.init_insertNth_castSucc]
    | cast k =>
      rw [hochschildBimoduleCofaceFun_castSucc_succ, Fin.succ_castSucc,
        hochschildBimoduleCofaceFun_castSucc_succ,
        Fin.contractNth_succ_castSucc_insertNth_castSucc _ (Fin.le_def.2 (by
          simpa [Fin.lt_def, Nat.lt_succ_iff] using hji))]

end Tuple

section TupleUnit

variable {A M : Type*} [Monoid A] {n : ℕ} {l r : A → M → M} (f : (Fin n → A) → M)

/-- If the left action of `1` is trivial, then on a tuple with `aⱼ = 1` the coface `∂ⱼ` evaluates
`f` on the tuple with `aⱼ` removed. -/
theorem hochschildBimoduleCofaceFun_castSucc_of_apply_eq_one (hl : ∀ x, l 1 x = x)
    {a : Fin (n + 1) → A} {j : Fin (n + 1)} (hj : a j = 1) :
    hochschildBimoduleCofaceFun l r f j.castSucc a = f (Fin.removeNth j a) := by
  induction j using Fin.cases with
  | zero => rw [Fin.castSucc_zero, hochschildBimoduleCofaceFun_zero, hj, hl, Fin.removeNth_zero]
  | succ k =>
    cases n with
    | zero => exact k.elim0
    | succ n =>
      rw [← Fin.succ_castSucc, hochschildBimoduleCofaceFun_castSucc_succ,
        Fin.contractNth_castSucc_eq_removeNth_succ_of_apply_succ_eq_one hj]

/-- If the right action of `1` is trivial, then on a tuple with `aⱼ = 1` the coface `∂ⱼ₊₁`
evaluates `f` on the tuple with `aⱼ` removed. -/
theorem hochschildBimoduleCofaceFun_succ_of_apply_eq_one (hr : ∀ x, r 1 x = x)
    {a : Fin (n + 1) → A} {j : Fin (n + 1)} (hj : a j = 1) :
    hochschildBimoduleCofaceFun l r f j.succ a = f (Fin.removeNth j a) := by
  induction j using Fin.lastCases with
  | last => rw [Fin.succ_last, hochschildBimoduleCofaceFun_last, hj, hr, Fin.removeNth_last]
  | cast k =>
    cases n with
    | zero => exact k.elim0
    | succ n =>
      rw [hochschildBimoduleCofaceFun_castSucc_succ,
        Fin.contractNth_castSucc_eq_removeNth_castSucc_of_apply_castSucc_eq_one hj]

end TupleUnit

section Coface

variable (R A M : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  {n : ℕ}

/-- The zeroth coface `(∂₀ψ)(a₀, …, aₙ) = a₀ • ψ(a₁, …, aₙ)`. -/
private def leftCoface :
    ((Fin n → A) →ₘₗ[R] M) →ₗ[R] ((Fin (n + 1) → A) →ₘₗ[R] M) :=
  (multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M).symm.toLinearMap ∘ₗ
    LinearMap.compMultilinearMapₗ R (Algebra.lsmul R R M).toLinearMap.flip

/-- The last coface `(∂ₙ₊₁ψ)(a₀, …, aₙ) = ψ(a₀, …, aₙ₋₁) • aₙ`. -/
private def rightCoface :
    ((Fin n → A) →ₘₗ[R] M) →ₗ[R] ((Fin (n + 1) → A) →ₘₗ[R] M) :=
  (multilinearCurryRightEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M).symm.toLinearMap ∘ₗ
    LinearMap.compMultilinearMapₗ R
      ((Algebra.lsmul R R M).toLinearMap ∘ₗ (MulOpposite.opLinearEquiv R).toLinearMap).flip

/-- The inner cofaces, precomposition with the multiplication of two adjacent entries. -/
private def innerCoface : ∀ {n : ℕ}, Fin n →
    ((Fin n → A) →ₘₗ[R] M) →ₗ[R] ((Fin (n + 1) → A) →ₘₗ[R] M)
  | 0, j => j.elim0
  | _ + 1, j => hochschildCoface R A M j.castSucc

/-- The `i`-th coface of a cochain with coefficients in a bimodule, sending a multilinear map
`ψ` in `n` arguments to a multilinear map in `n + 1` arguments: the zeroth coface multiplies by
the first entry on the left, the last coface multiplies by the last entry on the right, and the
others multiply two adjacent entries. -/
def hochschildBimoduleCoface (i : Fin (n + 2)) :
    ((Fin n → A) →ₘₗ[R] M) →ₗ[R] ((Fin (n + 1) → A) →ₘₗ[R] M) :=
  Fin.cases (leftCoface R A M) (Fin.lastCases (rightCoface R A M) (innerCoface R A M)) i

variable {R A M}

/-- The zeroth coface multiplies by the first entry on the left. -/
@[simp]
theorem hochschildBimoduleCoface_zero_apply (ψ : ((Fin n → A) →ₘₗ[R] M))
    (a : Fin (n + 1) → A) :
    hochschildBimoduleCoface R A M 0 ψ a = a 0 • ψ (Fin.tail a) := by
  simp [hochschildBimoduleCoface, leftCoface]

/-- The last coface multiplies by the last entry on the right. -/
@[simp]
theorem hochschildBimoduleCoface_last_apply (ψ : ((Fin n → A) →ₘₗ[R] M))
    (a : Fin (n + 1) → A) :
    hochschildBimoduleCoface R A M (Fin.last (n + 1)) ψ a =
      op (a (Fin.last n)) • ψ (Fin.init a) := by
  rw [hochschildBimoduleCoface, ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]
  simp [rightCoface, multilinearCurryRightEquiv]

/-- The inner cofaces multiply two adjacent entries. -/
@[simp]
theorem hochschildBimoduleCoface_castSucc_succ_apply (j : Fin n)
    (ψ : ((Fin n → A) →ₘₗ[R] M)) (a : Fin (n + 1) → A) :
    hochschildBimoduleCoface R A M j.castSucc.succ ψ a =
      ψ (Fin.contractNth j.castSucc (· * ·) a) := by
  cases n with
  | zero => exact j.elim0
  | succ n => simp [hochschildBimoduleCoface, innerCoface]

/-- The inner cofaces multiply two adjacent entries, with the index written as `j.succ.castSucc`
rather than `j.castSucc.succ`. -/
theorem hochschildBimoduleCoface_succ_castSucc_apply (j : Fin n)
    (ψ : ((Fin n → A) →ₘₗ[R] M)) (a : Fin (n + 1) → A) :
    hochschildBimoduleCoface R A M j.succ.castSucc ψ a =
      ψ (Fin.contractNth j.castSucc (· * ·) a) := by
  rw [← Fin.succ_castSucc, hochschildBimoduleCoface_castSucc_succ_apply]

/-- The cofaces evaluate by the coface formulas `TauCeti.hochschildBimoduleCofaceFun`. -/
private theorem coe_hochschildBimoduleCoface (i : Fin (n + 2))
    (ψ : ((Fin n → A) →ₘₗ[R] M)) :
    ⇑(hochschildBimoduleCoface R A M i ψ) =
      hochschildBimoduleCofaceFun (· • ·) (fun a m ↦ op a • m) ψ i := by
  funext a
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, hochschildBimoduleCoface_last_apply, hochschildBimoduleCofaceFun_last]
    | cast j =>
      rw [hochschildBimoduleCoface_castSucc_succ_apply, hochschildBimoduleCofaceFun_castSucc_succ]

/-- On a tuple with `aⱼ = 1`, the cofaces `∂ⱼ` and `∂ⱼ₊₁` agree: both evaluate the cochain on the
tuple with `aⱼ` removed. -/
theorem hochschildBimoduleCoface_castSucc_apply_eq_succ_apply_of_apply_eq_one
    (ψ : (Fin n → A) →ₘₗ[R] M) {a : Fin (n + 1) → A} {j : Fin (n + 1)} (hj : a j = 1) :
    hochschildBimoduleCoface R A M j.castSucc ψ a = hochschildBimoduleCoface R A M j.succ ψ a := by
  rw [coe_hochschildBimoduleCoface, coe_hochschildBimoduleCoface,
    hochschildBimoduleCofaceFun_castSucc_of_apply_eq_one _ (one_smul A) hj,
    hochschildBimoduleCofaceFun_succ_of_apply_eq_one _ (fun m ↦ by rw [op_one, one_smul]) hj]

/-- The cosimplicial identity `∂_{j+1} ∘ ∂ᵢ = ∂ᵢ ∘ ∂_j` for `i ≤ j`. -/
theorem hochschildBimoduleCoface_hochschildBimoduleCoface [SMulCommClass A Aᵐᵒᵖ M]
    {i j : Fin (n + 2)} (hij : i ≤ j) (ψ : ((Fin n → A) →ₘₗ[R] M)) :
    hochschildBimoduleCoface R A M j.succ (hochschildBimoduleCoface R A M i ψ) =
      hochschildBimoduleCoface R A M i.castSucc (hochschildBimoduleCoface R A M j ψ) :=
  MultilinearMap.coe_injective <| by
    simp only [coe_hochschildBimoduleCoface]
    exact hochschildBimoduleCofaceFun_hochschildBimoduleCofaceFun _ mul_smul
      (fun a b m ↦ by rw [op_mul, mul_smul]) (fun _ _ _ ↦ smul_comm _ _ _) hij

/-- The cosimplicial identity `∂_{j+1} ∘ ∂ᵢ = ∂ᵢ ∘ ∂_j` for `i ≤ j`, as a composite of linear
maps. -/
theorem hochschildBimoduleCoface_comp_hochschildBimoduleCoface [SMulCommClass A Aᵐᵒᵖ M]
    {i j : Fin (n + 2)} (hij : i ≤ j) :
    hochschildBimoduleCoface R A M j.succ ∘ₗ hochschildBimoduleCoface R A M i =
      hochschildBimoduleCoface R A M i.castSucc ∘ₗ hochschildBimoduleCoface R A M j :=
  LinearMap.ext (hochschildBimoduleCoface_hochschildBimoduleCoface hij)

end Coface

section Codegeneracy

variable (R A M : Type*) [CommSemiring R] [Semiring A] [Module R A] [AddCommMonoid M]
  [Module R M] {n : ℕ}

/-- The `j`-th codegeneracy `σⱼ : Cⁿ⁺¹(A, M) → Cⁿ(A, M)` of the Hochschild cochains, inserting the
unit as the argument at position `j`:
`(σⱼψ)(a₀, …, aₙ₋₁) = ψ(a₀, …, aⱼ₋₁, 1, aⱼ, …, aₙ₋₁)`. -/
def hochschildBimoduleCodegeneracy (n : ℕ) (j : Fin (n + 1)) :
    ((Fin (n + 1) → A) →ₘₗ[R] M) →ₗ[R] ((Fin n → A) →ₘₗ[R] M) :=
  MultilinearMap.compInsertNthLinearMap R j (1 : A)

variable {R A M}

/-- The codegeneracy `σⱼ` evaluates the cochain with the unit inserted at position `j`. -/
@[simp]
theorem hochschildBimoduleCodegeneracy_apply (j : Fin (n + 1)) (ψ : (Fin (n + 1) → A) →ₘₗ[R] M)
    (a : Fin n → A) :
    hochschildBimoduleCodegeneracy R A M n j ψ a = ψ (j.insertNth (α := fun _ ↦ A) 1 a) := by
  simp [hochschildBimoduleCodegeneracy]

/-- The codegeneracy `σⱼ` precomposes the cochain with the insertion of the unit at position `j`. -/
theorem coe_hochschildBimoduleCodegeneracy (j : Fin (n + 1)) (ψ : (Fin (n + 1) → A) →ₘₗ[R] M) :
    ⇑(hochschildBimoduleCodegeneracy R A M n j ψ) =
      fun a ↦ ψ (j.insertNth (α := fun _ ↦ A) 1 a) :=
  funext (hochschildBimoduleCodegeneracy_apply j ψ)

/-- The cosimplicial identity `σ_j ∘ σ_i = σ_i ∘ σ_{j+1}` for `i ≤ j` between codegeneracies. -/
theorem hochschildBimoduleCodegeneracy_comp_hochschildBimoduleCodegeneracy {i j : Fin (n + 1)}
    (hij : i ≤ j) :
    hochschildBimoduleCodegeneracy R A M n j ∘ₗ
        hochschildBimoduleCodegeneracy R A M (n + 1) i.castSucc =
      hochschildBimoduleCodegeneracy R A M n i ∘ₗ
        hochschildBimoduleCodegeneracy R A M (n + 1) j.succ := by
  refine LinearMap.ext fun ψ ↦ MultilinearMap.ext fun a ↦ ?_
  simp only [LinearMap.comp_apply, hochschildBimoduleCodegeneracy_apply]
  rw [Fin.insertNth_insertNth,
    Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hij),
    Fin.predAbove_castSucc_of_le _ _ hij]

end Codegeneracy

section CofaceCodegeneracy

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  {n : ℕ}

/-- The cosimplicial identity `σ_{j+1} ∘ ∂ᵢ = ∂ᵢ ∘ σ_j` for `i ≤ j` between cofaces and
codegeneracies. -/
theorem hochschildBimoduleCodegeneracy_comp_hochschildBimoduleCoface_of_le {i : Fin (n + 2)}
    {j : Fin (n + 1)} (hij : i ≤ j.castSucc) :
    hochschildBimoduleCodegeneracy R A M (n + 1) j.succ ∘ₗ
        hochschildBimoduleCoface R A M i.castSucc =
      hochschildBimoduleCoface R A M i ∘ₗ hochschildBimoduleCodegeneracy R A M n j := by
  refine LinearMap.ext fun ψ ↦ MultilinearMap.ext fun a ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hochschildBimoduleCodegeneracy_apply,
    coe_hochschildBimoduleCoface, coe_hochschildBimoduleCoface,
    coe_hochschildBimoduleCodegeneracy]
  exact hochschildBimoduleCofaceFun_castSucc_insertNth_succ _ _ hij a

/-- The cosimplicial identity `σ_j ∘ ∂_j = id` between cofaces and codegeneracies. -/
theorem hochschildBimoduleCodegeneracy_comp_hochschildBimoduleCoface_castSucc (j : Fin (n + 1)) :
    hochschildBimoduleCodegeneracy R A M n j ∘ₗ hochschildBimoduleCoface R A M j.castSucc =
      LinearMap.id := by
  refine LinearMap.ext fun ψ ↦ MultilinearMap.ext fun a ↦ ?_
  rw [LinearMap.comp_apply, hochschildBimoduleCodegeneracy_apply, coe_hochschildBimoduleCoface,
    hochschildBimoduleCofaceFun_castSucc_of_apply_eq_one _ (one_smul A)
      (Fin.insertNth_apply_same _ _ _), Fin.removeNth_insertNth, LinearMap.id_apply]

/-- The cosimplicial identity `σ_j ∘ ∂_{j+1} = id` between cofaces and codegeneracies. -/
theorem hochschildBimoduleCodegeneracy_comp_hochschildBimoduleCoface_succ (j : Fin (n + 1)) :
    hochschildBimoduleCodegeneracy R A M n j ∘ₗ hochschildBimoduleCoface R A M j.succ =
      LinearMap.id := by
  refine LinearMap.ext fun ψ ↦ MultilinearMap.ext fun a ↦ ?_
  rw [LinearMap.comp_apply, hochschildBimoduleCodegeneracy_apply, coe_hochschildBimoduleCoface,
    hochschildBimoduleCofaceFun_succ_of_apply_eq_one _ (fun m ↦ by rw [op_one, one_smul])
      (Fin.insertNth_apply_same _ _ _), Fin.removeNth_insertNth, LinearMap.id_apply]

/-- The cosimplicial identity `σ_j ∘ ∂ᵢ₊₁ = ∂ᵢ ∘ σ_j` for `j < i` between cofaces and
codegeneracies. -/
theorem hochschildBimoduleCodegeneracy_comp_hochschildBimoduleCoface_of_gt {i : Fin (n + 2)}
    {j : Fin (n + 1)} (hji : j.castSucc < i) :
    hochschildBimoduleCodegeneracy R A M (n + 1) j.castSucc ∘ₗ
        hochschildBimoduleCoface R A M i.succ =
      hochschildBimoduleCoface R A M i ∘ₗ hochschildBimoduleCodegeneracy R A M n j := by
  refine LinearMap.ext fun ψ ↦ MultilinearMap.ext fun a ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hochschildBimoduleCodegeneracy_apply,
    coe_hochschildBimoduleCoface, coe_hochschildBimoduleCoface,
    coe_hochschildBimoduleCodegeneracy]
  exact hochschildBimoduleCofaceFun_succ_insertNth_castSucc _ _ hji a

end CofaceCodegeneracy

section Coboundary

variable (R A M : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The Hochschild coboundary `δ` on cochains with coefficients in a bimodule `M`, the alternating
sum `∑ᵢ (-1)ⁱ ∂ᵢ` of the cofaces. Explicitly
(`hochschildBimoduleCoboundary_apply_eq_add_sum_add`),
`(δψ)(a₀, …, aₙ) = a₀ ψ(a₁, …, aₙ) + ∑_{j < n} (-1)ʲ⁺¹ ψ(a₀, …, aⱼaⱼ₊₁, …, aₙ)
  + (-1)ⁿ⁺¹ ψ(a₀, …, aₙ₋₁) aₙ`. -/
def hochschildBimoduleCoboundary (n : ℕ) :
    ((Fin n → A) →ₘₗ[R] M) →ₗ[R] ((Fin (n + 1) → A) →ₘₗ[R] M) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • hochschildBimoduleCoface R A M i

variable {R A M} {n : ℕ}

/-- The coboundary is the alternating sum of the cofaces, as a linear map. -/
theorem hochschildBimoduleCoboundary_eq_sum (n : ℕ) :
    hochschildBimoduleCoboundary R A M n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • hochschildBimoduleCoface R A M i :=
  (rfl)

/-- The coboundary evaluates as the alternating sum of the cofaces. -/
@[simp]
theorem hochschildBimoduleCoboundary_apply (ψ : ((Fin n → A) →ₘₗ[R] M))
    (a : Fin (n + 1) → A) :
    hochschildBimoduleCoboundary R A M n ψ a =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • hochschildBimoduleCoface R A M i ψ a := by
  simp [hochschildBimoduleCoboundary]

/-- The Hochschild coboundary with coefficients in a bimodule, in explicit form. -/
theorem hochschildBimoduleCoboundary_apply_eq_add_sum_add
    (ψ : ((Fin n → A) →ₘₗ[R] M)) (a : Fin (n + 1) → A) :
    hochschildBimoduleCoboundary R A M n ψ a =
      a 0 • ψ (Fin.tail a) +
        ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • ψ (Fin.contractNth j.castSucc (· * ·) a) +
          (-1 : ℤ) ^ (n + 1) • op (a (Fin.last n)) • ψ (Fin.init a) := by
  rw [hochschildBimoduleCoboundary_apply, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp [add_assoc]

/-- The Hochschild coboundary on an initial segment `(s₀, …, sₙ)` of a sequence `s`. Multiplying
the arguments `sₖ` and `sₖ₊₁` replaces the block of these two entries of `s` by their product,
`TauCeti.replaceBlock s k 2 (s k * s (k + 1))`. -/
theorem hochschildBimoduleCoboundary_apply_seq (ψ : ((Fin n → A) →ₘₗ[R] M)) (s : ℕ → A) :
    hochschildBimoduleCoboundary R A M n ψ (fun j ↦ s j) =
      s 0 • ψ (fun j ↦ s (j + 1)) +
        ∑ k ∈ Finset.range n, (-1 : ℤ) ^ (k + 1) •
          ψ (fun j ↦ replaceBlock s k 2 (s k * s (k + 1)) j) +
          (-1 : ℤ) ^ (n + 1) • op (s n) • ψ (fun j ↦ s j) := by
  rw [hochschildBimoduleCoboundary_apply_eq_add_sum_add,
    ← Fin.sum_univ_eq_sum_range
      (fun k ↦ (-1 : ℤ) ^ (k + 1) • ψ (fun j ↦ replaceBlock s k 2 (s k * s (k + 1)) j))]
  simp only [Fin.tail_def, Fin.init_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc,
    Fin.val_last]
  refine congrArg (· + _) (congrArg (_ + ·)
    (Finset.sum_congr rfl fun k _ ↦ congrArg (_ • ψ ·) ?_))
  funext j
  simp only [Fin.contractNth, replaceBlock_apply, Fin.val_castSucc, Fin.val_succ]
  split_ifs with h₁ h₂ <;> simp_all

/-- The coboundary of a degree-three cochain `χ`: `(δχ)(a, b, c, d)` is
`a • χ(b, c, d) - χ(a b, c, d) + χ(a, b c, d) - χ(a, b, c d) + χ(a, b, c) • d`. -/
theorem hochschildBimoduleCoboundary_three_apply (χ : (Fin 3 → A) →ₘₗ[R] M) (a b c d : A) :
    hochschildBimoduleCoboundary R A M 3 χ ![a, b, c, d] =
      a • χ ![b, c, d] - χ ![a * b, c, d] + χ ![a, b * c, d] - χ ![a, b, c * d] +
        op d • χ ![a, b, c] := by
  have h₀ : Fin.contractNth 0 (· * ·) ![a, b, c, d] = ![a * b, c, d] := by
    ext i
    fin_cases i <;> simp [Fin.contractNth]
  have h₁ : Fin.contractNth 1 (· * ·) ![a, b, c, d] = ![a, b * c, d] := by
    ext i
    fin_cases i <;> simp [Fin.contractNth]
  have h₂ : Fin.contractNth 2 (· * ·) ![a, b, c, d] = ![a, b, c * d] := by
    ext i
    fin_cases i <;> simp [Fin.contractNth]
  have h₃ : Fin.init ![a, b, c, d] = ![a, b, c] := by
    ext i
    fin_cases i <;> simp [Fin.init]
  rw [hochschildBimoduleCoboundary_apply_eq_add_sum_add, Fin.sum_univ_three]
  simp [h₀, h₁, h₂, h₃, sub_eq_add_neg, add_assoc]

/-- The Hochschild coboundary with coefficients in a bimodule squares to zero. -/
@[simp]
theorem hochschildBimoduleCoboundary_hochschildBimoduleCoboundary [SMulCommClass A Aᵐᵒᵖ M]
    (ψ : ((Fin n → A) →ₘₗ[R] M)) :
    hochschildBimoduleCoboundary R A M (n + 1) (hochschildBimoduleCoboundary R A M n ψ) = 0 := by
  ext a
  have h : hochschildBimoduleCoboundary R A M n ψ =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • hochschildBimoduleCoface R A M j ψ := by
    simp [hochschildBimoduleCoboundary]
  rw [hochschildBimoduleCoboundary_apply, zero_apply, h]
  simp only [map_sum, map_zsmul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply]
  exact sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦ hochschildBimoduleCoface R A M i (hochschildBimoduleCoface R A M j ψ) a)
    fun i j hij ↦ by simp only [hochschildBimoduleCoface_hochschildBimoduleCoface hij]

/-- The Hochschild coboundary with coefficients in a bimodule squares to zero, as a composite of
linear maps. -/
theorem hochschildBimoduleCoboundary_comp_hochschildBimoduleCoboundary [SMulCommClass A Aᵐᵒᵖ M] :
    hochschildBimoduleCoboundary R A M (n + 1) ∘ₗ hochschildBimoduleCoboundary R A M n = 0 :=
  LinearMap.ext hochschildBimoduleCoboundary_hochschildBimoduleCoboundary

/-- The coboundary of the degree-zero cochain with value `m` is the inner derivation
`a ↦ a • m - m • a`. -/
theorem hochschildBimoduleCoboundary_constOfIsEmpty (m : M) (a : Fin 1 → A) :
    hochschildBimoduleCoboundary R A M 0 (MultilinearMap.constOfIsEmpty (RingHom.id R) _ m) a =
      a 0 • m - op (a 0) • m := by
  rw [hochschildBimoduleCoboundary_apply_eq_add_sum_add]
  simp [sub_eq_add_neg]

/-- A degree-zero cochain is a cocycle exactly when its value lies in the centre of the
bimodule. -/
theorem hochschildBimoduleCoboundary_constOfIsEmpty_eq_zero_iff (m : M) :
    hochschildBimoduleCoboundary R A M 0 (MultilinearMap.constOfIsEmpty (RingHom.id R) _ m) = 0 ↔
      ∀ x : A, x • m = op x • m := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hx := DFunLike.congr_fun h fun _ ↦ x
    rwa [hochschildBimoduleCoboundary_constOfIsEmpty, zero_apply,
      sub_eq_zero] at hx
  · ext a
    rw [hochschildBimoduleCoboundary_constOfIsEmpty, h, sub_self, zero_apply]

/-- The coboundary of a degree-one cochain `f`:
`(δf)(a₀, a₁) = a₀ • f a₁ - f (a₀ a₁) + f a₀ • a₁`. -/
theorem hochschildBimoduleCoboundary_ofSubsingleton (f : A →ₗ[R] M) (a : Fin 2 → A) :
    hochschildBimoduleCoboundary R A M 1 (MultilinearMap.ofSubsingleton (RingHom.id R) A M 0 f) a =
      a 0 • f (a 1) - f (a 0 * a 1) + op (a 1) • f (a 0) := by
  rw [hochschildBimoduleCoboundary_apply_eq_add_sum_add, Fin.sum_univ_one]
  simp only [MultilinearMap.ofSubsingleton_apply_apply, Fin.tail_def, Fin.init_def,
    Fin.castSucc_zero, Fin.contractNth_apply_of_eq (0 : Fin 2) (· * ·) a 0 rfl]
  simp [sub_eq_add_neg]

/-- A degree-one cochain is a cocycle exactly when it satisfies the Leibniz rule
`f (x y) = x • f y + f x • y`, i.e. when it is a derivation into the bimodule in the sense of
`TauCeti.BimoduleDerivation`. -/
theorem hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff (f : A →ₗ[R] M) :
    hochschildBimoduleCoboundary R A M 1
        (MultilinearMap.ofSubsingleton (RingHom.id R) A M 0 f) = 0 ↔
      ∀ x y : A, f (x * y) = x • f y + op y • f x := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · have hxy := DFunLike.congr_fun h ![x, y]
    rw [hochschildBimoduleCoboundary_ofSubsingleton, zero_apply] at hxy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hxy
    rw [sub_add_eq_add_sub, sub_eq_zero] at hxy
    exact hxy.symm
  · ext a
    rw [hochschildBimoduleCoboundary_ofSubsingleton, h, zero_apply]
    abel

/-- A derivation into the bimodule is a degree-one Hochschild cocycle. -/
theorem BimoduleDerivation.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero
    (D : BimoduleDerivation R A M) :
    hochschildBimoduleCoboundary R A M 1
        (MultilinearMap.ofSubsingleton (RingHom.id R) A M 0 D) = 0 :=
  (hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff _).2 D.leibniz

/-- The coboundary of a degree-two cochain `ψ`:
`(δψ)(a, b, c) = a • ψ(b, c) - ψ(a b, c) + ψ(a, b c) - ψ(a, b) • c`. -/
theorem hochschildBimoduleCoboundary_two_apply (ψ : (Fin 2 → A) →ₘₗ[R] M) (a b c : A) :
    hochschildBimoduleCoboundary R A M 2 ψ ![a, b, c] =
      a • ψ ![b, c] - ψ ![a * b, c] + ψ ![a, b * c] - op c • ψ ![a, b] := by
  rw [hochschildBimoduleCoboundary_apply_eq_add_sum_add, Fin.sum_univ_two]
  have h₀ : Fin.contractNth (0 : Fin 2).castSucc (· * ·) ![a, b, c] = ![a * b, c] := by
    ext i
    fin_cases i <;> rfl
  have h₁ : Fin.contractNth (1 : Fin 2).castSucc (· * ·) ![a, b, c] = ![a, b * c] := by
    ext i
    fin_cases i <;> rfl
  have hi : Fin.init ![a, b, c] = ![a, b] := by
    ext i
    fin_cases i <;> rfl
  rw [h₀, h₁, hi, Fin.tail_vecCons]
  simp only [Matrix.cons_val_zero, Matrix.cons_val, Fin.reduceLast, Fin.val_zero, Fin.val_one,
    zero_add, pow_one, neg_smul, one_smul, Nat.reduceAdd, even_two, Even.neg_pow, one_pow,
    Int.reducePow]
  abel

end Coboundary

section Multiderivation

variable {k A M : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [AddCommGroup M]
  [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [IsCentralScalar A M] {n : ℕ}

/-- A Hochschild cochain with coefficients in a symmetric bimodule that satisfies the Leibniz
rule in each argument has zero coboundary. With coefficients in a commutative algebra itself,
this shows that cochains built from derivations argument by argument, such as determinants of
derivations, are Hochschild cocycles. -/
lemma hochschildBimoduleCoboundary_eq_zero_of_update_mul
    (ψ : (Fin n → A) →ₘₗ[k] M)
    (hψ : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      ψ (Function.update a i (x * y)) =
        x • ψ (Function.update a i y) + y • ψ (Function.update a i x)) :
    hochschildBimoduleCoboundary k A M n ψ = 0 := by
  ext a
  rw [zero_apply, hochschildBimoduleCoboundary_apply_eq_add_sum_add]
  let b (i : Fin (n + 1)) := (-1 : ℤ) ^ (i : ℕ) • (a i • ψ (i.removeNth a))
  have hinner (j : Fin n) :
      (-1 : ℤ) ^ ((j : ℕ) + 1) • ψ (Fin.contractNth j.castSucc (· * ·) a) =
        b j.succ - b j.castSucc := by
    cases n with
    | zero => exact j.elim0
    | succ n =>
      have hs : j.succ.removeNth a j = a j.castSucc := by
        rw [Fin.removeNth_apply, Fin.succAbove_succ_self]
      rw [Fin.contractNth_castSucc_eq_update_removeNth_succ, hψ,
        Fin.update_removeNth_succ_eq_removeNth_castSucc, Function.update_eq_self_iff.2 hs.symm]
      simp only [b, Fin.val_succ, Fin.val_castSucc, pow_succ, mul_neg_one, neg_smul, smul_add]
      abel
  simp only [hinner, IsCentralScalar.op_smul_eq_smul]
  have hfirst : a 0 • ψ (Fin.tail a) = b 0 := by simp [b]
  have hlast : (-1 : ℤ) ^ (n + 1) • (a (Fin.last n) • ψ (Fin.init a)) = -b (Fin.last n) := by
    simp [b, pow_succ]
  rw [hfirst, hlast, Finset.sum_sub_distrib]
  calc
    _ = (b 0 + ∑ x : Fin n, b x.succ) - ((∑ x : Fin n, b x.castSucc) + b (Fin.last n)) := by abel
    _ = 0 := sub_eq_zero.mpr ((Fin.sum_univ_succ b).symm.trans (Fin.sum_univ_castSucc b))

end Multiderivation

end TauCeti
