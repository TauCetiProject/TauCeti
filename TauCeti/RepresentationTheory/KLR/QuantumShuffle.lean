/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RepresentationTheory.KLR.Content.Basic
public import TauCeti.RepresentationTheory.KLR.CrossingDegree
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.GroupTheory.Perm.Fin

/-!
# The quantum shuffle product

Let `A` be a symmetrizable Cartan datum with colour set `I` and form `(αᵢ, αⱼ) = dᵢ aᵢⱼ`. The
**quantum shuffle product** of two words `i = i₁ ⋯ iₙ` and `j = j₁ ⋯ jₘ` in `I` is

`i ∘ j = ∑_u q^(deg(u, ij)) u(ij)`,

where `u` runs over the `(n, m)`-shuffles, `u(ij)` is the word whose letter in position `u(r)` is
the `r`-th letter of `ij`, and `deg(u, ij) = -∑ (α_(iₐ), α_(j_b))` over the pairs `a`, `b` whose
order `u` reverses. For instance `i ∘ j = ij + q^(-(αᵢ, αⱼ)) ji` for single letters.

Here a linear combination of words of length `n` with coefficients in `ℤ[q,q⁻¹]` is the function
`(Fin n → I) → ℤ[q,q⁻¹]` of its coefficients, and the product is bilinear. When `I` is infinite
the functions are formal, possibly infinite, combinations; each coefficient of the product is
still a finite sum, because a word of length `n + m` is a shuffle of finitely many pairs.

## Main definitions

* `TauCeti.SymmetrizableDatum.quantumShuffle`: the quantum shuffle product, as a bilinear map.

## Main results

* `TauCeti.SymmetrizableDatum.quantumShuffle_single_single`: the shuffle formula for `i ∘ j`.
* `TauCeti.SymmetrizableDatum.quantumShuffle_single_single_one_one`:
  `i ∘ j = ij + q^(-(αᵢ, αⱼ)) ji` for single letters.
* `TauCeti.SymmetrizableDatum.quantumShuffle_apply_eq_zero`: the product of combinations of words
  of contents `β` and `ν` is a combination of words of content `β + ν`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.6, Lemma 2.20.
* B. Leclerc, *Dual canonical bases, quantum shuffles and q-characters*, Math. Z. 246 (2004),
  691–732.
-/

public section

noncomputable section

open LaurentPolynomial TauCeti.KLR

namespace TauCeti.SymmetrizableDatum

variable {I : Type*} [DecidableEq I] (A : SymmetrizableDatum I) (n m : ℕ)

open scoped Classical in
/-- **The quantum shuffle product** of a combination `f` of words of length `n` and a combination
`g` of words of length `m`. The coefficient of a word `q` of length `n + m` is the sum over the
`(n, m)`-shuffles `u` of `q^(deg(u, q ∘ u)) f(i) g(j)`, where `ij = q ∘ u` is the unshuffled
word. -/
def quantumShuffle : ((Fin n → I) → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]]
    ((Fin m → I) → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ((Fin (n + m) → I) → ℤ[T;T⁻¹]) :=
  LinearMap.mk₂ _
    (fun f g q ↦ ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep
      (blockParabolicSet n m) u}, T (A.permutationDegree u.val (q ∘ u.val)) *
        (f (q ∘ u.val ∘ Fin.castAdd m) * g (q ∘ u.val ∘ Fin.natAdd n)))
    (fun f f' g ↦ funext fun q ↦ by simp [add_mul, mul_add, Finset.sum_add_distrib])
    (fun c f g ↦ funext fun q ↦ by simp [Finset.mul_sum, mul_assoc, mul_left_comm c])
    (fun f g g' ↦ funext fun q ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun c f g ↦ funext fun q ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm _ c])

variable {n m}

omit [DecidableEq I] in
open scoped Classical in
/-- The coefficient of a word `q` in a quantum shuffle product is a sum over the ways to split `q`
into two complementary subwords. -/
theorem quantumShuffle_apply (f : (Fin n → I) → ℤ[T;T⁻¹]) (g : (Fin m → I) → ℤ[T;T⁻¹])
    (q : Fin (n + m) → I) :
    A.quantumShuffle n m f g q =
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        T (A.permutationDegree u.val (q ∘ u.val)) *
          (f (q ∘ u.val ∘ Fin.castAdd m) * g (q ∘ u.val ∘ Fin.natAdd n)) :=
  (rfl)

open scoped Classical in
/-- **The quantum shuffle product of two words** `i` and `j`: the sum over the `(n, m)`-shuffles `u`
of the shuffled words `u(ij)`, each weighted by the degree of the crossings of `u` coloured by
`ij`. -/
theorem quantumShuffle_single_single (i : Fin n → I) (j : Fin m → I) :
    A.quantumShuffle n m (Pi.single i 1) (Pi.single j 1) =
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        (T (A.permutationDegree u.val (Fin.append i j)) : ℤ[T;T⁻¹]) •
          Pi.single (Fin.append i j ∘ ⇑u.val.symm) 1 := by
  funext q
  rw [quantumShuffle_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hq : q = Fin.append i j ∘ ⇑u.val.symm ↔
      q ∘ u.val ∘ Fin.castAdd m = i ∧ q ∘ u.val ∘ Fin.natAdd n = j := by
    rw [Equiv.eq_comp_symm, ← Fin.append_castAdd_natAdd (f := q ∘ u.val)]
    exact Fin.append_inj
  by_cases h : q = Fin.append i j ∘ ⇑u.val.symm
  · obtain ⟨h₁, h₂⟩ := hq.1 h
    have h₃ : q ∘ u.val = Fin.append i j := (Equiv.eq_comp_symm _ _ _).1 h
    rw [h₁, h₂, h₃, Pi.smul_apply, ← h]
    simp
  · rw [Pi.smul_apply, Pi.single_eq_of_ne h]
    rcases not_and_or.1 (hq.not.1 h) with h | h <;> simp [Pi.single_eq_of_ne h]

/-- The quantum shuffle product respects contents: if `f` is a combination of words of content `β`
and `g` of words of content `ν`, their product is a combination of words of content `β + ν`. -/
theorem quantumShuffle_apply_eq_zero {β ν : I →₀ ℕ} {f : (Fin n → I) → ℤ[T;T⁻¹]}
    {g : (Fin m → I) → ℤ[T;T⁻¹]} (hf : ∀ i, content i ≠ β → f i = 0)
    (hg : ∀ j, content j ≠ ν → g j = 0) {q : Fin (n + m) → I} (hq : content q ≠ β + ν) :
    A.quantumShuffle n m f g q = 0 := by
  classical
  rw [quantumShuffle_apply]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases h₁ : content (q ∘ u.val ∘ Fin.castAdd m) = β
  · rw [hg _ fun h₂ ↦ hq ?_, mul_zero, mul_zero]
    rw [← h₁, ← h₂, ← content_append, ← content_comp_perm q u.val]
    exact congrArg content (Fin.append_castAdd_natAdd (f := q ∘ u.val)).symm
  · rw [hf _ h₁, zero_mul, mul_zero]

/-- **The quantum shuffle product of two letters**: `i ∘ j = ij + q^(-(αᵢ, αⱼ)) ji`. -/
theorem quantumShuffle_single_single_one_one (i j : I) :
    A.quantumShuffle 1 1 (Pi.single ![i] 1) (Pi.single ![j] 1) =
      Pi.single ![i, j] 1 + T (A.crossingDegree i j) • Pi.single ![j, i] 1 := by
  classical
  have hmin (u : Equiv.Perm (Fin (1 + 1))) :
      (permCoxeterSystem (1 + 1)).IsMinimalCosetRep (blockParabolicSet 1 1) u :=
    isMinimalCosetRep_blockParabolicSet_iff.2 ⟨Subsingleton.strictMono _, Subsingleton.strictMono _⟩
  have hij : Fin.append ![i] ![j] = ![i, j] := by ext r; fin_cases r <;> rfl
  have hdeg : A.permutationDegree (Equiv.swap (0 : Fin (1 + 1)) 1) ![i, j] =
      A.crossingDegree i j := by
    rw [A.permutationDegree_of_isMinimalCosetRep_blockParabolicSet (hmin _)]
    simp
  refine (quantumShuffle_single_single A _ _).trans
    ((Fintype.sum_equiv (Equiv.subtypeUnivEquiv hmin) _
      (fun u ↦ (T (A.permutationDegree u (Fin.append ![i] ![j])) : ℤ[T;T⁻¹]) •
        Pi.single (Fin.append ![i] ![j] ∘ ⇑u.symm) 1) fun _ ↦ rfl).trans ?_)
  rw [Equiv.Perm.sum_univ_fin_two, hij, hdeg, A.permutationDegree_one,
    Equiv.symm_swap, Matrix.cons_cons_comp_swap_zero_one]
  simp [Equiv.Perm.one_def]

end TauCeti.SymmetrizableDatum
