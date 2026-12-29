/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Descent
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Fundamental
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import TauCeti.Combinatorics.Enumerative.PPartition.Cone
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.PrincipalSpecialization

/-!
# The principal specialization of the fundamental quasisymmetric polynomials

For a set `D ⊆ {0, …, n - 2}` of descent positions, the fundamental quasisymmetric polynomial `F_D`
in the alphabet `Fin m` is the sum of the monomials `x_(f 0) ⋯ x_(f (n-1))` over the weakly
increasing words `f` that increase strictly after each position in `D`. This file evaluates it at
the geometric progression `(1, q, …, q^(m-1))`:

`F_D(1, q, …, q^(m-1)) = q^(comaj(D)) [m + n - 1 - |D|, n]_q`,

where `comaj(D) = ∑_(i ∈ D) (n - 1 - i)` is the comajor index (`TauCeti.comaj`) and `[a, b]_q` is
the Gaussian binomial coefficient (`TauCeti.gaussianBinomial`). Lowering the letter of each position
by the number of forced increases before it takes away the factor `q^(comaj(D))` and leaves the
weakly increasing words in `m - |D|` letters, whose generating function is the value of the complete
homogeneous symmetric polynomial `h_n`.

The exponent is the comajor index and not the major index: for `n = 3`, `D = {0}` and `m = 2` the
only word is `0 1 1`, of size `2 = comaj(D)`, whereas `maj(D) = 1`. The value in infinitely many
variables is
`TauCeti.QuasisymmetricFunction.stablePrincipalSpecialization_of_stableFundamentalQuasisymmetric_mul_prod`.

## Main results

* `TauCeti.aeval_pow_fundamentalQuasisymmetric_ofDescentSet`: the value of `F_D` at
  `(1, q, …, q^(m-1))`.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19, pp. 363–364.
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable {n m : ℕ} {D : Finset ℕ}

/-- The weakly increasing words of length `n` in `m` letters that increase strictly after the
positions in `D` correspond to their increments beyond the forced increases, the sequences `a` with
`∑ i, a i + |D| + 1 ≤ m`. -/
private def boundedMonotoneEquiv (hD : D ⊆ range (n - 1)) (hn : n ≠ 0) :
    {a : Fin n → ℕ // ∑ i, a i + #D + 1 ≤ m} ≃ {f : Fin n → Fin m // Monotone f ∧
      ∀ i j : Fin n, (i : ℕ) ∈ D → (j : ℕ) = i + 1 → f i < f j} where
  toFun a := ⟨fun k => ⟨(monotoneStrictAtEquiv D a.val).val k,
      (forall_monotoneStrictAtEquiv_apply_lt_iff hD (.inl hn) a.val).mpr a.property k⟩,
    (monotoneStrictAtEquiv D a.val).property⟩
  invFun f := ⟨(monotoneStrictAtEquiv D).symm ⟨fun k => f.val k, f.property⟩,
    (forall_monotoneStrictAtEquiv_apply_lt_iff hD (.inl hn) _).mp fun k => by
      rw [Equiv.apply_symm_apply]
      exact (f.val k).isLt⟩
  left_inv a := Subtype.ext ((monotoneStrictAtEquiv D).symm_apply_apply a.val)
  right_inv f := Subtype.ext <| funext fun k => Fin.ext <| by
    simp only [Equiv.apply_symm_apply]

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] (q : S)

open Classical in
/-- The generating function, by size, of the weakly increasing words in `m` letters that increase
strictly after the positions in `D`, in terms of their increments beyond the forced increases. -/
private theorem sum_prod_pow_eq_pow_comaj_mul_finsum (hD : D ⊆ range (n - 1)) (hn : n ≠ 0) :
    ∑ f : Fin n → Fin m with Monotone f ∧
        ∀ i j : Fin n, (i : ℕ) ∈ D → (j : ℕ) = i + 1 → f i < f j, ∏ i, q ^ (f i : ℕ) =
      q ^ comaj D n * ∑ᶠ a : {a : Fin n → ℕ // ∑ i, a i + #D + 1 ≤ m},
        q ^ ∑ i : Fin n, (n - i) * a.val i := by
  have : Fintype {a : Fin n → ℕ // ∑ i, a i + #D + 1 ≤ m} :=
    .ofEquiv _ (boundedMonotoneEquiv hD hn).symm
  rw [finsum_eq_sum_of_fintype, mul_sum, Finset.sum_subtype _ (fun f => mem_filter_univ f)]
  refine (Fintype.sum_equiv (boundedMonotoneEquiv hD hn) _ _ fun a => ?_).symm
  simp only [prod_pow_eq_pow_sum, ← pow_add, ← sum_monotoneStrictAtEquiv_apply,
    boundedMonotoneEquiv, Equiv.coe_fn_mk]

/-- **The principal specialization of a fundamental quasisymmetric polynomial**: for a set
`D ⊆ {0, …, n - 2}` of descent positions and the composition of `n` cut after them,
`F_D(1, q, …, q^(m-1)) = q^(comaj(D)) [m + n - 1 - |D|, n]_q`.

The subtraction is that of natural numbers. If `m ≤ |D|` and `n ≥ 1`, then there are too few letters
for the forced increases and both sides vanish; for `n = 0` both sides are `1`. -/
theorem aeval_pow_fundamentalQuasisymmetric_ofDescentSet (hD : D ⊆ range (n - 1)) (m : ℕ) :
    aeval (fun i : Fin m => q ^ (i : ℕ))
        (fundamentalQuasisymmetric (Fin m) R (Composition.ofDescentSet n D)) =
      q ^ comaj D n * gaussianBinomial q (m + n - 1 - #D) n := by
  classical
  obtain rfl | hn := eq_or_ne n 0
  · obtain rfl : D = ∅ := by simpa using hD
    simp [comaj_def]
  have hset (a : Fin n → ℕ) :
      ∑ i, a i + #D + 1 ≤ m ↔ ∑ i, a i + #(∅ : Finset ℕ) + 1 ≤ m - #D := by
    rw [card_empty]
    omega
  -- With no forced increases, the words in `m - |D|` letters give the value of `h_n`.
  have hh := aeval_pow_hsymm (R := R) q (m - #D) n
  rw [hsymm_eq_sum_monotone] at hh
  have h₀ := sum_prod_pow_eq_pow_comaj_mul_finsum (m := m - #D) q (empty_subset (range (n - 1))) hn
  simp only [notMem_empty, false_imp_iff, implies_true, and_true, comaj_def, sum_empty, pow_zero,
    one_mul] at h₀
  simp only [map_sum, map_prod, aeval_X] at hh
  rw [fundamentalQuasisymmetric_ofDescentSet]
  simp only [map_sum, map_prod, aeval_X]
  rw [sum_prod_pow_eq_pow_comaj_mul_finsum q hD hn]
  congr 1
  trans gaussianBinomial q (m - #D + n - 1) n
  · rw [← hh, h₀]
    exact finsum_comp_equiv (Equiv.subtypeEquivRight hset)
      (f := fun a => q ^ ∑ i : Fin n, (n - i) * a.val i)
  · obtain hm | hm := le_or_gt #D m
    · congr 1
      omega
    · rw [gaussianBinomial_eq_zero_of_lt q (by omega), gaussianBinomial_eq_zero_of_lt q (by omega)]

end TauCeti
