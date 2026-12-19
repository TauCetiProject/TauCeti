/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import TauCeti.RingTheory.GradedAlgebra.Quotient
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Module.GradedModule.Coarsen
import TauCeti.Algebra.Module.GradedModule.HilbertSerre
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# The Hilbert function of a quotient of a polynomial ring

Let `k` be a field and `I` an ideal of `k[X_i : i ∈ σ]`. The *Hilbert function* of `k[X] ⧸ I` is

`H(I; s) = dim_k (image of the forms of degree s in k[X] ⧸ I)`,

`Ideal.hilbertFunction I s`, defined through Tau Ceti's descended pieces
`TauCeti.GradedAlgebra.quotientPiece`. It is defined for every ideal and depends only on the forms
that lie in `I`; it is the Hilbert function of a graded quotient when `I` is homogeneous, and the
existence of a Hilbert polynomial assumes this. It is a `Module.finrank`, hence `0` by
convention when the image is infinite-dimensional, which happens only when `σ` is infinite.

A *Hilbert polynomial* of `I` is a polynomial `P ∈ ℚ[X]` whose values at the natural numbers are
those of `H(I; ·)` in all large degrees. No definition of it is made: statements about it quantify
over every such `P`. There is at most one (`Ideal.hilbertPolynomial_eq_of_eventually_eq`), and
for a homogeneous ideal in finitely many variables there is one, of degree less than the number of
variables and integer-valued at the integers (`Ideal.IsHomogeneous.exists_hilbertPolynomial`).
The latter is Tau Ceti's Hilbert–Serre theorem over a field
(`TauCeti.GradedModule.hilbertSerre_field`) for the module `k[X] ⧸ I`, graded over `ℤ` by the
images of the forms of degree `s` in degree `s` and by `0` in negative degrees. For the polynomial
ring itself, `H(⊥; s)` is the number of monomials of degree `s`, and Mathlib's
`Polynomial.hilbertPoly 1 n` is the Hilbert polynomial of `⊥` in `n` variables
(`Ideal.hilbertPolynomial_bot`).

## Main definitions

* `Ideal.hilbertFunction I s`: the dimension of the image of the forms of degree `s` in `k[X] ⧸ I`.

## Main results

* `Ideal.hilbertFunction_bot`, `Ideal.hilbertFunction_top`: the Hilbert function of `⊥` counts
  the monomials of degree `s`, and that of `⊤` vanishes.
* `Ideal.hilbertFunction_antitone`: in finitely many variables the Hilbert function is antitone
  in the ideal.
* `Ideal.hilbertFunction_eq_zero_iff`: in finitely many variables, `H(I; s) = 0` exactly when
  every form of degree `s` lies in `I`.
* `Ideal.hilbertPolynomial_eq_of_eventually_eq`: uniqueness of the Hilbert polynomial.
* `Ideal.hilbertPolynomial_bot`: the Hilbert polynomial of `⊥` is `Polynomial.hilbertPoly 1 n`.
* `Ideal.IsHomogeneous.exists_hilbertPolynomial`: existence of the Hilbert polynomial of a
  homogeneous ideal, with its degree bound and integrality.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer UTM, 2015,
  §9.3, Definition 1, Proposition 9 and the text after its proof, pp. 487–493.
* The Stacks Project, Proposition 10.58.7 (Tag 00K1) and Example 10.58.9 (Tag 00K2).
-/

public section

open MvPolynomial Filter

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Ideal

variable {σ k : Type*} [Field k]

/-- The **Hilbert function** of `k[X] ⧸ I`: the dimension over `k` of the image of the forms of
degree `s` (`MvPolynomial.homogeneousSubmodule σ k s`) in the quotient `k[X] ⧸ I`. It is defined
for every ideal, and is `0` by convention when that image is infinite-dimensional, which only
happens for infinitely many variables. -/
noncomputable def hilbertFunction (I : Ideal (MvPolynomial σ k)) (s : ℕ) : ℕ :=
  Module.finrank k (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ k) I s)

/-- The Hilbert function is the dimension of the image of the forms of degree `s`. -/
theorem hilbertFunction_def (I : Ideal (MvPolynomial σ k)) (s : ℕ) :
    I.hilbertFunction s =
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ k) I s) :=
  (rfl)

/-- The Hilbert function of the polynomial ring in finitely many variables counts the monomials of
degree `s`: there are `(card σ).multichoose s` of them. -/
@[simp]
theorem hilbertFunction_bot [Fintype σ] (s : ℕ) :
    (⊥ : Ideal (MvPolynomial σ k)).hilbertFunction s = (Fintype.card σ).multichoose s := by
  rw [hilbertFunction_def, TauCeti.GradedAlgebra.finrank_quotientPiece_bot,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose]

/-- The Hilbert function of the unit ideal vanishes. -/
@[simp]
theorem hilbertFunction_top (s : ℕ) : (⊤ : Ideal (MvPolynomial σ k)).hilbertFunction s = 0 := by
  have : Subsingleton (MvPolynomial σ k ⧸ (⊤ : Ideal (MvPolynomial σ k))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  rw [hilbertFunction_def, Subsingleton.elim (TauCeti.GradedAlgebra.quotientPiece _ _ s) ⊥,
    finrank_bot]

/-- In finitely many variables the Hilbert function is antitone in the ideal: a larger ideal has a
smaller quotient in each degree. -/
theorem hilbertFunction_antitone [Finite σ] {I J : Ideal (MvPolynomial σ k)} (hIJ : I ≤ J)
    (s : ℕ) : J.hilbertFunction s ≤ I.hilbertFunction s := by
  rw [hilbertFunction_def, hilbertFunction_def, TauCeti.GradedAlgebra.quotientPiece_def,
    TauCeti.GradedAlgebra.quotientPiece_def, ← Ideal.Quotient.factorₐ_comp_mk k hIJ,
    AlgHom.comp_toLinearMap, Submodule.map_comp]
  exact Submodule.finrank_map_le _ _

/-- In finitely many variables the Hilbert function vanishes in degree `s` exactly when every form
of degree `s` lies in the ideal. -/
theorem hilbertFunction_eq_zero_iff [Finite σ] {I : Ideal (MvPolynomial σ k)} {s : ℕ} :
    I.hilbertFunction s = 0 ↔ ∀ p ∈ homogeneousSubmodule σ k s, p ∈ I := by
  rw [hilbertFunction_def, Submodule.finrank_eq_zero,
    TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff]

/-- **Uniqueness of the Hilbert polynomial**: two polynomials whose values agree with the Hilbert
function of `I` in all large degrees are equal. This holds for every ideal. -/
theorem hilbertPolynomial_eq_of_eventually_eq {I : Ideal (MvPolynomial σ k)}
    {P Q : Polynomial ℚ} (hP : ∀ᶠ s in atTop, (I.hilbertFunction s : ℚ) = P.eval (s : ℚ))
    (hQ : ∀ᶠ s in atTop, (I.hilbertFunction s : ℚ) = Q.eval (s : ℚ)) :
    P = Q := by
  refine Polynomial.eq_of_infinite_eval_eq P Q
    ((Nat.frequently_atTop_iff_infinite.1 (hP.and hQ).frequently).image
      Nat.cast_injective.injOn |>.mono ?_)
  rintro _ ⟨s, hs, rfl⟩
  exact hs.1.symm.trans hs.2

/-- **The Hilbert polynomial of the polynomial ring**: in `n = card σ` variables the values of
Mathlib's `Polynomial.hilbertPoly 1 n`, the Hilbert polynomial of `1 / (1 - X) ^ n`, are those of
the Hilbert function of `⊥` in all large degrees. For `n = 0` it is the zero polynomial. -/
theorem hilbertPolynomial_bot [Fintype σ] :
    ∀ᶠ s in atTop, ((⊥ : Ideal (MvPolynomial σ k)).hilbertFunction s : ℚ) =
      (Polynomial.hilbertPoly (1 : Polynomial ℚ) (Fintype.card σ)).eval (s : ℚ) := by
  refine eventually_atTop.2 ⟨1, fun s hs ↦ ?_⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [hilbertFunction_bot]
  rcases Nat.eq_zero_or_pos (Fintype.card σ) with h | h
  · rw [h, Nat.multichoose_zero_succ, Polynomial.hilbertPoly_zero_right, Polynomial.eval_zero,
      Nat.cast_zero]
  · rw [← Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval _
      (by rw [Polynomial.natDegree_one]; omega), Polynomial.coe_one,
      one_mul, PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ h,
      PowerSeries.coeff_mk, Nat.multichoose_eq, Nat.choose_symm_add,
      show Fintype.card σ + (s + 1) - 1 = Fintype.card σ - 1 + (s + 1) by omega]

/-- **Existence of the Hilbert polynomial.** For a homogeneous ideal `I` in finitely many variables
there is a polynomial `P ∈ ℚ[X]` whose values are those of the Hilbert function of `I` in all large
degrees. It has degree less than the number of variables and takes integer values at the
integers. -/
theorem IsHomogeneous.exists_hilbertPolynomial [Fintype σ] {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) :
    ∃ P : Polynomial ℚ, P.degree < (Fintype.card σ : WithBot ℕ) ∧
      (∀ z : ℤ, ∃ m : ℤ, P.eval (z : ℚ) = m) ∧
      ∀ᶠ s in atTop, (I.hilbertFunction s : ℚ) = P.eval (s : ℚ) := by
  -- Grade `k[X] ⧸ I` over `ℤ`: the images of the forms of degree `s` sit in degree `s`, and the
  -- negative degrees are `0`. This is the coarsening of the `ℕ`-grading along `ℕ → ℤ`.
  let f : ℕ →+ ℤ := Nat.castAddMonoidHom ℤ
  let 𝒬 := TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ k) I
  let ℳ := TauCeti.coarsenGrading 𝒬 f
  have hℳ (s : ℕ) : ℳ s = 𝒬 s := TauCeti.coarsenGrading_apply_of_injective 𝒬 Nat.cast_injective s
  -- `TauCeti.coarsenGrading` is the supremum over the fibres that `iSup_fiber` produces.
  have hℳint : DirectSum.IsInternal ℳ := by
    have h := (TauCeti.GradedAlgebra.isInternal_quotientPiece _ I hI).iSup_fiber f
    rwa [show (fun j ↦ ⨆ i, ⨆ (_ : f i = j), 𝒬 i) = ℳ from
      funext fun j ↦ (TauCeti.coarsenGrading_apply 𝒬 f j).symm] at h
  let _ : DirectSum.Decomposition ℳ := hℳint.chooseDecomposition
  have hgraded (i : ℕ) (j : ℤ) (p : MvPolynomial σ k) (hp : p ∈ homogeneousSubmodule σ k i)
      (m : MvPolynomial σ k ⧸ I) (hm : m ∈ ℳ j) : p • m ∈ ℳ (j + i) := by
    refine TauCeti.smul_mem_coarsenGrading (r := i) (fun n x hx ↦ ?_) f hm
    obtain ⟨y, hy, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ I).1 hx
    rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_comm]
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I (SetLike.mul_mem_graded hy hp)
  obtain ⟨-, -, -, P, N, -, -, hdeg, hint, hP⟩ :=
    TauCeti.GradedModule.hilbertSerre_field k σ (MvPolynomial σ k ⧸ I) ℳ hgraded
  refine ⟨P, hdeg, hint, eventually_atTop.2 ⟨N.toNat, fun s hs ↦ ?_⟩⟩
  have h := hP s ((Int.self_le_toNat N).trans (by exact_mod_cast hs))
  rw [hℳ s] at h
  exact h.symm

end Ideal
