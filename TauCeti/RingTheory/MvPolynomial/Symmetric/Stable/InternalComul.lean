/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy

import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# The internal coproduct of the symmetric functions

Over a commutative ring `R`, the ring `Λ_R` of symmetric functions is the polynomial ring on the
complete homogeneous symmetric functions `h₁, h₂, …`
(`TauCeti.SymmetricFunction.hsymmAlgEquiv`). The **internal coproduct**
`δ : Λ_R →ₐ[R] Λ_R ⊗[R] Λ_R` is the algebra homomorphism sending each `h_n` to the Cauchy element
`Cₙ = ∑_{λ ⊢ n} s_λ ⊗ s_λ` (`TauCeti.stableCauchy`).

Where the comultiplication `Δ` of `Λ_R` restricts a symmetric function to a disjoint union of two
alphabets, `δ` evaluates it at the products of two alphabets: specializing the two tensor factors
of `δ(f)` to the alphabets `x = (x_i)_(i < d)` and `y = (y_j)_(j < e)` gives `f` evaluated at the
`d e` products `x_i y_j`. This is the Cauchy identity `hₙ(x_i y_j) = ∑_λ s_λ(x) s_λ(y)` on the
generators, and both sides are algebra homomorphisms. Since these specializations determine an
element of `Λ_R ⊗ Λ_R` (`TauCeti.SymmetricFunction.ext_splitSpecialization`), the product
description computes `δ` on the elementary symmetric functions and the power sums: `δ(e_n)` is the
dual Cauchy element `C′ₙ = ∑_λ s_λ ⊗ s_(λᵗ)`, and the power sums of positive degree are group-like,
`δ(p_n) = p_n ⊗ p_n`.

The internal coproduct is cocommutative, because `Cₙ` is fixed by the swap of the factors, and it
intertwines `ω` with `id ⊗ ω`, because `(id ⊗ ω)(Cₙ) = C′ₙ`. Its counit is the evaluation
`TauCeti.SymmetricFunction.internalCounit` at the single variable `1`, the algebra homomorphism
`Λ_R → R` sending every `h_n` to `1`: the product of an alphabet with the one-letter alphabet `1`
is the alphabet itself.

## Main definitions

* `TauCeti.SymmetricFunction.internalComul R`: the internal coproduct `δ`, with `δ(h_n) = Cₙ`.
* `TauCeti.SymmetricFunction.internalCounit R`: the evaluation at the single variable `1`.

## Main results

* `TauCeti.SymmetricFunction.internalComul_of_stableHsymm`: `δ(h_n) = Cₙ`.
* `TauCeti.SymmetricFunction.splitSpecialization_internalComul`: in two alphabets, `δ(f)` is `f`
  evaluated at the products `x_i y_j`.
* `TauCeti.SymmetricFunction.internalComul_of_stableEsymm`: `δ(e_n) = C′ₙ`.
* `TauCeti.SymmetricFunction.internalComul_of_stablePsum`: `δ(p_n) = p_n ⊗ p_n`.
* `TauCeti.SymmetricFunction.comm_internalComul`: `δ` is cocommutative.
* `TauCeti.SymmetricFunction.map_omega_internalComul`: `(id ⊗ ω) ∘ δ = δ ∘ ω`.
* `TauCeti.SymmetricFunction.lid_map_internalCounit_internalComul`,
  `TauCeti.SymmetricFunction.rid_map_internalCounit_internalComul`: the two counit laws for the
  evaluation at the single variable `1`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 7: the internal product and the products `x_i y_j` of two alphabets.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, Exercise 2.9.4.
-/

public section

open MvPolynomial TensorProduct

namespace TauCeti

namespace SymmetricFunction

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- **The internal counit**: the evaluation of a symmetric function at the single variable `1`,
the algebra homomorphism `Λ_R → R` sending every `h_n` to `1`
(`TauCeti.SymmetricFunction.internalCounit_of_stableHsymm`). -/
noncomputable def internalCounit : SymmetricFunction R →ₐ[R] R :=
  (aeval fun _ : Fin 1 => (1 : R)).comp (specialization R 1)

variable {R}

/-- The internal counit is the evaluation at the single variable `1`. -/
theorem internalCounit_apply (x : SymmetricFunction R) :
    internalCounit R x = aeval (fun _ : Fin 1 => (1 : R)) (specialization R 1 x) :=
  (rfl)

/-- **The internal counit of a complete homogeneous symmetric function** is `1`. -/
@[simp]
theorem internalCounit_of_stableHsymm (n : ℕ) :
    internalCounit R (DirectSum.of _ n (stableHsymm R n)) = 1 := by
  simp [internalCounit_apply, hsymm, map_multiset_prod, Multiset.map_map]

/-- **The internal counit of a power sum** is `1`. -/
@[simp]
theorem internalCounit_of_stablePsum {n : ℕ} (hn : n ≠ 0) :
    internalCounit R (DirectSum.of _ n (stablePsum R hn)) = 1 := by
  simp [internalCounit_apply, psum]

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R]

/-- **The internal coproduct** `δ : Λ_R → Λ_R ⊗ Λ_R` of the symmetric functions: the algebra
homomorphism sending each complete homogeneous symmetric function `h_n` to the Cauchy element
`Cₙ = ∑_{λ ⊢ n} s_λ ⊗ s_λ` (`TauCeti.SymmetricFunction.internalComul_of_stableHsymm`). In two
alphabets it evaluates a symmetric function at the products of their letters
(`TauCeti.SymmetricFunction.splitSpecialization_internalComul`). -/
noncomputable def internalComul :
    SymmetricFunction R →ₐ[R] SymmetricFunction R ⊗[R] SymmetricFunction R :=
  (aeval fun r =>
    TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) (r + 1))
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) (r + 1))
      (stableCauchy R (r + 1))).comp (hsymmAlgEquiv R).symm.toAlgHom

variable {R}

/-- **The internal coproduct of a complete homogeneous symmetric function** is the Cauchy element:
`δ(h_n) = Cₙ = ∑_{λ ⊢ n} s_λ ⊗ s_λ`. -/
@[simp]
theorem internalComul_of_stableHsymm (n : ℕ) :
    internalComul R (DirectSum.of _ n (stableHsymm R n)) =
      TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n) := by
  cases n with
  | zero => rw [stableHsymm_zero, of_stableSymmetricOne, map_one, map_lof_stableCauchy_zero]
  | succ r =>
    simp [internalComul, hsymmAlgEquiv_symm_of_stableHsymm]

/-- **The internal coproduct evaluates at products of letters**: specializing the two tensor factors
of `δ(f)` to the alphabets `x = (x_i)_(i < d)` and `y = (y_j)_(j < e)` gives `f` evaluated at the
`d e` products `x_i y_j`, its specialization to `Fin (d * e) ≃ Fin d × Fin e` being evaluated
there. -/
theorem splitSpecialization_internalComul (d e : ℕ) (f : SymmetricFunction R) :
    splitSpecialization R d e (internalComul R f) =
      aeval (fun p : Fin d × Fin e => (X (Sum.inl p.1) * X (Sum.inr p.2) :
        MvPolynomial (Fin d ⊕ Fin e) R))
        (rename finProdFinEquiv.symm (specialization R (d * e) f)) := by
  have h : (splitSpecialization R d e).comp (internalComul R) =
      (aeval fun p : Fin d × Fin e => (X (Sum.inl p.1) * X (Sum.inr p.2) :
        MvPolynomial (Fin d ⊕ Fin e) R)).comp
        ((rename finProdFinEquiv.symm).comp (specialization R (d * e))) :=
    algHom_ext_of_stableHsymm fun n => by
      simp [splitSpecialization_map_lof_stableCauchy, rename_hsymm]
  exact DFunLike.congr_fun h f

/-- **The internal coproduct of an elementary symmetric function** is the dual Cauchy element:
`δ(e_n) = C′ₙ = ∑_{λ ⊢ n} s_λ ⊗ s_(λᵗ)`. -/
@[simp]
theorem internalComul_of_stableEsymm (n : ℕ) :
    internalComul R (DirectSum.of _ n (stableEsymm R n)) =
      TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableDualCauchy R n) :=
  ext_splitSpecialization R fun d => by
    rw [splitSpecialization_internalComul, splitSpecialization_map_lof_stableDualCauchy]
    simp [rename_esymm]

/-- **The power sums are group-like for the internal coproduct**: `δ(p_n) = p_n ⊗ p_n` for
`n ≠ 0`. -/
@[simp]
theorem internalComul_of_stablePsum {n : ℕ} (hn : n ≠ 0) :
    internalComul R (DirectSum.of _ n (stablePsum R hn)) =
      DirectSum.of _ n (stablePsum R hn) ⊗ₜ[R] DirectSum.of _ n (stablePsum R hn) :=
  ext_splitSpecialization R fun d => by
    simp only [splitSpecialization_internalComul, specialization_of,
      coe_stableSymmetricProj_stablePsum, rename_psum]
    simp [psum, Fintype.sum_prod_type, mul_pow, Finset.sum_mul_sum]

/-- **The internal coproduct is cocommutative**: `δ(x)` is fixed by the swap of the two tensor
factors. -/
@[simp]
theorem comm_internalComul (x : SymmetricFunction R) :
    Algebra.TensorProduct.comm R _ _ (internalComul R x) = internalComul R x := by
  have h : (Algebra.TensorProduct.comm R (SymmetricFunction R) (SymmetricFunction R)).toAlgHom.comp
      (internalComul R) = internalComul R :=
    algHom_ext_of_stableHsymm fun n => by
      -- the swap of `Λ_R ⊗ Λ_R` as an algebra equivalence is the linear swap
      change TensorProduct.comm R _ _ (internalComul R _) = _
      rw [internalComul_of_stableHsymm, ← TensorProduct.map_comm, comm_stableCauchy]
  exact DFunLike.congr_fun h x

/-- On the image of `Λⁿ ⊗ Λⁿ` in `Λ_R ⊗ Λ_R`, `id ⊗ ω` acts through `id ⊗ ωₙ`. -/
private theorem map_omega_map_lof (n : ℕ)
    (t : stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) :
    Algebra.TensorProduct.map (AlgHom.id R _) (omega R).toAlgHom
        (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) t) =
      TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        ((stableOmega R n).toLinearMap.lTensor _ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [omega_of, DirectSum.lof_eq_of]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- **The internal coproduct intertwines `ω` with `id ⊗ ω`**: `(id ⊗ ω)(δ(x)) = δ(ω(x))`. -/
theorem map_omega_internalComul (x : SymmetricFunction R) :
    Algebra.TensorProduct.map (AlgHom.id R _) (omega R).toAlgHom (internalComul R x) =
      internalComul R (omega R x) := by
  have h : (Algebra.TensorProduct.map (AlgHom.id R _) (omega R).toAlgHom).comp (internalComul R) =
      (internalComul R).comp (omega R).toAlgHom :=
    algHom_ext_of_stableHsymm fun n => by
      simp [map_omega_map_lof, omega_of_stableHsymm]
  exact DFunLike.congr_fun h x

/-- Contracting the first factor of an element of `Λ_R ⊗ Λ_R` against the evaluation at the single
variable `1` and specializing to `d` variables is the split specialization to the alphabets `Fin 1`
and `Fin d`, with the letter of `Fin 1` set to `1`. -/
private theorem specialization_lid_map_internalCounit (d : ℕ)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    specialization R d (Algebra.TensorProduct.lid R _
        (Algebra.TensorProduct.map (internalCounit R) (AlgHom.id R _) t)) =
      aeval (Sum.elim (fun _ => 1) X) (splitSpecialization R 1 d t) := by
  have h : ((specialization R d).comp (Algebra.TensorProduct.lid R _).toAlgHom).comp
      (Algebra.TensorProduct.map (internalCounit R) (AlgHom.id R _)) =
      (aeval (Sum.elim (fun _ => 1) X)).comp (splitSpecialization R 1 d) := by
    refine Algebra.TensorProduct.ext' fun a b => ?_
    have h1 : (Sum.elim (fun _ => 1) X : Fin 1 ⊕ Fin d → MvPolynomial (Fin d) R) ∘ Sum.inl =
        algebraMap R (MvPolynomial (Fin d) R) ∘ fun _ => 1 := by
      ext1; simp
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.lid_tmul, splitSpecialization_tmul,
      AlgHom.commutes, map_mul, aeval_rename, h1, aeval_algebraMap_apply, Sum.elim_comp_inr,
      aeval_X_left_apply, internalCounit_apply, Algebra.smul_def]
  exact DFunLike.congr_fun h t

/-- **The left counit law for the internal coproduct**: contracting the first factor of `δ(x)`
against the evaluation at the single variable `1` returns `x`. -/
@[simp]
theorem lid_map_internalCounit_internalComul (x : SymmetricFunction R) :
    Algebra.TensorProduct.lid R _
        (Algebra.TensorProduct.map (internalCounit R) (AlgHom.id R _) (internalComul R x)) = x :=
  ext_specialization fun d => by
    rw [specialization_lid_map_internalCounit, splitSpecialization_internalComul, aeval_rename,
      comp_aeval_apply]
    -- the letter `x_0 y_j` becomes `y_j`: this renames `Fin (1 * d) ≃ Fin 1 × Fin d` onto `Fin d`
    convert rename_specialization (finProdFinEquiv.symm.trans (Equiv.uniqueProd (Fin d) (Fin 1)))
      x using 1
    rw [rename_eq_aeval]
    congr 1
    ext k
    simp

/-- Swapping `r ⊗ a` to `a ⊗ r` and contracting the second factor is contracting the first factor
of `r ⊗ a`. -/
private theorem rid_comm_eq_lid {A : Type*} [Semiring A] [Algebra R A] (t : R ⊗[R] A) :
    Algebra.TensorProduct.rid R R A (Algebra.TensorProduct.comm R R A t) =
      Algebra.TensorProduct.lid R A t := by
  induction t using TensorProduct.inductionOn with
  | tmul a r => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- **The right counit law for the internal coproduct**: contracting the second factor of `δ(x)`
against the evaluation at the single variable `1` returns `x`. -/
@[simp]
theorem rid_map_internalCounit_internalComul (x : SymmetricFunction R) :
    Algebra.TensorProduct.rid R R _
        (Algebra.TensorProduct.map (AlgHom.id R _) (internalCounit R) (internalComul R x)) = x := by
  rw [← comm_internalComul x, ← Algebra.TensorProduct.comm_comp_map_apply, rid_comm_eq_lid,
    lid_map_internalCounit_internalComul]

end CommRing

end SymmetricFunction

end TauCeti
