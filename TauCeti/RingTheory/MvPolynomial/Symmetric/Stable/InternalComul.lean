/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy.Basic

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

In three alphabets `x`, `y`, `z`, applying `δ` to either factor of `δ(f)` evaluates `f` at the
triple products `x_a y_b z_c`, so `δ` is coassociative; these three-alphabet specializations
determine an element of `Λ_R ⊗ (Λ_R ⊗ Λ_R)` (`TauCeti.SymmetricFunction.ext_splitSpecialization₃`).
Likewise `(Δ ⊗ id)(δ(f))` evaluates `f` at the union of the products `x_a z_c` and `y_b z_c`,
which is what `δ ⊗ δ` applied to `Δ(f)` gives once the two factors in the alphabet `z` are
multiplied: `δ` distributes over `Δ`, as the product of a sum of two alphabets with a third is
the sum of the two products. Together with cocommutativity and the counit laws, coassociativity
gives all the laws of a cocommutative coalgebra for `δ` and the evaluation at `1`.

## Main definitions

* `TauCeti.SymmetricFunction.internalComul R`: the internal coproduct `δ`, with `δ(h_n) = Cₙ`.
* `TauCeti.SymmetricFunction.internalCounit R`: the evaluation at the single variable `1`.

## Main results

* `TauCeti.SymmetricFunction.internalComul_of_stableHsymm`: `δ(h_n) = Cₙ`.
* `TauCeti.SymmetricFunction.splitSpecialization_internalComul`: in two alphabets, `δ(f)` is `f`
  evaluated at the products `x_i y_j`.
* `TauCeti.SymmetricFunction.internalComul_of_stableEsymm`: `δ(e_n) = C′ₙ`.
* `TauCeti.SymmetricFunction.internalComul_of_stablePsum`: `δ(p_n) = p_n ⊗ p_n`.
* `TauCeti.SymmetricFunction.internalComul_of_stablePsumPart`: `δ(p_μ) = p_μ ⊗ p_μ`.
* `TauCeti.SymmetricFunction.internalComul_of_mem_range_map_lof`: `δ` sends `Λⁿ` into
  `Λⁿ ⊗ Λⁿ`.
* `TauCeti.SymmetricFunction.comm_internalComul`: `δ` is cocommutative.
* `TauCeti.SymmetricFunction.map_omega_internalComul`: `(id ⊗ ω) ∘ δ = δ ∘ ω`.
* `TauCeti.SymmetricFunction.lid_map_internalCounit_internalComul`,
  `TauCeti.SymmetricFunction.rid_map_internalCounit_internalComul`: the two counit laws for the
  evaluation at the single variable `1`.
* `TauCeti.SymmetricFunction.splitSpecialization₃_assoc_rTensor_internalComul`,
  `TauCeti.SymmetricFunction.splitSpecialization₃_lTensor_internalComul`: in three alphabets,
  applying `δ` to the first or the last factor replaces two alphabets by their products.
* `TauCeti.SymmetricFunction.assoc_rTensor_internalComul_internalComul`: `δ` is coassociative.
* `TauCeti.SymmetricFunction.rTensor_comul_internalComul`: `δ` distributes over `Δ`,
  `(Δ ⊗ id) ∘ δ = (id ⊗ id ⊗ m) ∘ (id ⊗ τ ⊗ id) ∘ (δ ⊗ δ) ∘ Δ`.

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

/-- **The power-sum products are group-like for the internal coproduct**: `δ(p_μ) = p_μ ⊗ p_μ`
for every partition `μ`, as `p_μ` is the product of the power sums of its parts. -/
@[simp]
theorem internalComul_of_stablePsumPart {n : ℕ} (μ : n.Partition) :
    internalComul R (DirectSum.of _ n (stablePsumPart R μ)) =
      DirectSum.of _ n (stablePsumPart R μ) ⊗ₜ[R] DirectSum.of _ n (stablePsumPart R μ) := by
  -- `x ↦ x ⊗ x` is multiplicative; the right side is its value at `p_μ`
  let sq : SymmetricFunction R →* SymmetricFunction R ⊗[R] SymmetricFunction R :=
    { toFun x := x ⊗ₜ x
      map_one' := Algebra.TensorProduct.one_def.symm
      map_mul' x y := (Algebra.TensorProduct.tmul_mul_tmul x y x y).symm }
  change _ = sq _
  rw [of_stablePsumPart, map_multiset_prod, map_multiset_prod, Multiset.map_pmap,
    Multiset.map_pmap]
  exact congrArg _ (Multiset.pmap_congr _ fun i _ _ _ => internalComul_of_stablePsum _)

/-- The image of `Λᵃ ⊗ Λᵃ` times the image of `Λᵇ ⊗ Λᵇ` lies in the image of
`Λ^(a + b) ⊗ Λ^(a + b)` in `Λ_R ⊗ Λ_R`. -/
private theorem mul_mem_range_map_lof {a b : ℕ} {x y : SymmetricFunction R ⊗[R] SymmetricFunction R}
    (hx : x ∈ LinearMap.range
      (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) a)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) a)))
    (hy : y ∈ LinearMap.range
      (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) b)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) b))) :
    x * y ∈ LinearMap.range
      (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + b))
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + b))) := by
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  induction s using TensorProduct.inductionOn with
  | add s s' hs hs' => rw [map_add, add_mul]; exact add_mem hs hs'
  | tmul u v =>
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' => rw [map_add, mul_add]; exact add_mem ht ht'
    | tmul u' v' =>
      exact ⟨stableSymmetricMul R a b u u' ⊗ₜ stableSymmetricMul R a b v v', by
        simp [DirectSum.lof_eq_of, DirectSum.of_mul_of]⟩

/-- **The internal coproduct preserves degrees**: for `f` of degree `n`, `δ(f)` lies in the image
of `Λⁿ ⊗ Λⁿ` in `Λ_R ⊗ Λ_R`. It holds for the products `h_μ`, as `δ(h_m)` is the Cauchy element
of `Λᵐ ⊗ Λᵐ`, and these span the symmetric functions of degree `n`. -/
theorem internalComul_of_mem_range_map_lof (n : ℕ) (f : stableSymmetricSubmodule R n) :
    internalComul R (DirectSum.of _ n f) ∈ LinearMap.range
      (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)) := by
  have hprod (s : Multiset ℕ) : internalComul R
      (s.map fun i => DirectSum.of _ i (stableHsymm R i)).prod ∈ LinearMap.range
        (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) s.sum)
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) s.sum)) := by
    induction s using Multiset.induction_on with
    | empty =>
      have h1 : TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) 0)
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) 0)
          (stableSymmetricOne R ⊗ₜ stableSymmetricOne R) = internalComul R 1 := by
        rw [TensorProduct.map_tmul, DirectSum.lof_eq_of, of_stableSymmetricOne, map_one,
          Algebra.TensorProduct.one_def]
      exact ⟨_, h1⟩
    | cons i s hs =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Multiset.sum_cons]
      exact mul_mem_range_map_lof ⟨_, (internalComul_of_stableHsymm i).symm⟩ hs
  have hspan := ((sum_tmul_eq_stableCauchy_iff _ _).1
    (stableCauchy_eq_sum_stableHsymmPart_tmul_stableMsymm (R := R) (n := n)).symm).1.2
  have h : (⊤ : Submodule R (stableSymmetricSubmodule R n)) ≤ (LinearMap.range
      (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n))).comap
      ((internalComul R).toLinearMap ∘ₗ DirectSum.lof R ℕ _ n) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨μ, rfl⟩
    have hμ := hprod μ.parts
    rw [μ.parts_sum, ← of_stableHsymmPart] at hμ
    simpa [DirectSum.lof_eq_of] using hμ
  simpa [DirectSum.lof_eq_of] using h (Submodule.mem_top (x := f))

/-- **The internal coproduct is cocommutative**: `δ(x)` is fixed by the swap of the two tensor
factors. -/
@[simp]
theorem comm_internalComul (x : SymmetricFunction R) :
    Algebra.TensorProduct.comm R _ _ (internalComul R x) = internalComul R x := by
  have h : (Algebra.TensorProduct.comm R (SymmetricFunction R) (SymmetricFunction R)).toAlgHom.comp
      (internalComul R) = internalComul R :=
    algHom_ext_of_stableHsymm fun n => by
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← AlgEquiv.toLinearEquiv_apply,
        Algebra.TensorProduct.comm_toLinearEquiv, internalComul_of_stableHsymm,
        ← TensorProduct.map_comm, comm_stableCauchy]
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

/-- **The right counit law for the internal coproduct**: contracting the second factor of `δ(x)`
against the evaluation at the single variable `1` returns `x`. -/
@[simp]
theorem rid_map_internalCounit_internalComul (x : SymmetricFunction R) :
    Algebra.TensorProduct.rid R R _
        (Algebra.TensorProduct.map (AlgHom.id R _) (internalCounit R) (internalComul R x)) = x := by
  rw [← comm_internalComul x, ← Algebra.TensorProduct.comm_comp_map_apply]
  -- Mathlib's `TensorProduct.rid_comm`, read through the linear equivalences underlying the
  -- algebra equivalences `rid`, `comm` and `lid`
  simpa only [← AlgEquiv.toLinearEquiv_apply, Algebra.TensorProduct.rid_toLinearEquiv,
    TensorProduct.AlgebraTensorModule.rid_eq_rid, Algebra.TensorProduct.comm_toLinearEquiv,
    TensorProduct.rid_comm, Algebra.TensorProduct.lid_toLinearEquiv] using
    lid_map_internalCounit_internalComul x

/-! ### Coassociativity and distributivity over `Δ` -/

/-- **The internal coproduct of the first factor in three alphabets**: specializing
`(δ ⊗ id)(t)`, reassociated, to the alphabets `x = (x_a)_(a < d)`, `y = (y_b)_(b < e)` and
`z = (z_c)_(c < f)` gives `t` specialized to the alphabet of the `d e` products `x_a y_b`, indexed
by `Fin (d * e) ≃ Fin d × Fin e`, and the alphabet `z`. -/
theorem splitSpecialization₃_assoc_rTensor_internalComul (d e f : ℕ)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    splitSpecialization₃ R d e f (TensorProduct.assoc R _ _ _
        ((internalComul R).toLinearMap.rTensor _ t)) =
      aeval (Sum.elim (fun k : Fin (d * e) => (X (Sum.inl (finProdFinEquiv.symm k).1) *
          X (Sum.inr (Sum.inl (finProdFinEquiv.symm k).2)) :
            MvPolynomial (Fin d ⊕ (Fin e ⊕ Fin f)) R))
        fun c => X (Sum.inr (Sum.inr c)))
        (splitSpecialization R (d * e) f t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    simp [splitSpecialization₃_assoc_tmul, splitSpecialization_internalComul, comp_aeval_apply,
      rename_eq_aeval, Function.comp_def]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- **The internal coproduct of the last factor in three alphabets**: specializing `(id ⊗ δ)(t)` to
the alphabets `x = (x_a)_(a < d)`, `y = (y_b)_(b < e)` and `z = (z_c)_(c < f)` gives `t`
specialized to the alphabet `x` and the alphabet of the `e f` products `y_b z_c`, indexed by
`Fin (e * f) ≃ Fin e × Fin f`. -/
theorem splitSpecialization₃_lTensor_internalComul (d e f : ℕ)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    splitSpecialization₃ R d e f ((internalComul R).toLinearMap.lTensor _ t) =
      aeval (Sum.elim (fun a => X (Sum.inl a)) fun k : Fin (e * f) =>
        (X (Sum.inr (Sum.inl (finProdFinEquiv.symm k).1)) *
          X (Sum.inr (Sum.inr (finProdFinEquiv.symm k).2)) :
            MvPolynomial (Fin d ⊕ (Fin e ⊕ Fin f)) R))
        (splitSpecialization R d (e * f) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    simp [splitSpecialization_internalComul, comp_aeval_apply, rename_eq_aeval, Function.comp_def]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- **The internal coproduct is coassociative**: `(δ ⊗ id) ∘ δ = (id ⊗ δ) ∘ δ` up to the
reassociation `(Λ_R ⊗ Λ_R) ⊗ Λ_R ≃ Λ_R ⊗ (Λ_R ⊗ Λ_R)`, the form of Mathlib's
`Coalgebra.coassoc_apply`. In three alphabets both sides evaluate a symmetric function at the
triple products `x_a y_b z_c`. -/
@[simp]
theorem assoc_rTensor_internalComul_internalComul (x : SymmetricFunction R) :
    TensorProduct.assoc R _ _ _ ((internalComul R).toLinearMap.rTensor _ (internalComul R x)) =
      (internalComul R).toLinearMap.lTensor _ (internalComul R x) :=
  ext_splitSpecialization₃ R fun d => by
    rw [splitSpecialization₃_assoc_rTensor_internalComul,
      splitSpecialization₃_lTensor_internalComul, splitSpecialization_internalComul,
      splitSpecialization_internalComul, aeval_rename, aeval_rename, comp_aeval_apply,
      comp_aeval_apply]
    -- number the triple products `x_a y_b z_c` by `Fin (d * (d * d))` on both sides
    rw [← rename_specialization (finProdFinEquiv.symm.trans
      (((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans ((Equiv.prodAssoc _ _ _).symm.trans
        ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)))) x, aeval_rename]
    refine congrArg (aeval · _) (funext fun k => ?_)
    obtain ⟨⟨a, k⟩, rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp [mul_assoc, -finProdFinEquiv_symm_apply]

/-- The three-alphabet specialization of the rearrangement `(a ⊗ b) ⊗ (c ⊗ d) ↦ a ⊗ (c ⊗ b d)`
of `s ⊗ u`: the factors `a` and `c` go to the alphabets `x` and `y`, and both `b` and `d` to the
alphabet `z`. -/
private theorem splitSpecialization₃_distrib_tmul (d e f : ℕ)
    (s u : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    splitSpecialization₃ R d e f (TensorProduct.assoc R _ _ _
        ((LinearMap.mul' R (SymmetricFunction R)).lTensor _
          (TensorProduct.tensorTensorTensorComm R _ _ _ _ (s ⊗ₜ u)))) =
      rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) (splitSpecialization R d f s) *
        rename (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr))
          (splitSpecialization R e f u) := by
  induction s using TensorProduct.inductionOn with
  | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, hs, hs', add_mul]
  | tmul a b =>
    induction u using TensorProduct.inductionOn with
    | add u u' hu hu' => simp only [TensorProduct.tmul_add, map_add, hu, hu', mul_add]
    | tmul c c' =>
      simp only [TensorProduct.tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, TensorProduct.assoc_tmul, splitSpecialization₃_tmul,
        splitSpecialization_tmul, map_mul, rename_rename]
      simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
      ring

/-- In three alphabets, `(id ⊗ id ⊗ m) ∘ (id ⊗ τ ⊗ id) ∘ (δ ⊗ δ)` evaluates the first factor at
the products `x_a z_c` and the second at the products `y_b z_c`. -/
private theorem splitSpecialization₃_distrib_map_internalComul (d e f : ℕ)
    (w : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    splitSpecialization₃ R d e f (TensorProduct.assoc R _ _ _
        ((LinearMap.mul' R (SymmetricFunction R)).lTensor _
          (TensorProduct.tensorTensorTensorComm R _ _ _ _
            (TensorProduct.map (internalComul R).toLinearMap (internalComul R).toLinearMap w)))) =
      aeval (Sum.elim (fun k : Fin (d * f) => (X (Sum.inl (finProdFinEquiv.symm k).1) *
          X (Sum.inr (Sum.inr (finProdFinEquiv.symm k).2)) :
            MvPolynomial (Fin d ⊕ (Fin e ⊕ Fin f)) R))
        fun k : Fin (e * f) => X (Sum.inr (Sum.inl (finProdFinEquiv.symm k).1)) *
          X (Sum.inr (Sum.inr (finProdFinEquiv.symm k).2)))
        (splitSpecialization R (d * f) (e * f) w) := by
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => simp only [map_add, hw, hw']
  | tmul a b =>
    rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      splitSpecialization₃_distrib_tmul,
      splitSpecialization_internalComul, splitSpecialization_internalComul,
      splitSpecialization_tmul, map_mul]
    simp [comp_aeval_apply, rename_eq_aeval, Function.comp_def]

/-- **The internal coproduct distributes over the comultiplication**:
`(Δ ⊗ id) ∘ δ = (id ⊗ id ⊗ m) ∘ (id ⊗ τ ⊗ id) ∘ (δ ⊗ δ) ∘ Δ`, where `m` is the multiplication
of `Λ_R` and `τ` swaps the two middle factors of `(Λ_R ⊗ Λ_R) ⊗ (Λ_R ⊗ Λ_R)`. In three alphabets
both sides evaluate a symmetric function at the union of the products `x_a z_c` and `y_b z_c`:
the product of the sum of two alphabets with a third is the sum of the two products. -/
theorem rTensor_comul_internalComul (x : SymmetricFunction R) :
    (Coalgebra.comul (R := R) (A := SymmetricFunction R)).rTensor _ (internalComul R x) =
      (LinearMap.mul' R (SymmetricFunction R)).lTensor _
        (TensorProduct.tensorTensorTensorComm R _ _ _ _
          (TensorProduct.map (internalComul R).toLinearMap (internalComul R).toLinearMap
            (Coalgebra.comul x))) := by
  refine (TensorProduct.assoc R _ _ _).injective (ext_splitSpecialization₃ R fun d => ?_)
  rw [splitSpecialization₃_assoc_rTensor_comul,
    splitSpecialization₃_distrib_map_internalComul,
    splitSpecialization_internalComul, splitSpecialization_comul, aeval_rename,
    comp_aeval_apply, aeval_rename]
  -- number the letters `x_a z_c` and `y_b z_c` by `Fin (d * d + d * d)` on both sides
  rw [← rename_specialization (finSumFinEquiv.symm.trans
    ((finProdFinEquiv.symm.sumCongr finProdFinEquiv.symm).trans
      ((Equiv.sumProdDistrib _ _ _).symm.trans
        ((finSumFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)))) x, aeval_rename]
  refine congrArg (aeval · _) (funext fun k => ?_)
  obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective k
  rcases k with k | k <;> obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective k <;>
    simp [-finProdFinEquiv_symm_apply, -finSumFinEquiv_apply_right]

end CommRing

end SymmetricFunction

end TauCeti
