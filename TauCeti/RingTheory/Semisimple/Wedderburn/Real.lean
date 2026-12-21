/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.Algebra.CentralSimple.RealClosed
import TauCeti.FieldTheory.RealClosure.Complexification
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Algebra.Ring.Pi

/-!
# The Artin–Wedderburn theorem over the real numbers

A finite-dimensional semisimple real algebra is a finite product of matrix algebras over
finite-dimensional real division algebras (Mathlib's
`IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite`), and by Frobenius' theorem each
such division algebra is `ℝ`, `ℂ` or the quaternions `ℍ[ℝ]`
(`TauCeti.nonempty_algEquiv_self_or_quadraticAlgebra_or_quaternion`, with the complexification
`ℝ[i]` identified with `ℂ` by `QuadraticAlgebra.equivComplex`). Sorting the blocks by the type of
their coefficients gives

`E ≃ₐ[ℝ] ∏ᵢ M_{rᵢ}(ℝ) × ∏ⱼ M_{cⱼ}(ℂ) × ∏ₖ M_{hₖ}(ℍ)`

with positive block sizes
(`IsSemisimpleRing.exists_algEquiv_prod_pi_matrix_real_complex_quaternion`).
This is the shape in which positive involutions on such algebras, for instance the Rosati
involution on `ℝ ⊗_ℚ End⁰(A)` for a polarized abelian variety `A`, are put in normal form.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, GTM 131, §3 (Artin–Wedderburn) and §13
  (Frobenius' theorem).
* D. Mumford, *Abelian varieties*, §21.
-/

public section

open scoped Quaternion

universe u

namespace IsSemisimpleRing

/-- **The Artin–Wedderburn theorem over `ℝ`.** A finite-dimensional semisimple real algebra is
isomorphic to a product of a family of real matrix algebras, a family of complex matrix algebras
and a family of quaternionic matrix algebras, all of positive size. -/
theorem exists_algEquiv_prod_pi_matrix_real_complex_quaternion (E : Type u) [Ring E]
    [Algebra ℝ E] [Module.Finite ℝ E] [IsSemisimpleRing E] :
    ∃ (nR nC nH : ℕ) (dR : Fin nR → ℕ) (dC : Fin nC → ℕ) (dH : Fin nH → ℕ),
      (∀ i, 0 < dR i) ∧ (∀ i, 0 < dC i) ∧ (∀ i, 0 < dH i) ∧
      Nonempty (E ≃ₐ[ℝ]
        ((∀ i : Fin nR, Matrix (Fin (dR i)) (Fin (dR i)) ℝ) ×
          (∀ i : Fin nC, Matrix (Fin (dC i)) (Fin (dC i)) ℂ) ×
          (∀ i : Fin nH, Matrix (Fin (dH i)) (Fin (dH i)) ℍ[ℝ]))) := by
  classical
  obtain ⟨n, D, d, _, _, _, hd, ⟨e₀⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite ℝ E
  -- Sort the blocks: real coefficients, then complex ones, then the remaining quaternionic ones.
  let pR : Fin n → Prop := fun i ↦ Nonempty (D i ≃ₐ[ℝ] ℝ)
  let pC : {i // ¬pR i} → Prop := fun i ↦ Nonempty (D i ≃ₐ[ℝ] ℂ)
  let ιR := {i // pR i}
  let ιC := {j // pC j}
  let ιH := {j // ¬pC j}
  have hH (j : ιH) : Nonempty (D j.val.val ≃ₐ[ℝ] ℍ[ℝ]) :=
    ((TauCeti.nonempty_algEquiv_self_or_quadraticAlgebra_or_quaternion ℝ _).resolve_left
      j.val.property).resolve_left fun ⟨e⟩ ↦ j.property ⟨e.trans QuadraticAlgebra.equivComplex⟩
  let σ : Fin n ≃ ιR ⊕ (ιC ⊕ ιH) :=
    (Equiv.sumCompl pR).symm.trans ((Equiv.refl ιR).sumCongr (Equiv.sumCompl pC).symm)
  let M : Fin n → Type u := fun i ↦ Matrix (Fin (d i)) (Fin (d i)) (D i)
  -- Reindex the product along `σ` and split it along the two sums.
  let e₁ : (∀ i, M i) ≃ₐ[ℝ] (∀ a : ιR, M (σ.symm (.inl a))) ×
      (∀ c : ιC, M (σ.symm (.inr (.inl c)))) × (∀ h : ιH, M (σ.symm (.inr (.inr h)))) :=
    (AlgEquiv.piCongrLeft' ℝ M σ).trans <|
      (AlgEquiv.ofCommutes (RingEquiv.sumPiEquivProdPi fun s ↦ M (σ.symm s))
        fun _ ↦ by rw [RingEquiv.sumPiEquivProdPi_apply]; rfl).trans <|
      AlgEquiv.prodCongr AlgEquiv.refl
        (AlgEquiv.ofCommutes (RingEquiv.sumPiEquivProdPi fun s ↦ M (σ.symm (.inr s)))
          fun _ ↦ by rw [RingEquiv.sumPiEquivProdPi_apply]; rfl)
  -- Index each family by `Fin` and identify each coefficient ring with `ℝ`, `ℂ` or `ℍ[ℝ]`.
  let fR := Fintype.equivFin ιR
  let fC := Fintype.equivFin ιC
  let fH := Fintype.equivFin ιH
  let gR : (∀ a : ιR, M (σ.symm (.inl a))) ≃ₐ[ℝ]
      ∀ k, Matrix (Fin (d (fR.symm k).val)) (Fin (d (fR.symm k).val)) ℝ :=
    (AlgEquiv.piCongrLeft' ℝ (fun a : ιR ↦ M (σ.symm (.inl a))) fR).trans
      (AlgEquiv.piCongrRight fun k ↦ (Classical.choice (fR.symm k).property).mapMatrix)
  let gC : (∀ c : ιC, M (σ.symm (.inr (.inl c)))) ≃ₐ[ℝ]
      ∀ k, Matrix (Fin (d (fC.symm k).val.val)) (Fin (d (fC.symm k).val.val)) ℂ :=
    (AlgEquiv.piCongrLeft' ℝ (fun c : ιC ↦ M (σ.symm (.inr (.inl c)))) fC).trans
      (AlgEquiv.piCongrRight fun k ↦ (Classical.choice (fC.symm k).property).mapMatrix)
  let gH : (∀ h : ιH, M (σ.symm (.inr (.inr h)))) ≃ₐ[ℝ]
      ∀ k, Matrix (Fin (d (fH.symm k).val.val)) (Fin (d (fH.symm k).val.val)) ℍ[ℝ] :=
    (AlgEquiv.piCongrLeft' ℝ (fun h : ιH ↦ M (σ.symm (.inr (.inr h)))) fH).trans
      (AlgEquiv.piCongrRight fun k ↦ (Classical.choice (hH (fH.symm k))).mapMatrix)
  exact ⟨_, _, _, _, _, _, fun _ ↦ Nat.pos_of_neZero _, fun _ ↦ Nat.pos_of_neZero _,
    fun _ ↦ Nat.pos_of_neZero _, ⟨e₀.trans (e₁.trans (gR.prodCongr (gC.prodCongr gH)))⟩⟩

end IsSemisimpleRing
