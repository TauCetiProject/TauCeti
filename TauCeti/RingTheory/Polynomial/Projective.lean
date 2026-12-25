/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Projective.RestrictScalars
public import TauCeti.Algebra.Polynomial.Div
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.Algebra.Module.Projective.Schanuel
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Projectivity of modules over a polynomial ring

## Projectivity under a monic annihilator

Let `A` be a possibly noncommutative ring. An `A[X]`-module annihilated by a monic polynomial
with central coefficients is projective over `A` if it has a projective resolution of length
at most one over `A[X]`. This descent criterion is used for projectivity of cyclotomic
induction bimodules.

Monic division splits multiplication by the annihilator over `A`. The splitting passes to
projective `A[X]`-modules, and turns the first map of the resolution into an `A`-split
injection. No finiteness hypothesis or grading is needed.

## Projectivity of a submodule with projective quotient

Let `R` be a commutative ring and `Q` an `R[X]`-module. The sequence
`0 → R[X] ⊗[R] Q → R[X] ⊗[R] Q → Q → 0`, whose first map is `X ⊗ 1 - 1 ⊗ X`
(`Polynomial.koszulDiff`) and whose second map is multiplication, is exact. So `Q` has a
projective resolution of length one over `R[X]` when it is projective over `R`. By Schanuel's lemma,
a submodule `Λ` of a projective `R[X]`-module `F` is projective over `R[X]` when `F ⧸ Λ` is
projective over `R` (`Polynomial.projective_of_projective_quotient`). By the first part the
converse holds when a monic polynomial kills `F ⧸ Λ`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Lemma 4.18.
-/

public section

noncomputable section

namespace LinearMap

open Polynomial

variable {A M P₀ P₁ : Type*} [Ring A]
  [AddCommGroup M] [Module A[X] M] [Module A M] [IsScalarTower A A[X] M]
  [AddCommGroup P₀] [Module A[X] P₀] [Module A P₀] [IsScalarTower A A[X] P₀]
  [AddCommGroup P₁] [Module A[X] P₁] [Module A P₁] [IsScalarTower A A[X] P₁]

/-- **Monic-annihilator projectivity descent** (Kang–Kashiwara, Lemma 4.18).
An `A[X]`-module with a projective resolution of length at most one, annihilated by a
central monic polynomial, is projective as an `A`-module. The ring `A` may be noncommutative. -/
theorem projective_of_monic_annihilator [Module.Projective A[X] P₀] [Module.Projective A[X] P₁]
    (j : P₁ →ₗ[A[X]] P₀) (π : P₀ →ₗ[A[X]] M)
    (hj : Function.Injective j) (hπ : Function.Surjective π) (hex : Function.Exact j π)
    {p : A[X]} (hp : p.Monic) (hc : ∀ q : A[X], Commute p q)
    (hann : ∀ x : M, p • x = 0) : Module.Projective A M := by
  obtain ⟨l, hl⟩ := hp.exists_leftInverse_mul (fun a => hc (C a))
  obtain ⟨r₁, hr₁⟩ := Module.Projective.exists_leftInverse_smul (P := P₁) p l hl
  -- Multiplication by the annihilator factors through the injective resolution map.
  let a₀ : P₀ →ₗ[A[X]] P₀ :=
    { toFun := fun x => p • x
      map_add' := smul_add p
      map_smul' := fun q x => by
        simp only [RingHom.id_apply, smul_smul, (hc q).eq] }
  let h : P₀ →ₗ[A[X]] P₁ :=
    (LinearEquiv.ofInjective j hj).symm.toLinearMap.comp
      (a₀.codRestrict j.range fun x => (hex (p • x)).mp (by rw [map_smul, hann]))
  have hjh (x : P₀) : j (h x) = p • x := by
    simp only [h, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.ofInjective_symm_apply]
    -- Removing the codomain restriction evaluates the local scalar-multiplication map a₀.
    exact LinearMap.codRestrict_apply j.range a₀ x
  have hhj (x : P₁) : h (j x) = p • x := by
    apply hj
    rw [hjh, map_smul]
  -- The monic-division retraction splits the first map over the coefficient ring.
  let r : P₀ →ₗ[A] P₁ := r₁.comp (h.restrictScalars A)
  have hr : r.comp (j.restrictScalars A) = LinearMap.id := by
    ext x
    exact (congrArg r₁ (hhj x)).trans (hr₁ x)
  have hexA : Function.Exact (j.restrictScalars A) (π.restrictScalars A) := by
    simpa only [LinearMap.coe_restrictScalars] using hex
  let e := (hexA.splitInjectiveEquiv hπ ⟨r, hr⟩).val
  have : Module.Projective A A[X] := .of_basis (Polynomial.basisMonomials A)
  have : Module.Projective A P₀ := Module.Projective.trans A A[X] P₀
  have : Module.Projective A (P₁ × M) := Module.Projective.of_equiv e
  exact Module.Projective.of_split (LinearMap.inr A P₁ M) (LinearMap.snd A P₁ M)
    (LinearMap.snd_comp_inr A P₁ M)

end LinearMap

namespace Polynomial

open TensorProduct

variable {R : Type*} [CommRing R] (Q : Type*) [AddCommGroup Q] [Module R[X] Q] [Module R Q]
  [IsScalarTower R R[X] Q]

variable (R) in
/-- The map `X ⊗ 1 - 1 ⊗ X` on `R[X] ⊗[R] Q`, for an `R[X]`-module `Q`. It is injective, with
cokernel `Q` through the multiplication map `R[X] ⊗[R] Q → Q`. -/
def koszulDiff : R[X] ⊗[R] Q →ₗ[R[X]] R[X] ⊗[R] Q :=
  (X : R[X]) • LinearMap.id - ((LinearMap.lsmul R[X] Q X).restrictScalars R).baseChange R[X]

variable {Q}

@[simp]
theorem koszulDiff_tmul (p : R[X]) (q : Q) :
    koszulDiff R Q (p ⊗ₜ q) = (X * p) ⊗ₜ q - p ⊗ₜ ((X : R[X]) • q) := by
  simp [koszulDiff, smul_tmul']

/-- The map `X ⊗ 1 - 1 ⊗ X` on `R[X] ⊗[R] Q` is injective. -/
theorem koszulDiff_injective : Function.Injective (koszulDiff R Q) := by
  let e : R[X] ⊗[R] Q ≃ₗ[R] ℕ →₀ Q := equivFinsuppOfBasisLeft (Polynomial.basisMonomials R)
  have he (p : R[X]) (q : Q) (n : ℕ) : e (p ⊗ₜ q) n = p.coeff n • q :=
    equivFinsuppOfBasisLeft_apply_tmul_apply _ p q n
  -- Compare coefficients in degree `n + 1`.
  have hcoeff (z : R[X] ⊗[R] Q) (n : ℕ) :
      e (koszulDiff R Q z) (n + 1) = e z n - (X : R[X]) • e z (n + 1) := by
    induction z with
    | tmul p q => simp [he, smul_comm (X : R[X])]
    | add x y hx hy => simp [hx, hy, add_sub_add_comm]
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  have hstep (n : ℕ) : e z n = (X : R[X]) • e z (n + 1) := by
    have h := hcoeff z n
    rwa [hz, map_zero, zero_apply, eq_comm, sub_eq_zero] at h
  have hpow (k n : ℕ) : e z n = (X ^ k : R[X]) • e z (n + k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [ih, hstep, smul_smul, ← pow_succ, add_assoc]
  refine e.map_eq_zero_iff.mp (Finsupp.ext fun n ↦ ?_)
  obtain ⟨m, hm⟩ := (e z).support.exists_nat_subset_range
  have h : e z (n + m) = 0 := Finsupp.notMem_support_iff.mp fun h ↦ by simpa using hm h
  rw [hpow m n, h, smul_zero, zero_apply]

/-- The image of `X ⊗ 1 - 1 ⊗ X` is the kernel of the multiplication map `R[X] ⊗[R] Q → Q`. -/
theorem range_koszulDiff : LinearMap.range (koszulDiff R Q) =
    LinearMap.ker ((LinearMap.id : Q →ₗ[R] Q).liftBaseChange R[X]) := by
  refine le_antisymm (LinearMap.range_le_ker_iff.mpr
    (TensorProduct.AlgebraTensorModule.curry_injective <| LinearMap.ext₂ fun p q ↦ by
      simp [mul_smul, smul_comm p])) fun x hx ↦ ?_
  set S := LinearMap.range (koszulDiff R Q)
  have hS (p : R[X]) (q : Q) : p ⊗ₜ q - (1 : R[X]) ⊗ₜ (p • q) ∈ S := by
    induction p using Polynomial.induction_on generalizing q with
    | C a =>
      rw [← algebraMap_eq, algebraMap_smul, tmul_smul, smul_tmul', ← Algebra.algebraMap_eq_smul_one,
        sub_self]
      exact S.zero_mem
    | add p p' hp hp' =>
      simpa [add_tmul, add_smul, tmul_add, add_sub_add_comm] using add_mem (hp q) (hp' q)
    | monomial n a h =>
      have h := add_mem (LinearMap.mem_range_self (koszulDiff R Q) ((C a * X ^ n) ⊗ₜ q))
        (h ((X : R[X]) • q))
      rwa [koszulDiff_tmul, sub_add_sub_cancel, smul_smul, mul_comm X, mul_assoc, ← pow_succ] at h
  have hsub (x : R[X] ⊗[R] Q) :
      x - 1 ⊗ₜ ((LinearMap.id : Q →ₗ[R] Q).liftBaseChange R[X] x) ∈ S := by
    induction x with
    | tmul p q => simpa using hS p q
    | add x y hx hy => simpa [tmul_add, add_sub_add_comm] using add_mem hx hy
  simpa [LinearMap.mem_ker.mp hx] using hsub x

/-- The multiplication map `R[X] ⊗[R] Q → Q` is surjective. -/
theorem liftBaseChange_id_surjective :
    Function.Surjective ((LinearMap.id : Q →ₗ[R] Q).liftBaseChange R[X]) :=
  fun q ↦ ⟨1 ⊗ₜ q, by simp⟩

variable (R Q) in
/-- An `R[X]`-module that is finitely presented over `R` is finitely presented over `R[X]`. -/
theorem finitePresentation_of_finitePresentation [Module.FinitePresentation R Q] :
    Module.FinitePresentation R[X] Q :=
  Module.finitePresentation_of_surjective _ liftBaseChange_id_surjective (by
    rw [← range_koszulDiff, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _)

/-- **Projectivity of a submodule with projective quotient.** Let `F` be a projective
`R[X]`-module and `Λ ⊆ F` a submodule. If `F ⧸ Λ` is projective over `R`, then `Λ` is projective
over `R[X]`. -/
theorem projective_of_projective_quotient {F : Type*} [AddCommGroup F] [Module R[X] F]
    [Module R F] [IsScalarTower R R[X] F] [Module.Projective R[X] F] (Λ : Submodule R[X] F)
    [Module.Projective R (F ⧸ Λ)] : Module.Projective R[X] Λ := by
  have : Module.Projective R[X]
      (LinearMap.ker ((LinearMap.id : (F ⧸ Λ) →ₗ[R] F ⧸ Λ).liftBaseChange R[X])) :=
    .of_equiv ((LinearEquiv.ofInjective _ koszulDiff_injective).trans
      (LinearEquiv.ofEq _ _ range_koszulDiff))
  have := Λ.mkQ.projective_ker_of_projective_ker Λ.mkQ_surjective _
    (liftBaseChange_id_surjective (R := R))
  exact .of_equiv (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ Λ))

end Polynomial
