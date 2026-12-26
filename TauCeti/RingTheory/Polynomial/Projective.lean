/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Projective.RestrictScalars
public import TauCeti.Algebra.Polynomial.Div
public import TauCeti.LinearAlgebra.TensorProduct.KoszulDiff
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.LinearAlgebra.LinearMap.BaseChange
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
(`TauCeti.koszulDiff`) and whose second map is multiplication, is exact. So `Q` has a
projective resolution of length one over `R[X]` when it is projective over `R`. By Schanuel's lemma,
a submodule `Λ` of a projective `R[X]`-module `F` is projective over `R[X]` when `F ⧸ Λ` is
projective over `R` (`TauCeti.Polynomial.projective_of_projective_quotient`). By the first part the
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

namespace TauCeti.Polynomial

open _root_.Polynomial TensorProduct

variable {R : Type*} [CommRing R] {Q : Type*} [AddCommGroup Q] [Module R[X] Q] [Module R Q]
  [IsScalarTower R R[X] Q]

/-- The map `X ⊗ 1 - 1 ⊗ X` on `R[X] ⊗[R] Q` is injective. -/
theorem koszulDiff_injective : Function.Injective (koszulDiff R (X : R[X]) Q) := by
  let e : R[X] ⊗[R] Q ≃ₗ[R] ℕ →₀ Q := equivFinsuppOfBasisLeft (Polynomial.basisMonomials R)
  have he (p : R[X]) (q : Q) (n : ℕ) : e (p ⊗ₜ q) n = p.coeff n • q :=
    equivFinsuppOfBasisLeft_apply_tmul_apply _ p q n
  -- Compare coefficients in degree `n + 1`.
  have hcoeff (z : R[X] ⊗[R] Q) (n : ℕ) :
      e (koszulDiff R X Q z) (n + 1) = e z n - (X : R[X]) • e z (n + 1) := by
    induction z with
    | tmul p q => simp [he, smul_comm (X : R[X])]
    | add x y hx hy => simp [hx, hy, add_sub_add_comm]
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  have hstep (n : ℕ) : e z n = (X : R[X]) • e z (n + 1) :=
    sub_eq_zero.mp (by simpa [hz] using (hcoeff z n).symm)
  have hpow (k n : ℕ) : e z n = (X ^ k : R[X]) • e z (n + k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [ih, hstep, smul_smul, ← pow_succ, add_assoc]
  refine e.map_eq_zero_iff.mp (Finsupp.ext fun n ↦ ?_)
  obtain ⟨m, hm⟩ := (e z).support.exists_nat_subset_range
  have h : e z (n + m) = 0 := Finsupp.notMem_support_iff.mp fun h ↦ by simpa using hm h
  rw [hpow m n, h, smul_zero, zero_apply]

/-- The image of `X ⊗ 1 - 1 ⊗ X` is the kernel of the multiplication map `R[X] ⊗[R] Q → Q`. -/
theorem range_koszulDiff : LinearMap.range (koszulDiff R (X : R[X]) Q) =
    LinearMap.ker ((LinearMap.id : Q →ₗ[R] Q).liftBaseChange R[X]) :=
  range_koszulDiff_eq_ker fun p q ↦ by
    simpa using aeval_tmul_sub_mem_range_koszulDiff (z := (X : R[X])) p q

variable (R Q) in
/-- An `R[X]`-module that is finitely presented over `R` is finitely presented over `R[X]`. -/
theorem _root_.Module.FinitePresentation.polynomial_of_finitePresentation
    [Module.FinitePresentation R Q] : Module.FinitePresentation R[X] Q :=
  Module.finitePresentation_of_surjective _
    (LinearMap.liftBaseChange_surjective R[X] (l := (LinearMap.id : Q →ₗ[R] Q))
      Function.surjective_id) (by
    rw [← range_koszulDiff, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _)

/-- **Projectivity of a submodule with projective quotient.** Let `F` be a projective
`R[X]`-module and `Λ ⊆ F` a submodule. If `F ⧸ Λ` is projective over `R`, then `Λ` is projective
over `R[X]`. -/
theorem projective_of_projective_quotient {F : Type*} [AddCommGroup F] [Module R[X] F]
    [Module R F] [IsScalarTower R R[X] F] [Module.Projective R[X] F] (Λ : Submodule R[X] F)
    [Module.Projective R (F ⧸ Λ)] : Module.Projective R[X] Λ :=
  projective_of_koszulDiff_injective koszulDiff_injective range_koszulDiff

end TauCeti.Polynomial
