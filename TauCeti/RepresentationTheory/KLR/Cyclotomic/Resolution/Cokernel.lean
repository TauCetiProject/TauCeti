/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Annihilator

/-!
# The polynomial cokernel of cyclotomic induction

The cyclotomic algebra on `n + 1` strands is a module over the polynomial ring of the
opposite cyclotomic algebra on the first `n` strands: coefficients multiply on the right
through block placement, and the variable multiplies by the last dot. The projection from
the initial-block partial quotient is linear for these scalars. Its kernel is exactly the
image of the cyclotomic resolution differential, giving a polynomial-linear identification
of the cokernel with the cyclotomic algebra.

This identification connects the polynomial presentation to the module whose projectivity
is needed for cyclotomic induction. The cokernel has a central monic annihilator, without
assuming injectivity of the differential or projectivity of either presenting term.
All statements hold over arbitrary commutative coefficient rings and for all parameters.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, (4.11), Theorem 4.15 and Lemmas 4.18–4.19.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open Polynomial QuiverHeckeAlgebra MulOpposite

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (n : ℕ)

private def inductionPolynomialAction :
    Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ →+*
      (CyclotomicQuiverHeckeAlgebra P (n + 1) Λ)ᵐᵒᵖ :=
  eval₂RingHom' (initialBlockMap P Λ n (n + 1) (by omega)).toRingHom.op
    (op (mkAlgHom (y (⟨n, by omega⟩ : Fin (n + 1))))) fun z => by
      have hc := commute_initialBlockMap_mkAlgHom_blockMap (P := P) (Λ := Λ) (n := n)
        (b := n) (n' := 1) (m := n + 1) (by omega) (by omega) le_rfl z.unop (y 0)
      simpa [blockMap_y] using hc.op

/-- Polynomial scalars on the cyclotomic induction target. Coefficients act from the first
`n` strands on the right, and the variable acts by the last dot. -/
@[instance_reducible]
def inductionPolynomialModule :
    Module (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) :=
  Module.compHom _ (inductionPolynomialAction P Λ n)

private theorem inductionPolynomialModule_smul
    (p : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (x : CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) :
    letI := inductionPolynomialModule P Λ n
    p • x = x * (inductionPolynomialAction P Λ n p).unop := rfl

/-- Constant polynomial scalars act by initial-block placement on the right. -/
@[simp]
theorem inductionPolynomialModule_C_smul (z : (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (x : CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) :
    letI := inductionPolynomialModule P Λ n
    C z • x = x * initialBlockMap P Λ n (n + 1) (by omega) z.unop := by
  rw [inductionPolynomialModule_smul]
  simp [inductionPolynomialAction]

/-- Restricting the induction polynomial action to constants gives the initial-block right
module action. -/
theorem inductionPolynomialModule_isScalarTower :
    letI := initialBlockModule P Λ n (n + 1) (by omega)
    letI := inductionPolynomialModule P Λ n
    IsScalarTower (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ
      (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) := by
  let _ := initialBlockModule P Λ n (n + 1) (by omega)
  let _ := inductionPolynomialModule P Λ n
  refine ⟨fun z p x => ?_⟩
  rw [smul_eq_C_mul, mul_smul, inductionPolynomialModule_C_smul,
    initialBlockModule_smul]

/-- The polynomial variable acts by the last dot on the right. -/
@[simp]
theorem inductionPolynomialModule_X_smul
    (x : CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) :
    letI := inductionPolynomialModule P Λ n
    (X : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) • x =
      x * mkAlgHom (y (P := P) (⟨n, by omega⟩ : Fin (n + 1))) := by
  rw [inductionPolynomialModule_smul]
  simp [inductionPolynomialAction]

/-- A monomial acts by a power of the last dot followed by its initial-block coefficient. -/
@[simp]
theorem inductionPolynomialModule_monomial_smul (d : ℕ)
    (z : (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (x : CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) :
    letI := inductionPolynomialModule P Λ n
    monomial d z • x = x * mkAlgHom (y (P := P) (⟨n, by omega⟩ : Fin (n + 1))) ^ d *
      initialBlockMap P Λ n (n + 1) (by omega) z.unop := by
  rw [inductionPolynomialModule_smul]
  simp [inductionPolynomialAction, eval₂_monomial, mul_assoc]

/-- A scalar polynomial acts by right multiplication by its value at the last dot. -/
theorem inductionPolynomialModule_map_algebraMap_smul (p : k[X])
    (x : CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) :
    letI := inductionPolynomialModule P Λ n
    p.map (algebraMap k (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) • x =
      x * aeval (mkAlgHom (y (P := P) (⟨n, by omega⟩ : Fin (n + 1)))) p := by
  let _ := inductionPolynomialModule P Λ n
  induction p using Polynomial.induction_on generalizing x with
  | C c => simp [MulOpposite.algebraMap_apply, AlgHom.commutes]
  | add p q hp hq => simp only [Polynomial.map_add, add_smul, hp, hq, map_add, mul_add]
  | monomial d c hp =>
    conv_lhs => rw [pow_succ, ← mul_assoc, ← X_mul]
    rw [Polynomial.map_mul, map_X, mul_smul, inductionPolynomialModule_X_smul, hp]
    simp [pow_succ, mul_assoc]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

namespace TauCeti.KLR.BlockCyclotomicModule

open Polynomial QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (n : ℕ)

private theorem toCyclotomic_X_smul
    (v : BlockCyclotomicModule P Λ 0 n (n + 1) (by omega)) :
    letI := polynomialModule P Λ 0 n (n + 1) (by omega)
      (b := n) (by omega) (.inl (by omega))
    letI := CyclotomicQuiverHeckeAlgebra.inductionPolynomialModule P Λ n
    toCyclotomic P Λ (by omega)
        ((X : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) • v) =
      (X : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) •
        toCyclotomic P Λ (by omega) v := by
  let _ := polynomialModule P Λ 0 n (n + 1) (by omega)
    (b := n) (by omega) (.inl (by omega))
  let _ := CyclotomicQuiverHeckeAlgebra.inductionPolynomialModule P Λ n
  obtain ⟨x, rfl⟩ := mk_surjective P Λ 0 n (n + 1) (by omega) v
  simp only [polynomialModule_smul, polynomialRightAction_X, disjointBlockRight_mk,
    toCyclotomic_mk, map_mul, blockMap_y, Fin.val_zero, Nat.add_zero,
    CyclotomicQuiverHeckeAlgebra.inductionPolynomialModule_X_smul]

/-- Projection to the full cyclotomic algebra intertwines all polynomial scalars. -/
theorem toCyclotomic_polynomial_smul
    (p : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (v : BlockCyclotomicModule P Λ 0 n (n + 1) (by omega)) :
    letI := polynomialModule P Λ 0 n (n + 1) (by omega)
      (b := n) (by omega) (.inl (by omega))
    letI := CyclotomicQuiverHeckeAlgebra.inductionPolynomialModule P Λ n
    toCyclotomic P Λ (by omega) (p • v) = p • toCyclotomic P Λ (by omega) v := by
  let _ := polynomialModule P Λ 0 n (n + 1) (by omega)
    (b := n) (by omega) (.inl (by omega))
  let _ := CyclotomicQuiverHeckeAlgebra.inductionPolynomialModule P Λ n
  induction p using Polynomial.induction_on generalizing v with
  | C z =>
    rw [polynomialModule_smul, polynomialRightAction_C, rightAction_apply,
      CyclotomicQuiverHeckeAlgebra.inductionPolynomialModule_C_smul]
    simpa only [MulOpposite.op_unop] using toCyclotomic_op_smul P Λ 0 n (n + 1) (by omega) z.unop v
  | add p q hp hq => simp only [add_smul, map_add, hp, hq]
  | monomial d z hp =>
    rw [pow_succ, ← mul_assoc, ← X_mul, mul_smul, mul_smul,
      toCyclotomic_X_smul, ← mul_smul, hp]
    simp only [mul_smul]

/-- Projection from the initial-block partial quotient, bundled over polynomial scalars. -/
def toCyclotomicPolynomial :
    letI := polynomialModule P Λ 0 n (n + 1) (by omega)
      (b := n) (by omega) (.inl (by omega))
    letI := CyclotomicQuiverHeckeAlgebra.inductionPolynomialModule P Λ n
    BlockCyclotomicModule P Λ 0 n (n + 1) (by omega) →ₗ[
      Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ]
        CyclotomicQuiverHeckeAlgebra P (n + 1) Λ := by
  letI := polynomialModule P Λ 0 n (n + 1) (by omega)
    (b := n) (by omega) (.inl (by omega))
  letI := CyclotomicQuiverHeckeAlgebra.inductionPolynomialModule P Λ n
  exact
    { toFun := toCyclotomic P Λ (n := n) (m := n + 1)
        ((Nat.zero_add n).le.trans (Nat.le_succ n))
      map_add' := map_add _
      map_smul' := toCyclotomic_polynomial_smul P Λ n }

/-- Polynomial bundling preserves the cyclotomic projection. -/
@[simp]
theorem toCyclotomicPolynomial_apply
    (v : BlockCyclotomicModule P Λ 0 n (n + 1) (by omega)) :
    toCyclotomicPolynomial P Λ n v = toCyclotomic P Λ (by omega) v := by
  rfl

/-- The polynomial-linear cyclotomic projection is onto. -/
theorem toCyclotomicPolynomial_surjective :
    Function.Surjective (toCyclotomicPolynomial P Λ n) := by
  exact toCyclotomic_surjective P Λ (by omega)

/-- Exactness of the cyclotomic induction presentation as polynomial modules. -/
theorem range_resolutionDifferentialPolynomial :
    letI := polynomialModule P Λ 1 n (n + 1) (by omega)
      (b := 0) (by omega) (.inr (by omega))
    letI := polynomialModule P Λ 0 n (n + 1) (by omega)
      (b := n) (by omega) (.inl (by omega))
    letI := CyclotomicQuiverHeckeAlgebra.inductionPolynomialModule P Λ n
    LinearMap.range (resolutionDifferentialPolynomial P Λ n) =
      LinearMap.ker (toCyclotomicPolynomial P Λ n) := by
  let _ := polynomialModule P Λ 1 n (n + 1) (by omega)
    (b := 0) (by omega) (.inr (by omega))
  let _ := polynomialModule P Λ 0 n (n + 1) (by omega)
    (b := n) (by omega) (.inl (by omega))
  let _ := CyclotomicQuiverHeckeAlgebra.inductionPolynomialModule P Λ n
  ext v
  simp only [LinearMap.mem_range, resolutionDifferentialPolynomial_apply,
    LinearMap.mem_ker, toCyclotomicPolynomial_apply]
  have h := congrArg (fun S => v ∈ S) (range_resolutionDifferential P Λ n)
  simpa only [LinearMap.mem_range, LinearMap.mem_ker] using Iff.of_eq h

/-- The polynomial cokernel of the cyclotomic induction differential is the full
cyclotomic algebra, with the last dot as polynomial variable. -/
def resolutionCokernelEquiv :
    letI := polynomialModule P Λ 1 n (n + 1) (by omega)
      (b := 0) (by omega) (.inr (by omega))
    letI := polynomialModule P Λ 0 n (n + 1) (by omega)
      (b := n) (by omega) (.inl (by omega))
    letI := CyclotomicQuiverHeckeAlgebra.inductionPolynomialModule P Λ n
    (BlockCyclotomicModule P Λ 0 n (n + 1) (by omega) ⧸
      LinearMap.range (resolutionDifferentialPolynomial P Λ n)) ≃ₗ[
        Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ]
      CyclotomicQuiverHeckeAlgebra P (n + 1) Λ := by
  letI := polynomialModule P Λ 1 n (n + 1) (by omega)
    (b := 0) (by omega) (.inr (by omega))
  letI := polynomialModule P Λ 0 n (n + 1) (by omega)
    (b := n) (by omega) (.inl (by omega))
  letI := CyclotomicQuiverHeckeAlgebra.inductionPolynomialModule P Λ n
  exact (Submodule.quotEquivOfEq _ _ (range_resolutionDifferentialPolynomial P Λ n)).trans
    ((toCyclotomicPolynomial P Λ n).quotKerEquivOfSurjective
      (toCyclotomicPolynomial_surjective P Λ n))

/-- The cokernel identification sends a partial class to its full cyclotomic class. -/
@[simp]
theorem resolutionCokernelEquiv_mk
    (v : BlockCyclotomicModule P Λ 0 n (n + 1) (by omega)) :
    letI := polynomialModule P Λ 1 n (n + 1) (by omega)
      (b := 0) (by omega) (.inr (by omega))
    letI := polynomialModule P Λ 0 n (n + 1) (by omega)
      (b := n) (by omega) (.inl (by omega))
    letI := CyclotomicQuiverHeckeAlgebra.inductionPolynomialModule P Λ n
    resolutionCokernelEquiv P Λ n (Submodule.Quotient.mk v) =
      toCyclotomic P Λ (by omega) v := by
  let _ := polynomialModule P Λ 1 n (n + 1) (by omega)
    (b := 0) (by omega) (.inr (by omega))
  let _ := polynomialModule P Λ 0 n (n + 1) (by omega)
    (b := n) (by omega) (.inl (by omega))
  let _ := CyclotomicQuiverHeckeAlgebra.inductionPolynomialModule P Λ n
  simp [resolutionCokernelEquiv]

/-- A central monic polynomial annihilates the polynomial cokernel of the induction
differential. This is the annihilator input for descent of projectivity to constant scalars. -/
theorem exists_monic_smul_resolutionCokernel_eq_zero :
    letI := polynomialModule P Λ 1 n (n + 1) (by omega)
      (b := 0) (by omega) (.inr (by omega))
    letI := polynomialModule P Λ 0 n (n + 1) (by omega)
      (b := n) (by omega) (.inl (by omega))
    letI := CyclotomicQuiverHeckeAlgebra.inductionPolynomialModule P Λ n
    ∃ p : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ,
      p.Monic ∧ (∀ q, Commute p q) ∧
        ∀ v : BlockCyclotomicModule P Λ 0 n (n + 1) (by omega) ⧸
          LinearMap.range (resolutionDifferentialPolynomial P Λ n), p • v = 0 := by
  let _ := polynomialModule P Λ 1 n (n + 1) (by omega)
    (b := 0) (by omega) (.inr (by omega))
  let _ := polynomialModule P Λ 0 n (n + 1) (by omega)
    (b := n) (by omega) (.inl (by omega))
  let _ := CyclotomicQuiverHeckeAlgebra.inductionPolynomialModule P Λ n
  obtain ⟨p, hp, hcentral, hmem⟩ :=
    exists_monic_polynomialRightAction_mem_range_resolutionDifferential P Λ n
  refine ⟨p, hp, hcentral, ?_⟩
  intro v
  induction v using Submodule.Quotient.induction_on with
  | _ v =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    obtain ⟨w, hw⟩ := hmem v
    exact ⟨w, by simpa only [resolutionDifferentialPolynomial_apply,
      polynomialModule_smul] using hw⟩

end TauCeti.KLR.BlockCyclotomicModule
