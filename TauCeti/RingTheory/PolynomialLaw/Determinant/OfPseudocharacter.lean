/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorPower.PolynomialLaw
public import TauCeti.RingTheory.PolynomialLaw.Determinant.BaseChange
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Pseudocharacter
public import TauCeti.RingTheory.Pseudocharacter.BaseChange
import TauCeti.LinearAlgebra.Multilinear.Polynomial
import TauCeti.RingTheory.PolynomialLaw.Determinant.Newton
import TauCeti.RingTheory.PolynomialLaw.Determinant.Reconstruction
import TauCeti.RingTheory.Pseudocharacter.ProductFormula
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The determinant of a pseudocharacter

Let `R` be an algebra over a commutative ring `A` in which `d!` is invertible, and let `T : R → A`
be a `d`-dimensional pseudocharacter. The polynomial law

`D(x) = (1 / d!) ∑_{σ ∈ S_d} sgn(σ) T^σ(x, …, x)`

is a `d`-dimensional determinant with trace `T`, and it is the only one. So the trace is a bijection
from the `d`-dimensional determinants on `R` to the `d`-dimensional pseudocharacters, compatible
with restriction along algebra maps and with scalar extension. In particular this holds in every
dimension over a `ℚ`-algebra. For `d = 2` the law is `D(x) = (T(x)² - T(x²)) / 2`.

## Main declarations

* `TauCeti.IsPseudocharacter.toDeterminant`: the determinant of a pseudocharacter, with its law in
  `toLaw_toDeterminant`, its values in `toDeterminant_apply` and
  `factorial_mul_rid_toFun_toDeterminant` and its trace in `trace_toDeterminant`.
* `TauCeti.IsPseudocharacter.comap_toDeterminant`,
  `TauCeti.IsPseudocharacter.baseChange_toDeterminant`: compatibility with restriction and scalar
  extension.
* `TauCeti.Determinant.toDeterminant_trace`: a determinant is the determinant of its trace.
* `TauCeti.Determinant.exists_unique_trace_eq_of_isUnit`: a pseudocharacter is the trace of a unique
  determinant.
* `TauCeti.Determinant.traceEquiv`: the bijection between determinants and pseudocharacters.

## Implementation notes

That `D` is multiplicative after every scalar extension is the diagonal case of the product formula
for pseudocharacters, `TauCeti.IsPseudocharacter.cycleSum_const_mul_cycleSum_const`, applied to the
scalar extension of `T`. This is Ophir's argument. It needs only `d!` to be invertible, where
Chenevier's Proposition 1.29 assumes that `(2d)!` is, or that `d = 2` and `2` is.

## References

* A. Ophir, [*On the relation between pseudocharacters and Chenevier's
  determinants*](https://arxiv.org/abs/2402.18034), Theorem 1.1.
* G. Chenevier, [*The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*](https://arxiv.org/abs/0809.0415),
  Propositions 1.27 and 1.29.
-/

public section

noncomputable section

open TensorProduct TrivSqZeroExt
open scoped DualNumber

universe u v

namespace TauCeti

variable {A : Type u} [CommRing A] {R : Type*} [Semiring R] [Algebra A R] {d : ℕ}

namespace IsPseudocharacter

variable {T : R →ₗ[A] A}

/-- After scalar extension to `S`, the law `x ↦ ∑_σ sgn(σ) T^σ(x, …, x)` is given by the same
expression in the scalar extension of `T`. -/
private theorem rid_toFun_toPolynomialLaw_cycleSumMultilinear (T : R →ₗ[A] A) (n : ℕ)
    (S : Type*) [CommRing S] [Algebra A S] (x : S ⊗[A] R) :
    Algebra.TensorProduct.rid A A S ((T.cycleSumMultilinear n).toPolynomialLaw.toFun S x) =
      cycleSum ((Algebra.linearMap A S ∘ₗ T).liftBaseChange S) fun _ : Fin n ↦ x := by
  have h : (Algebra.TensorProduct.rid A S S).toLinearMap.compMultilinearMap
      (((TensorProduct.mk A S A 1).compMultilinearMap
        (T.cycleSumMultilinear n)).liftBaseChange S) =
      ((Algebra.linearMap A S ∘ₗ T).liftBaseChange S).cycleSumMultilinear n := by
    rw [LinearMap.cycleSumMultilinear_liftBaseChange]
    exact MultilinearMap.ext_one_tmul fun r ↦ by simp [Algebra.algebraMap_eq_smul_one]
  rw [MultilinearMap.toPolynomialLaw_toFun, Algebra.TensorProduct.coe_rid A A S,
    ← Algebra.TensorProduct.coe_rid A S S]
  simpa using DFunLike.congr_fun h fun _ ↦ x

/-- The polynomial law `x ↦ (∑_σ sgn(σ) T^σ(x, …, x)) / d!`. -/
private def law (T : R →ₗ[A] A) (hd : IsUnit (d.factorial : A)) : R →ₚₗ[A] A :=
  (↑hd.unit⁻¹ : A) • (T.cycleSumMultilinear d).toPolynomialLaw

private theorem factorial_mul_rid_toFun_law (T : R →ₗ[A] A) (hd : IsUnit (d.factorial : A))
    (S : Type*) [CommRing S] [Algebra A S] (x : S ⊗[A] R) :
    d.factorial * Algebra.TensorProduct.rid A A S ((law T hd).toFun S x) =
      cycleSum ((Algebra.linearMap A S ∘ₗ T).liftBaseChange S) fun _ : Fin d ↦ x := by
  have h : (d.factorial : S) = algebraMap A S d.factorial := by simp
  rw [← rid_toFun_toPolynomialLaw_cycleSumMultilinear, law, PolynomialLaw.toFun_smul, h,
    ← Algebra.smul_def, Pi.smul_apply, map_smul, smul_smul, hd.mul_val_inv, one_smul]

/-- If `T` is a pseudocharacter, its law is multiplicative after every scalar extension, by the
diagonal product formula for the scalar extension of `T`. -/
private theorem isMultiplicative_law (hT : IsPseudocharacter T d) (hd : IsUnit (d.factorial : A)) :
    (law T hd).IsMultiplicative := by
  have hu (S : Type u) [CommRing S] [Algebra A S] : IsUnit (d.factorial : S) := by
    simpa using hd.map (algebraMap A S)
  constructor
  · intro S _ _
    let : CommRing S := (algebraMap A S).commSemiringToCommRing
    apply (Algebra.TensorProduct.rid A A S).injective
    apply (hu S).mul_left_cancel
    rw [PolynomialLaw.toFun'_eq_toFun, factorial_mul_rid_toFun_law, _root_.map_one, mul_one]
    exact (hT.liftBaseChange S).cycleSum_one
  · intro S _ _ x y
    let : CommRing S := (algebraMap A S).commSemiringToCommRing
    apply (Algebra.TensorProduct.rid A A S).injective
    apply ((hu S).mul (hu S)).mul_left_cancel
    rw [map_mul, mul_mul_mul_comm, mul_assoc]
    simp only [PolynomialLaw.toFun'_eq_toFun, factorial_mul_rid_toFun_law]
    exact ((hT.liftBaseChange S).cycleSum_const_mul_cycleSum_const x y).symm

/-- **The determinant of a pseudocharacter.** For a `d`-dimensional pseudocharacter `T` over a ring
in which `d!` is invertible, the `d`-dimensional determinant with law
`x ↦ (∑_σ sgn(σ) T^σ(x, …, x)) / d!`. -/
def toDeterminant (hT : IsPseudocharacter T d) (hd : IsUnit (d.factorial : A)) :
    Determinant A R d where
  toLaw := law T hd
  isHomogeneousOfDegree := ((T.cycleSumMultilinear d).isHomogeneousOfDegree_toPolynomialLaw).smul _
  isMultiplicative := isMultiplicative_law hT hd

variable (hT : IsPseudocharacter T d) (hd : IsUnit (d.factorial : A))

/-- The law of the determinant of `T` is the law `x ↦ ∑_σ sgn(σ) T^σ(x, …, x)` of the alternating
cycle sum, divided by `d!`. -/
theorem toLaw_toDeterminant :
    (hT.toDeterminant hd).toLaw =
      (↑hd.unit⁻¹ : A) • (T.cycleSumMultilinear d).toPolynomialLaw :=
  (rfl)

/-- After scalar extension to `S`, `d!` times the determinant of `T` at `x` is the alternating cycle
sum of the scalar extension of `T` at `(x, …, x)`. -/
theorem factorial_mul_rid_toFun_toDeterminant (S : Type*) [CommRing S] [Algebra A S]
    (x : S ⊗[A] R) :
    d.factorial * Algebra.TensorProduct.rid A A S ((hT.toDeterminant hd).toLaw.toFun S x) =
      cycleSum ((Algebra.linearMap A S ∘ₗ T).liftBaseChange S) fun _ : Fin d ↦ x := by
  rw [toDeterminant, factorial_mul_rid_toFun_law]

/-- The trace of the determinant of `T` is `T`. -/
@[simp]
theorem trace_toDeterminant : (hT.toDeterminant hd).trace = T := by
  ext x
  have hS : IsUnit (d.factorial : A[ε]) := by simpa using hd.map (algebraMap A A[ε])
  have hT' := hT.liftBaseChange A[ε]
  set T' := (Algebra.linearMap A A[ε] ∘ₗ T).liftBaseChange A[ε]
  -- Compare the values at `1 + ε x`: the product formula computes the first-order term.
  have h : 1 + inr (1 * algebraMap A A ((hT.toDeterminant hd).trace x)) =
      1 + (DualNumber.eps : A[ε]) * T' (1 ⊗ₜ x) := by
    apply hS.mul_left_cancel
    rw [← Determinant.rid_toFun_inr_tmul_add_one, factorial_mul_rid_toFun_toDeterminant]
    have h1 : (fun _ : Fin d ↦ (inr 1 : A[ε]) ⊗ₜ[A] x + 1) =
        1 + (DualNumber.eps : A[ε]) • fun _ ↦ 1 ⊗ₜ x := by
      ext i
      simp [add_comm, smul_tmul']
    have h2 := hT'.map_mul_cycleSum (1 ⊗ₜ x) 1
    simp only [Pi.one_apply, mul_one] at h2
    rw [h1, ← LinearMap.cycleSumMultilinear_apply,
      MultilinearMap.map_add_smul_of_mul_self_eq_zero _ DualNumber.eps_mul_eps,
      MultilinearMap.linearDeriv_apply]
    simp only [LinearMap.cycleSumMultilinear_apply]
    rw [← h2, hT'.cycleSum_one, smul_eq_mul]
    ring
  simpa [T', algebraMap_eq_inl'] using congrArg snd h

/-- The value of the determinant of `T` at `x` is the alternating cycle sum of `T` at `(x, …, x)`,
divided by `d!`. -/
theorem toDeterminant_apply (x : R) :
    hT.toDeterminant hd x = ↑hd.unit⁻¹ * cycleSum T fun _ : Fin d ↦ x := by
  rw [Units.eq_inv_mul_iff_mul_eq, IsUnit.unit_spec, ← Determinant.charCoeff_dim,
    Determinant.factorial_mul_charCoeff, trace_toDeterminant]

/-- The determinant of `T` restricts along an algebra map `φ` to the determinant of `T ∘ φ`. -/
@[simp]
theorem comap_toDeterminant {R' : Type*} [Semiring R'] [Algebra A R'] (φ : R' →ₐ[A] R) :
    (hT.toDeterminant hd).comap φ = (hT.comp φ).toDeterminant hd :=
  Determinant.injective_trace hd.isRegular <| by
    ext x
    simp

/-- The scalar extension of the determinant of `T` is the determinant of the scalar extension
of `T`. -/
@[simp]
theorem baseChange_toDeterminant (S : Type v) [CommRing S] [Algebra A S] :
    (hT.toDeterminant hd).baseChange S =
      (hT.liftBaseChange S).toDeterminant (by simpa using hd.map (algebraMap A S)) := by
  have hS : IsUnit (d.factorial : S) := by simpa using hd.map (algebraMap A S)
  refine Determinant.injective_trace hS.isRegular ?_
  ext x
  simp

end IsPseudocharacter

namespace Determinant

variable (hd : IsUnit (d.factorial : A))

/-- A determinant is the determinant of its trace, if `d!` is invertible. -/
@[simp]
theorem toDeterminant_trace (D : Determinant A R d) :
    D.isPseudocharacter_trace.toDeterminant hd = D :=
  injective_trace hd.isRegular <| IsPseudocharacter.trace_toDeterminant _ _

include hd in
/-- **Pseudocharacters are traces of determinants** (Ophir, Theorem 1.1). If `d!` is invertible in
`A`, then every `d`-dimensional pseudocharacter with values in `A` is the trace of a unique
`d`-dimensional determinant. -/
theorem exists_unique_trace_eq_of_isUnit {T : R →ₗ[A] A} (hT : IsPseudocharacter T d) :
    ∃! D : Determinant A R d, D.trace = T :=
  ⟨hT.toDeterminant hd, hT.trace_toDeterminant hd, fun D hD ↦ by
    subst hD
    exact (D.toDeterminant_trace hd).symm⟩

/-- If `d!` is invertible in `A`, the trace is a bijection from the `d`-dimensional determinants on
`R` to the `d`-dimensional pseudocharacters. -/
def traceEquiv : Determinant A R d ≃ {T : R →ₗ[A] A // IsPseudocharacter T d} where
  toFun D := ⟨D.trace, D.isPseudocharacter_trace⟩
  invFun T := T.property.toDeterminant hd
  left_inv D := D.toDeterminant_trace hd
  right_inv T := Subtype.ext <| T.property.trace_toDeterminant hd

@[simp]
theorem coe_traceEquiv_apply (D : Determinant A R d) : (traceEquiv hd D : R →ₗ[A] A) = D.trace :=
  (rfl)

@[simp]
theorem traceEquiv_symm_apply (T : {T : R →ₗ[A] A // IsPseudocharacter T d}) :
    (traceEquiv hd).symm T = T.property.toDeterminant hd :=
  (rfl)

end Determinant

end TauCeti
