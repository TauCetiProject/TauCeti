/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.OreExtension.FormalAdjoint
public import TauCeti.RingTheory.DifferentialPolynomial.Linearization
public import Mathlib.LinearAlgebra.Matrix.Defs
import TauCeti.Algebra.OreExtension.Degree

/-!
# λ-brackets of differential polynomials

A *λ-bracket* on the differential polynomials `V` in the indeterminates `yⱼ` assigns to `a` and `b`
a polynomial `{a_λ b} = ∑ (a₍ₙ₎b) λⁿ` with coefficients in `V`. It is a bilinear map such that

* `{∂a_λ b} = -λ {a_λ b}` and `{a_λ ∂b} = (λ + ∂) {a_λ b}` (sesquilinearity),
* `{a_λ bc} = {a_λ b} c + {a_λ c} b` (the left Leibniz rule),
* `{ac_λ b} = {a_{λ+∂} b}_→ c + {c_{λ+∂} b}_→ a` (the right Leibniz rule), where the arrow means
  that the powers of `λ + ∂` are written to the right of the coefficients and act on `c` and `a`.

These rules determine it by the brackets `H i j = {yᵢ_λ yⱼ}`, which can be chosen freely. This file
constructs the bracket `TauCeti.DifferentialPolynomial.lambdaBracket H` and proves these rules for
an arbitrary matrix `H`. The bracket is skew-symmetric if `H` is skew-adjoint, that is, if
`formalAdjoint (H i j) = -H j i`. The Jacobi identity needs a further condition on `H`; see
`TauCeti.RingTheory.DifferentialPolynomial.LambdaBracket.Jacobi`. The values of the polynomials
`{a_λ b}` at constants are in
`TauCeti.RingTheory.DifferentialPolynomial.LambdaBracket.Evaluation`.

## The values as differential operators

We write `{a_λ b}` as the differential operator `∑ (a₍ₙ₎b) Xⁿ`, an element of the ring
`(deriv k ι).OperatorRing` in which `X * f = f * X + ∂ f`. Its coefficients are those of the
polynomial in `λ`, and the ring structure takes care of the substitutions in the rules above:

* multiplication by `X` on the right is multiplication of the polynomial by `λ`,
* multiplication by `X` on the left applies `λ + ∂`,
* the product `{a_λ b} * C c` is `{a_{λ+∂} b}_→ c`,
* the formal adjoint of `{a_λ b}` is the polynomial `{a_{-λ-∂} b}`, with the powers of `-λ - ∂`
  acting on the coefficients. So skew-symmetry `{b_λ a} = -{a_{-λ-∂} b}` says that `{b_λ a}` is
  minus the formal adjoint of `{a_λ b}`.

If `D_b` denotes the row of differential operators `∑ₙ (∂b / ∂yⱼ⁽ⁿ⁾) Xⁿ` which is the linearization
of `b` (see `TauCeti.DifferentialPolynomial.linearization`), then `{a_λ b} = D_b Hᵀ D_a*` as a
product of matrices of differential operators. This is the *master formula* of Barakat, De Sole and
Kac.

## Main definitions

* `TauCeti.DifferentialPolynomial.lambdaBracket H`: the λ-bracket with `{yᵢ_λ yⱼ} = H i j`.

## Main results

* `TauCeti.DifferentialPolynomial.lambdaBracket_eq_sum`: the master formula in terms of partial
  derivatives.
* `TauCeti.DifferentialPolynomial.lambdaBracket_deriv_left`,
  `TauCeti.DifferentialPolynomial.lambdaBracket_deriv_right`: sesquilinearity.
* `TauCeti.DifferentialPolynomial.lambdaBracket_mul_left`,
  `TauCeti.DifferentialPolynomial.lambdaBracket_mul_right`: the Leibniz rules.
* `TauCeti.DifferentialPolynomial.eq_lambdaBracket_iff`: the bracket is determined by these rules.
* `TauCeti.DifferentialPolynomial.formalAdjoint_lambdaBracket`: skew-symmetry of the bracket follows
  from skew-symmetry on the indeterminates.
* `TauCeti.DifferentialPolynomial.map_lambdaBracket_eq_map_lambdaBracket`: images of λ-brackets
  under homomorphisms to a differential ring can be compared on the indeterminates.
* `TauCeti.DifferentialPolynomial.map_lambdaBracket`: a homomorphism of differential rings
  preserves brackets if it does so on the indeterminates.
* `TauCeti.DifferentialPolynomial.lambdaBracket_eq_map_of_leftInverse`: a formula for the brackets
  of the indeterminates in terms of a differential retraction holds for all brackets.

## References

* A. Barakat, A. De Sole and V. G. Kac, *Poisson vertex algebras in the theory of Hamiltonian
  equations*, Jpn. J. Math. **4** (2009), 141–252, §1.1 and Theorem 1.15.
-/

public section

noncomputable section

namespace TauCeti.DifferentialPolynomial

open Derivation.OperatorRing
open MvPolynomial (C X C_eq_smul_one pderiv)
open OreExtension (smul_eq_C_mul)

variable {k ι : Type*} [CommRing k] (H : Matrix ι ι (deriv k ι).OperatorRing)

/-- **The λ-bracket on differential polynomials** with `{yᵢ_λ yⱼ} = H i j`. The differential
operator `∑ pₙ Xⁿ` stands for the polynomial `∑ pₙ λⁿ`. In terms of the linearizations `D_a` and
`D_b` the bracket `{a_λ b}` is `∑ᵢⱼ D_{b,j} * H i j * (D_{a,i})*`, where `*` is the formal
adjoint. -/
def lambdaBracket : DifferentialPolynomial k ι →ₗ[k]
    Derivation k (DifferentialPolynomial k ι) (deriv k ι).OperatorRing :=
  linearization ∘ₗ LinearMap.pi fun j ↦ (formalAdjoint (D := deriv k ι)).toLinearMap ∘ₗ
    (linearization fun i ↦ formalAdjoint (H i j) :
      DifferentialPolynomial k ι →ₗ[k] (deriv k ι).OperatorRing)

/-- The master formula in terms of linearizations. -/
theorem lambdaBracket_apply (a b : DifferentialPolynomial k ι) :
    lambdaBracket H a b =
      linearization (fun j ↦ formalAdjoint (linearization (fun i ↦ formalAdjoint (H i j)) a)) b :=
  (rfl)

/-- **The master formula** in terms of partial derivatives:
`{a_λ b} = ∑ (∂b / ∂yⱼ⁽ⁿ⁾) (λ + ∂)ⁿ {yᵢ_{λ+∂} yⱼ}_→ (-λ - ∂)ᵐ (∂a / ∂yᵢ⁽ᵐ⁾)`. -/
theorem lambdaBracket_eq_sum (a b : DifferentialPolynomial k ι) :
    lambdaBracket H a b = ∑ q ∈ b.vars, ∑ p ∈ a.vars, pderiv q b •
      (OreExtension.X ^ q.2 * H p.1 q.1 * (-OreExtension.X) ^ p.2 *
        OreExtension.C (pderiv p a)) := by
  simp [lambdaBracket_apply, linearization_eq_sum, Finset.mul_sum, Finset.smul_sum, mul_assoc]

/-- The bracket with a derivative `yⱼ⁽ⁿ⁾` of an indeterminate on the right. -/
theorem lambdaBracket_X_right (a : DifferentialPolynomial k ι) (q : ι × ℕ) :
    lambdaBracket H a (X q) =
      OreExtension.X ^ q.2 * formalAdjoint (linearization (fun i ↦ formalAdjoint (H i q.1)) a) := by
  rw [lambdaBracket_apply, linearization_X]

/-- The bracket with a derivative `yᵢ⁽ᵐ⁾` of an indeterminate on the left. -/
theorem lambdaBracket_X_left (p : ι × ℕ) (b : DifferentialPolynomial k ι) :
    lambdaBracket H (X p) b = linearization (H p.1) b * (-OreExtension.X) ^ p.2 := by
  simp [lambdaBracket_apply, linearization_mul_right]

/-- The bracket of two derivatives of indeterminates: `{yᵢ⁽ᵐ⁾_λ yⱼ⁽ⁿ⁾} = (λ + ∂)ⁿ (-λ)ᵐ {yᵢ_λ yⱼ}`.
For `m = n = 0` it is `H i j`. -/
@[simp]
theorem lambdaBracket_X_X (p q : ι × ℕ) :
    lambdaBracket H (X p) (X q) =
      OreExtension.X ^ q.2 * H p.1 q.1 * (-OreExtension.X) ^ p.2 := by
  rw [lambdaBracket_X_left, linearization_X]

/-- The bracket of the indeterminates themselves. -/
theorem lambdaBracket_X_zero_X_zero (i j : ι) :
    lambdaBracket H (X (i, 0)) (X (j, 0)) = H i j := by
  simp

/-- The bracket with a constant on the left vanishes. -/
@[simp]
theorem lambdaBracket_C_left (r : k) : lambdaBracket H (C r) = 0 := by
  refine Derivation.ext fun b ↦ ?_
  simp [lambdaBracket_apply, ← Pi.zero_def]

/-- The bracket with `1` on the left vanishes. -/
@[simp]
theorem lambdaBracket_one_left : lambdaBracket H 1 = 0 :=
  lambdaBracket_C_left H 1

/-- **Sesquilinearity on the right**: `{a_λ ∂b} = (λ + ∂) {a_λ b}`. -/
@[simp]
theorem lambdaBracket_deriv_right (a b : DifferentialPolynomial k ι) :
    lambdaBracket H a (deriv k ι b) = OreExtension.X * lambdaBracket H a b :=
  linearization_deriv _ b

/-- **Sesquilinearity on the left**: `{∂a_λ b} = -λ {a_λ b}`. -/
@[simp]
theorem lambdaBracket_deriv_left (a b : DifferentialPolynomial k ι) :
    lambdaBracket H (deriv k ι a) b = -(lambdaBracket H a b * OreExtension.X) := by
  rw [← mul_neg, lambdaBracket_apply, lambdaBracket_apply, ← linearization_mul_right]
  simp

/-- If `∂a = 0`, then the brackets with `a` on the left vanish. -/
theorem lambdaBracket_eq_zero_left {a : DifferentialPolynomial k ι} (ha : deriv k ι a = 0) :
    lambdaBracket H a = 0 := by
  refine Derivation.ext fun b ↦ OreExtension.isRightRegular_X.mul_right_eq_zero_iff.1 ?_
  rw [← neg_eq_zero, ← lambdaBracket_deriv_left, ha, map_zero, zero_apply]

/-- If `∂b = 0`, then the brackets with `b` on the right vanish. -/
theorem lambdaBracket_eq_zero_right (a : DifferentialPolynomial k ι)
    {b : DifferentialPolynomial k ι} (hb : deriv k ι b = 0) : lambdaBracket H a b = 0 := by
  refine (OreExtension.isRegular_X Function.injective_id).left.mul_left_eq_zero_iff.1 ?_
  rw [← lambdaBracket_deriv_right, hb, map_zero]

/-- **The left Leibniz rule**: `{a_λ bc} = b {a_λ c} + c {a_λ b}`. -/
theorem lambdaBracket_mul_right (a b c : DifferentialPolynomial k ι) :
    lambdaBracket H a (b * c) =
      OreExtension.C b * lambdaBracket H a c + OreExtension.C c * lambdaBracket H a b := by
  rw [Derivation.leibniz, smul_eq_C_mul, smul_eq_C_mul]

/-- **The right Leibniz rule**: `{ac_λ b} = {a_{λ+∂} b}_→ c + {c_{λ+∂} b}_→ a`. -/
@[simp]
theorem lambdaBracket_mul_left (a b c : DifferentialPolynomial k ι) :
    lambdaBracket H (a * c) b =
      lambdaBracket H a b * OreExtension.C c + lambdaBracket H c b * OreExtension.C a := by
  simp only [lambdaBracket_apply, ← linearization_mul_right, ← add_apply, ← map_add]
  congr 2
  ext j : 1
  simp [Derivation.leibniz, add_comm]

/-- **Uniqueness of the λ-bracket.** A bracket which satisfies sesquilinearity and the Leibniz rules
is determined by the brackets of the indeterminates. -/
theorem eq_lambdaBracket_iff {F : DifferentialPolynomial k ι →ₗ[k]
      Derivation k (DifferentialPolynomial k ι) (deriv k ι).OperatorRing}
    (hr : ∀ a b, F a (deriv k ι b) = OreExtension.X * F a b)
    (hl : ∀ a b, F (deriv k ι a) b = -(F a b * OreExtension.X))
    (hmul : ∀ a b c, F (a * c) b = F a b * OreExtension.C c + F c b * OreExtension.C a) :
    F = lambdaBracket H ↔ ∀ i j, F (X (i, 0)) (X (j, 0)) = H i j := by
  refine ⟨by rintro rfl; simp, fun h ↦ ?_⟩
  have hone : F 1 = 0 := Derivation.ext fun b ↦ by simpa using hmul 1 b 1
  refine LinearMap.ext fun a ↦ ?_
  induction a using induction_on_deriv with
  | C r => rw [lambdaBracket_C_left, C_eq_smul_one, map_smul, hone, smul_zero]
  | X i =>
    rw [eq_linearization (hr _), eq_linearization (lambdaBracket_deriv_right H _)]
    simp [h]
  | add a c ha hc => rw [map_add, map_add, ha, hc]
  | mul a c ha hc => exact Derivation.ext fun b ↦ by rw [hmul, ha, hc, lambdaBracket_mul_left]
  | deriv a ha => exact Derivation.ext fun b ↦ by rw [hl, ha, lambdaBracket_deriv_left]

/-! ### Skew-symmetry -/

variable {H}

/-- **Skew-symmetry of the λ-bracket.** If `{yⱼ_λ yᵢ} = -{yᵢ_{-λ-∂} yⱼ}` for the indeterminates,
then `{b_λ a} = -{a_{-λ-∂} b}` for all differential polynomials. -/
theorem formalAdjoint_lambdaBracket (hH : ∀ i j, formalAdjoint (H i j) = -H j i)
    (a b : DifferentialPolynomial k ι) :
    formalAdjoint (lambdaBracket H a b) = -lambdaBracket H b a := by
  induction a using induction_on_deriv with
  | C r => simp
  | X i =>
    have h : H i = -fun j ↦ formalAdjoint (H j i) := funext fun j ↦ by simp [hH]
    rw [lambdaBracket_X_left, lambdaBracket_X_right, h, map_neg]
    simp
  | add a c ha hc => simp only [map_add, add_apply, ha, hc]; abel
  | mul a c ha hc =>
    rw [lambdaBracket_mul_left, lambdaBracket_mul_right, map_add, formalAdjoint_mul,
      formalAdjoint_mul, ha, hc]
    simp only [formalAdjoint_C, mul_neg]
    abel
  | deriv a ha => simp [ha]

/-! ### Homomorphisms -/

variable {K κ : Type*} [CommRing K]

/-- **Comparison of λ-brackets.** Let `ψ` be a homomorphism of differential rings between
differential polynomials, and let `φ` and `θ` be homomorphisms from its target and its source to a
commutative differential ring `B`, with `φ ∘ ψ = θ`. If the image under `θ` of the λ-bracket of `a`
and `b` is the image under `φ` of the λ-bracket of `ψ a` and `ψ b` for the indeterminates `a` and
`b`, then this holds for all differential polynomials. The homomorphisms need not be linear over the
constants, nor map constants to constants. -/
theorem map_lambdaBracket_eq_map_lambdaBracket {K' B : Type*} [CommSemiring K'] [CommRing B]
    [Algebra K' B] {D : Derivation K' B B} {G : Matrix κ κ (deriv K κ).OperatorRing}
    {ψ : DifferentialPolynomial k ι →+* DifferentialPolynomial K κ}
    {φ : DifferentialPolynomial K κ →+* B} {θ : DifferentialPolynomial k ι →+* B}
    (hψ : ∀ a, ψ (deriv k ι a) = deriv K κ (ψ a)) (hφ : ∀ a, φ (deriv K κ a) = D (φ a))
    (hθ : ∀ a, θ (deriv k ι a) = D (θ a)) (h : ∀ a, φ (ψ a) = θ a)
    (hH : ∀ i j, map θ hθ (H i j) = map φ hφ (lambdaBracket G (ψ (X (i, 0))) (ψ (X (j, 0)))))
    (a b : DifferentialPolynomial k ι) :
    map θ hθ (lambdaBracket H a b) = map φ hφ (lambdaBracket G (ψ a) (ψ b)) := by
  have hC (r : k) : deriv K κ (ψ (C r)) = 0 := by rw [← hψ]; simp
  induction a using induction_on_deriv with
  | C r => simp [lambdaBracket_eq_zero_left G (hC r)]
  | X i =>
    induction b using induction_on_deriv with
    | C r => simp [lambdaBracket_eq_zero_right G _ (hC r)]
    | X j => simp [hH]
    | add b c hb hc => simp [hb, hc]
    | mul b c hb hc => simp [smul_eq_C_mul, hb, hc, h]
    | deriv b hb => simp [hψ, hb]
  | add a c ha hc => simp [ha, hc]
  | mul a c ha hc => simp [ha, hc, h]
  | deriv a ha => simp [hψ, ha]

/-- **Homomorphisms of λ-brackets.** A homomorphism of rings which commutes with translation
preserves the λ-brackets if it preserves the brackets of the indeterminates. It need not be linear
over the constants, nor map constants to constants. -/
theorem map_lambdaBracket {H' : Matrix κ κ (deriv K κ).OperatorRing}
    {φ : DifferentialPolynomial k ι →+* DifferentialPolynomial K κ}
    (hφ : ∀ a, φ (deriv k ι a) = deriv K κ (φ a))
    (hH : ∀ i j, map φ hφ (H i j) = lambdaBracket H' (φ (X (i, 0))) (φ (X (j, 0))))
    (a b : DifferentialPolynomial k ι) :
    map φ hφ (lambdaBracket H a b) = lambdaBracket H' (φ a) (φ b) := by
  simpa using map_lambdaBracket_eq_map_lambdaBracket (φ := RingHom.id _) hφ (fun _ ↦ rfl) hφ
    (fun _ ↦ rfl) (by simpa using hH) a b

/-- **λ-brackets and differential retractions.** Let `ψ` be a homomorphism of differential rings
with a left inverse `φ`. If the λ-bracket of `G` is computed on the indeterminates by applying `φ`
to the λ-bracket of `H` for their images under `ψ`, then it is computed in this way for all
differential polynomials. Neither `φ` nor `ψ` has to preserve λ-brackets. -/
theorem lambdaBracket_eq_map_of_leftInverse {G : Matrix κ κ (deriv K κ).OperatorRing}
    {φ : DifferentialPolynomial k ι →+* DifferentialPolynomial K κ}
    (hφ : ∀ a, φ (deriv k ι a) = deriv K κ (φ a))
    {ψ : DifferentialPolynomial K κ →+* DifferentialPolynomial k ι}
    (hψ : ∀ a, ψ (deriv K κ a) = deriv k ι (ψ a)) (hφψ : Function.LeftInverse φ ψ)
    (hG : ∀ i j, G i j = map φ hφ (lambdaBracket H (ψ (X (i, 0))) (ψ (X (j, 0)))))
    (a b : DifferentialPolynomial K κ) :
    lambdaBracket G a b = map φ hφ (lambdaBracket H (ψ a) (ψ b)) := by
  simpa using map_lambdaBracket_eq_map_lambdaBracket (θ := RingHom.id _) hψ hφ (fun _ ↦ rfl) hφψ
    (by simpa using hG) a b

/-- The λ-bracket commutes with a change of the ring of constants. -/
theorem map_lambdaBracket_map (ψ : k →+* K) (a b : DifferentialPolynomial k ι) :
    map (MvPolynomial.map ψ) (map_deriv ψ) (lambdaBracket H a b) =
      lambdaBracket (H.map (map (MvPolynomial.map ψ) (map_deriv ψ)))
        (MvPolynomial.map ψ a) (MvPolynomial.map ψ b) :=
  map_lambdaBracket _ (by simp) a b

end TauCeti.DifferentialPolynomial
