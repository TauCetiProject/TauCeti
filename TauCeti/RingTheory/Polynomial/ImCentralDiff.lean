/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The imaginary central difference operator

The central difference operator in the imaginary direction acts on functions `f : ℂ → E` into a
complex vector space `E` by `δ_x f(z) = i⁻¹ • (f(z + i / 2) - f(z - i / 2))`, and on complex
polynomials `p : ℂ[X]` by

  `Polynomial.imCentralDiff p = C i⁻¹ * (p.comp (X + C (i / 2)) - p.comp (X - C (i / 2)))`.

For `f : ℂ → ℂ` this is `(f(z + i / 2) - f(z - i / 2)) / i` (DLMF Section 18.1(i)); Koekoek,
Lesky, and Swarttouw (*Hypergeometric Orthogonal Polynomials and Their q-Analogues*, (1.16.3))
write `δ f(x) = f(x + i / 2) - f(x - i / 2) = i • δ_x f(x)`. The factor `i⁻¹` is precisely what
makes the operator preserve polynomials with real (and `ℚ`-algebra) coefficients.

The operator plays the role of differentiation for continuous Hahn, Meixner–Pollaczek,
continuous dual Hahn and Wilson polynomials. The rising-factorial identities describe its
action on their expansion bases. The divided difference of `q(X²)` handles the families
whose polynomial variable is the square of the argument.

## Main definitions

* `TauCeti.imCentralDiffFun`: `δ_x` on functions `f : ℂ → E` into a `ℂ`-module `E`.
* `Polynomial.imCentralDiff`: `δ_x` on complex polynomials `ℂ[X]`.
* `Polynomial.imCentralDiffLinearMap`: `Polynomial.imCentralDiff` as a `ℂ`-linear endomorphism.

## Main results

* `TauCeti.imCentralDiffFun_eq_fwdDiff`, `TauCeti.imCentralDiffFun_iter_eq_fwdDiff_iter`, and
  `TauCeti.imCentralDiffFun_iter_eq_sum`: `fwdDiff` relation and Newton's binomial formula.
* `Polynomial.eval_imCentralDiff`, `Polynomial.eval_imCentralDiff_eq_imCentralDiffFun`: evaluation
  compatibility with `TauCeti.imCentralDiffFun`.
* `Polynomial.imCentralDiff_mul_right`, `Polynomial.imCentralDiff_mul_left`, and
  `Polynomial.imCentralDiff_mul_symm`: shifted and symmetric Leibniz rules on polynomials.
* `Polynomial.imCentralDiff_comp_X_add_C`, `Polynomial.imCentralDiff_derivative`, and
  `Polynomial.imCentralDiff_comp_neg_X`: shift, derivative, and reflection commutation.
* `Polynomial.imCentralDiff_X_pow`, `Polynomial.imCentralDiff_eq_sum_derivative`, and
  `Polynomial.coeff_imCentralDiff`: binomial, derivative-series (`2 sin(D / 2)`), and coefficient
  formulas.
* `Polynomial.imCentralDiff_natDegree_leadingCoeff`, `Polynomial.imCentralDiff_iter_natDegree`,
  and `Polynomial.imCentralDiff_iter_eq_zero_iff`: degree drop, leading-coefficient scaling,
  iterated factorial formula, and exact kernel characterization.
* `Polynomial.map_conj_imCentralDiff`, `Polynomial.imCentralDiff_map_eq_sum`,
  `Polynomial.imCentralDiff_map_mem_range_iff` and
  `Polynomial.imCentralDiff_map_mem_range_iff_isUnit_two`:
  conjugation symmetry and the exact preservation criterion. The image is stable iff
  `-1/4` lies in the coefficient image. For an injective `φ : R →+* ℂ` from a ring this
  is equivalent to `IsUnit (2 : R)`.
* `Polynomial.imCentralDiff_ascPochhammer_add_I_mul`,
  `Polynomial.imCentralDiff_ascPochhammer_sub_I_mul`,
  `Polynomial.imCentralDiff_ascPochhammer_add_mul_sub_I_mul`, and
  `Polynomial.exists_imCentralDiff_comp_X_sq`: continuous Hahn and Wilson difference formulas.

## References

* R. Koekoek, P. A. Lesky, and R. F. Swarttouw, *Hypergeometric Orthogonal Polynomials and Their
  q-Analogues*, Springer, 2010, Section 1.16, equation (1.16.3), and Sections 9.1, 9.3, 9.4.
* *NIST Digital Library of Mathematical Functions*, Section 18.1(i), Sections 18.25-18.26.
-/

public section

open Finset Polynomial
open scoped fwdDiff Nat

namespace TauCeti

/-! ## Imaginary central difference on functions -/

section Functions

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The central difference operator in the imaginary direction on functions into a `ℂ`-module:
`δ_x f(z) = i⁻¹ • (f(z + i / 2) - f(z - i / 2))` (DLMF Section 18.1(i)). -/
noncomputable def imCentralDiffFun (f : ℂ → E) : ℂ → E :=
  fun z ↦ Complex.I⁻¹ • (f (z + Complex.I / 2) - f (z - Complex.I / 2))

@[simp]
theorem imCentralDiffFun_apply (f : ℂ → E) (z : ℂ) :
    imCentralDiffFun f z = Complex.I⁻¹ • (f (z + Complex.I / 2) - f (z - Complex.I / 2)) := by rfl

/-- For complex-valued functions, `δ_x f(z) = (f(z + i / 2) - f(z - i / 2)) / i`. -/
theorem imCentralDiffFun_apply_complex (f : ℂ → ℂ) (z : ℂ) :
    imCentralDiffFun f z = (f (z + Complex.I / 2) - f (z - Complex.I / 2)) / Complex.I := by
  rw [imCentralDiffFun_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]

/-- Multiplying `δ_x` by `i` recovers `f(z + i / 2) - f(z - i / 2)`. -/
theorem I_smul_imCentralDiffFun (f : ℂ → E) (z : ℂ) :
    Complex.I • imCentralDiffFun f z = f (z + Complex.I / 2) - f (z - Complex.I / 2) := by
  rw [imCentralDiffFun_apply, smul_smul, mul_inv_cancel₀ Complex.I_ne_zero, one_smul]

@[simp]
theorem imCentralDiffFun_const (c : E) : imCentralDiffFun (fun _ ↦ c) = fun _ ↦ 0 := by
  funext z
  simp

@[simp]
theorem imCentralDiffFun_add (f g : ℂ → E) :
    imCentralDiffFun (f + g) = imCentralDiffFun f + imCentralDiffFun g :=
  funext fun _ ↦ by simp only [imCentralDiffFun_apply, Pi.add_apply, add_sub_add_comm, smul_add]

@[simp]
theorem imCentralDiffFun_const_smul {R : Type*} [DistribSMul R E]
    [SMulCommClass ℂ R E] (r : R) (f : ℂ → E) :
    imCentralDiffFun (r • f) = r • imCentralDiffFun f :=
  funext fun _ ↦ by simp only [imCentralDiffFun_apply, Pi.smul_apply, ← smul_sub, smul_comm]

/-- `imCentralDiffFun` is `i⁻¹` times `fwdDiff i` shifted by `-i / 2`. -/
theorem imCentralDiffFun_eq_fwdDiff (f : ℂ → E) (z : ℂ) :
    imCentralDiffFun f z = Complex.I⁻¹ • Δ_[Complex.I] f (z - Complex.I / 2) := by
  rw [imCentralDiffFun_apply, fwdDiff,
    show z - Complex.I / 2 + Complex.I = z + Complex.I / 2 by ring]

/-- The `n`-th iterate of `imCentralDiffFun` in terms of `fwdDiff` with step `i`. -/
theorem imCentralDiffFun_iter_eq_fwdDiff_iter (f : ℂ → E) (n : ℕ) (z : ℂ) :
    imCentralDiffFun^[n] f z =
      Complex.I⁻¹ ^ n • Δ_[Complex.I]^[n] f (z - (n : ℂ) * (Complex.I / 2)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hf : imCentralDiffFun f =
        Complex.I⁻¹ • (fun w ↦ Δ_[Complex.I] f (w + -(Complex.I / 2))) :=
      funext fun w ↦ by rw [imCentralDiffFun_eq_fwdDiff, Pi.smul_apply, sub_eq_add_neg]
    rw [Function.iterate_succ_apply, ih, hf, fwdDiff_iter_const_smul, Pi.smul_apply,
      fwdDiff_iter_comp_add, smul_smul, ← pow_succ, ← Function.iterate_succ_apply,
      show z - (n : ℂ) * (Complex.I / 2) + -(Complex.I / 2) =
        z - ((n + 1 : ℕ) : ℂ) * (Complex.I / 2) by push_cast; ring]

@[simp]
theorem imCentralDiffFun_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℂ → E) :
    imCentralDiffFun (∑ k ∈ s, f k) = ∑ k ∈ s, imCentralDiffFun (f k) := by
  funext z
  simp only [imCentralDiffFun_apply, Finset.sum_apply, ← sum_sub_distrib, Finset.smul_sum]

@[simp]
theorem imCentralDiffFun_iter_add (f g : ℂ → E) (n : ℕ) :
    imCentralDiffFun^[n] (f + g) = imCentralDiffFun^[n] f + imCentralDiffFun^[n] g :=
  Function.Semiconj₂.iterate (f := imCentralDiffFun) (op := (· + ·)) imCentralDiffFun_add n f g

@[simp]
theorem imCentralDiffFun_iter_const_smul {R : Type*} [DistribSMul R E] [SMulCommClass ℂ R E]
    (r : R) (f : ℂ → E) (n : ℕ) :
    imCentralDiffFun^[n] (r • f) = r • imCentralDiffFun^[n] f :=
  Function.Commute.iterate_left (f := imCentralDiffFun) (g := fun g : ℂ → E ↦ r • g)
    (imCentralDiffFun_const_smul r) n f

@[simp]
theorem imCentralDiffFun_iter_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℂ → E) (n : ℕ) :
    imCentralDiffFun^[n] (∑ k ∈ s, f k) = ∑ k ∈ s, imCentralDiffFun^[n] (f k) := by
  funext z
  simp only [imCentralDiffFun_iter_eq_fwdDiff_iter, fwdDiff_iter_finsetSum, Finset.sum_apply,
    Finset.smul_sum]

/-- Newton's binomial formula for the `n`-th imaginary central difference. -/
theorem imCentralDiffFun_iter_eq_sum (f : ℂ → E) (n : ℕ) (z : ℂ) :
    imCentralDiffFun^[n] f z =
      Complex.I⁻¹ ^ n • ∑ k ∈ range (n + 1), ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) •
        f (z + ((k : ℂ) - (n : ℂ) / 2) * Complex.I) := by
  rw [imCentralDiffFun_iter_eq_fwdDiff_iter, fwdDiff_iter_eq_sum_shift]
  congr 1
  exact sum_congr rfl fun k _ ↦ by
    rw [show z - (n : ℂ) * (Complex.I / 2) + k • Complex.I =
      z + ((k : ℂ) - (n : ℂ) / 2) * Complex.I by rw [nsmul_eq_mul]; ring]

/-- The difference commutes with conjugation on the argument and the values. -/
theorem star_imCentralDiffFun [StarAddMonoid E] [StarModule ℂ E] (f : ℂ → E) (z : ℂ) :
    star (imCentralDiffFun f z) = imCentralDiffFun (fun w ↦ star (f (star w))) (star z) := by
  simp only [imCentralDiffFun_apply, star_smul, star_sub, Complex.star_def, map_inv₀,
    Complex.conj_I, inv_neg, neg_smul, ← smul_neg, neg_sub]
  rw [show (starRingEnd ℂ) ((starRingEnd ℂ) z + Complex.I / 2) = z - Complex.I / 2 by
      simp only [map_add, map_div₀, Complex.conj_I, map_ofNat, RingHomCompTriple.comp_apply,
        RingHom.id_apply]; ring,
    show (starRingEnd ℂ) ((starRingEnd ℂ) z - Complex.I / 2) = z + Complex.I / 2 by
      simp only [map_sub, map_div₀, Complex.conj_I, map_ofNat, Complex.conj_conj]; ring]

/-- A Schwarz-symmetric function (`star (f w) = f (star w)`) has real imaginary central difference
on `ℝ`. -/
theorem im_imCentralDiffFun_ofReal_eq_zero (f : ℂ → ℂ) (hf : ∀ w, star (f w) = f (star w)) (x : ℝ) :
    (imCentralDiffFun f x).im = 0 := by
  have hconj : star (imCentralDiffFun f x) = imCentralDiffFun f x := by
    rw [star_imCentralDiffFun,
      show (fun w ↦ star (f (star w))) = f from funext fun w ↦ by rw [hf, star_star],
      Complex.star_def, Complex.conj_ofReal]
  exact Complex.conj_eq_iff_im.mp hconj

end Functions

end TauCeti

namespace Polynomial

/-! ## Imaginary central difference on complex polynomials -/

/-- The central difference operator in the imaginary direction on complex polynomials,
`δ_x p = i⁻¹ (p(X + i / 2) - p(X - i / 2))` (DLMF Section 18.1(i)). -/
noncomputable def imCentralDiff (p : ℂ[X]) : ℂ[X] :=
  C Complex.I⁻¹ * (p.comp (X + C (Complex.I / 2)) - p.comp (X - C (Complex.I / 2)))

/-- The polynomial imaginary central difference as a difference of two translates. -/
theorem imCentralDiff_def (p : ℂ[X]) :
    imCentralDiff p =
      C Complex.I⁻¹ * (p.comp (X + C (Complex.I / 2)) - p.comp (X - C (Complex.I / 2))) :=
  (rfl)

/-- Multiplying `imCentralDiff p` by `C i` gives `p(X + i / 2) - p(X - i / 2)`. -/
theorem C_I_mul_imCentralDiff (p : ℂ[X]) :
    C Complex.I * imCentralDiff p =
      p.comp (X + C (Complex.I / 2)) - p.comp (X - C (Complex.I / 2)) := by
  rw [imCentralDiff, ← mul_assoc, ← C_mul, mul_inv_cancel₀ Complex.I_ne_zero, C_1, one_mul]

/-- Evaluating `imCentralDiff p` at `z` computes `(p(z + i / 2) - p(z - i / 2)) / i`. -/
@[simp]
theorem eval_imCentralDiff (p : ℂ[X]) (z : ℂ) :
    (imCentralDiff p).eval z =
      (p.eval (z + Complex.I / 2) - p.eval (z - Complex.I / 2)) / Complex.I := by
  simp only [imCentralDiff, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X,
    div_eq_mul_inv, mul_comm Complex.I⁻¹]

/-- On polynomial functions, `imCentralDiff` agrees with `TauCeti.imCentralDiffFun`. -/
theorem eval_imCentralDiff_eq_imCentralDiffFun (p : ℂ[X]) :
    (imCentralDiff p).eval = TauCeti.imCentralDiffFun p.eval := by
  funext z; rw [eval_imCentralDiff, TauCeti.imCentralDiffFun_apply_complex]

/-- Iterates of `imCentralDiff` agree on polynomial functions with iterates of
`TauCeti.imCentralDiffFun`. -/
theorem eval_imCentralDiff_iter_eq_imCentralDiffFun_iter (p : ℂ[X]) (n : ℕ) :
    (imCentralDiff^[n] p).eval = TauCeti.imCentralDiffFun^[n] p.eval :=
  Function.Semiconj.iterate_right (f := fun q : ℂ[X] ↦ q.eval)
    eval_imCentralDiff_eq_imCentralDiffFun n p

@[simp]
theorem imCentralDiff_zero : imCentralDiff 0 = 0 := by simp [imCentralDiff]

@[simp]
theorem imCentralDiff_C (c : ℂ) : imCentralDiff (C c) = 0 := by simp [imCentralDiff]

@[simp]
theorem imCentralDiff_one : imCentralDiff 1 = 0 := by simpa using imCentralDiff_C 1

@[simp]
theorem imCentralDiff_X : imCentralDiff X = 1 := by
  rw [imCentralDiff, X_comp, X_comp,
    show (X + C (Complex.I / 2) : ℂ[X]) - (X - C (Complex.I / 2)) = C Complex.I by
      rw [add_sub_sub_cancel, ← C_add, add_halves],
    ← C_mul, inv_mul_cancel₀ Complex.I_ne_zero, C_1]

@[simp]
theorem imCentralDiff_add (p q : ℂ[X]) :
    imCentralDiff (p + q) = imCentralDiff p + imCentralDiff q := by
  simp only [imCentralDiff, add_comp, add_sub_add_comm, mul_add]

@[simp]
theorem imCentralDiff_C_mul (c : ℂ) (p : ℂ[X]) :
    imCentralDiff (C c * p) = C c * imCentralDiff p := by
  simp only [imCentralDiff, mul_comp, C_comp, ← mul_sub, mul_left_comm]

@[simp]
theorem imCentralDiff_smul (c : ℂ) (p : ℂ[X]) :
    imCentralDiff (c • p) = c • imCentralDiff p := by
  simp only [smul_eq_C_mul, imCentralDiff_C_mul]

/-- `imCentralDiff` bundled as a `ℂ`-linear endomorphism of `ℂ[X]`. -/
noncomputable def imCentralDiffLinearMap : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun := imCentralDiff
  map_add' := imCentralDiff_add
  map_smul' := imCentralDiff_smul

@[simp]
theorem coe_imCentralDiffLinearMap :
    (imCentralDiffLinearMap : ℂ[X] → ℂ[X]) = imCentralDiff := by rfl

@[simp]
theorem imCentralDiff_neg (p : ℂ[X]) : imCentralDiff (-p) = -imCentralDiff p :=
  map_neg imCentralDiffLinearMap p

@[simp]
theorem imCentralDiff_sub (p q : ℂ[X]) :
    imCentralDiff (p - q) = imCentralDiff p - imCentralDiff q :=
  map_sub imCentralDiffLinearMap p q

@[simp]
theorem imCentralDiff_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    imCentralDiff (∑ k ∈ s, f k) = ∑ k ∈ s, imCentralDiff (f k) :=
  map_sum imCentralDiffLinearMap f s

@[simp]
theorem imCentralDiff_iter_add (p q : ℂ[X]) (n : ℕ) :
    imCentralDiff^[n] (p + q) = imCentralDiff^[n] p + imCentralDiff^[n] q := by
  simpa only [FunLike.coe_pow_eq_iterate, coe_imCentralDiffLinearMap] using
    map_add (imCentralDiffLinearMap ^ n) p q

@[simp]
theorem imCentralDiff_iter_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (n : ℕ) :
    imCentralDiff^[n] (∑ k ∈ s, f k) = ∑ k ∈ s, imCentralDiff^[n] (f k) := by
  simpa only [FunLike.coe_pow_eq_iterate, coe_imCentralDiffLinearMap] using
    map_sum (imCentralDiffLinearMap ^ n) f s

@[simp]
theorem imCentralDiff_iter_smul (c : ℂ) (p : ℂ[X]) (n : ℕ) :
    imCentralDiff^[n] (c • p) = c • imCentralDiff^[n] p := by
  simpa only [FunLike.coe_pow_eq_iterate, coe_imCentralDiffLinearMap] using
    map_smul (imCentralDiffLinearMap ^ n) c p

/-! ### Leibniz product rules, shifts, reflection, and iteration -/

/-- Right-shifted Leibniz product rule on polynomials. -/
theorem imCentralDiff_mul_right (p q : ℂ[X]) :
    imCentralDiff (p * q) =
      p.comp (X + C (Complex.I / 2)) * imCentralDiff q +
        imCentralDiff p * q.comp (X - C (Complex.I / 2)) := by
  simp only [imCentralDiff, mul_comp]; ring

/-- Left-shifted Leibniz product rule on polynomials. -/
theorem imCentralDiff_mul_left (p q : ℂ[X]) :
    imCentralDiff (p * q) =
      imCentralDiff p * q.comp (X + C (Complex.I / 2)) +
        p.comp (X - C (Complex.I / 2)) * imCentralDiff q := by
  simp only [imCentralDiff, mul_comp]; ring

/-- Symmetric Leibniz product rule on polynomials, using the imaginary central averages of both
factors. -/
theorem imCentralDiff_mul_symm (p q : ℂ[X]) :
    imCentralDiff (p * q) =
      C (2 : ℂ)⁻¹ * (p.comp (X + C (Complex.I / 2)) + p.comp (X - C (Complex.I / 2))) *
        imCentralDiff q +
      imCentralDiff p *
        (C (2 : ℂ)⁻¹ * (q.comp (X + C (Complex.I / 2)) + q.comp (X - C (Complex.I / 2)))) := by
  have h2 : (C (2 : ℂ)⁻¹ : ℂ[X]) + C (2 : ℂ)⁻¹ = 1 := by rw [← C_add]; norm_num
  rw [← one_mul (imCentralDiff (p * q)), ← h2]
  simp only [imCentralDiff, mul_comp]; ring

/-- `imCentralDiff` commutes with arbitrary complex translations `X ↦ X + a`. -/
theorem imCentralDiff_comp_X_add_C (p : ℂ[X]) (a : ℂ) :
    imCentralDiff (p.comp (X + C a)) = (imCentralDiff p).comp (X + C a) := by
  simp only [imCentralDiff, mul_comp, C_comp, sub_comp, comp_assoc, add_comp, X_comp,
    add_right_comm, sub_add_eq_add_sub]

/-- Iterated `imCentralDiff` commutes with arbitrary complex translations `X ↦ X + a`. -/
theorem imCentralDiff_iter_comp_X_add_C (p : ℂ[X]) (a : ℂ) (n : ℕ) :
    imCentralDiff^[n] (p.comp (X + C a)) = (imCentralDiff^[n] p).comp (X + C a) :=
  Function.Commute.iterate_left (f := imCentralDiff) (g := fun q : ℂ[X] ↦ q.comp (X + C a))
    (fun q ↦ imCentralDiff_comp_X_add_C q a) n p

/-- `imCentralDiff` commutes with formal differentiation. -/
theorem imCentralDiff_derivative (p : ℂ[X]) :
    imCentralDiff (derivative p) = derivative (imCentralDiff p) := by
  simp only [imCentralDiff, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
    derivative_comp, derivative_add, derivative_X, add_zero, sub_zero, one_mul]

/-- `imCentralDiff` anti-commutes with reflection `X ↦ -X`. -/
theorem imCentralDiff_comp_neg_X (p : ℂ[X]) :
    imCentralDiff (p.comp (-X)) = -(imCentralDiff p).comp (-X) := by
  simp only [imCentralDiff, mul_comp, C_comp, sub_comp, comp_assoc, add_comp, neg_comp, X_comp]
  rw [show -(X + C (Complex.I / 2)) = -X - C (Complex.I / 2) by ring,
    show -(X - C (Complex.I / 2)) = -X + C (Complex.I / 2) by ring,
    ← neg_sub (p.comp (-X + C (Complex.I / 2))), mul_neg]

/-- Iterated `imCentralDiff` on a reflected polynomial picks up `(-1) ^ n`. -/
theorem imCentralDiff_iter_comp_neg_X (p : ℂ[X]) (n : ℕ) :
    imCentralDiff^[n] (p.comp (-X)) = (-1 : ℂ) ^ n • (imCentralDiff^[n] p).comp (-X) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, imCentralDiff_comp_neg_X, ← neg_one_smul ℂ,
      imCentralDiff_iter_smul, ih, smul_smul, ← pow_succ', ← Function.iterate_succ_apply]

/-- Second imaginary central difference on polynomials. -/
theorem imCentralDiff_imCentralDiff (p : ℂ[X]) :
    imCentralDiff (imCentralDiff p) =
      -(p.comp (X + C Complex.I) - C 2 * p + p.comp (X - C Complex.I)) := by
  simp only [imCentralDiff, mul_comp, C_comp, sub_comp, comp_assoc, add_comp, X_comp,
    ← mul_sub, ← mul_assoc, ← C_mul]
  rw [show Complex.I⁻¹ * Complex.I⁻¹ = -1 by rw [Complex.inv_I]; simp, C_neg, C_1,
    show (X + C (Complex.I / 2) + C (Complex.I / 2) : ℂ[X]) = X + C Complex.I by
      rw [add_assoc, ← C_add, add_halves],
    show (X - C (Complex.I / 2) + C (Complex.I / 2) : ℂ[X]) = X by ring,
    show (X + C (Complex.I / 2) - C (Complex.I / 2) : ℂ[X]) = X by ring,
    show (X - C (Complex.I / 2) - C (Complex.I / 2) : ℂ[X]) = X - C Complex.I by
      rw [sub_sub, ← C_add, add_halves], comp_X, map_ofNat]
  ring

/-- Newton's binomial formula for the `n`-th imaginary central difference on polynomials. -/
theorem imCentralDiff_iter_eq_sum (p : ℂ[X]) (n : ℕ) :
    imCentralDiff^[n] p =
      C (Complex.I⁻¹ ^ n) *
        ∑ k ∈ range (n + 1),
          C ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) *
            p.comp (X + C (((k : ℂ) - (n : ℂ) / 2) * Complex.I)) := by
  refine Polynomial.funext fun z ↦ ?_
  rw [congrFun (eval_imCentralDiff_iter_eq_imCentralDiffFun_iter p n) z,
    TauCeti.imCentralDiffFun_iter_eq_sum, eval_mul, eval_C, ← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, smul_eq_mul, zsmul_eq_mul, eval_mul, eval_C, eval_comp, eval_add,
    eval_X, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]

/-! ### Binomial expansion, derivative series, degree, and leading coefficient -/

private theorem inv_I_mul_pow_sub_neg_pow_odd (m : ℕ) :
    Complex.I⁻¹ * ((Complex.I / 2) ^ (2 * m + 1) - (-(Complex.I / 2)) ^ (2 * m + 1)) =
      (-1 : ℂ) ^ m / (4 : ℂ) ^ m := by
  have hsq : (Complex.I / 2) ^ 2 = -1 / 4 := by rw [div_pow, Complex.I_sq]; norm_num
  have hodd := (show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_pow (Complex.I / 2)
  rw [hodd, sub_neg_eq_add, ← two_mul, pow_succ', pow_mul, hsq, ← mul_assoc, ← mul_assoc,
    show Complex.I⁻¹ * 2 * (Complex.I / 2) = 1 by field_simp [Complex.I_ne_zero],
    one_mul, div_pow]

/-- Explicit binomial expansion of `imCentralDiff (X ^ n)`: even powers of `i / 2` cancel and odd
powers yield rational coefficients `C(n, 2m + 1) * (-1)^m / 4^m`. -/
theorem imCentralDiff_X_pow (n : ℕ) :
    imCentralDiff (X ^ n) =
      ∑ m ∈ range ((n + 1) / 2),
        C ((n.choose (2 * m + 1) : ℂ) * ((-1 : ℂ) ^ m / (4 : ℂ) ^ m)) * X ^ (n - 1 - 2 * m) := by
  let f : ℕ → ℂ[X] := fun k ↦
    C ((n.choose k : ℂ) * (Complex.I⁻¹ * ((Complex.I / 2) ^ k - (-(Complex.I / 2)) ^ k))) *
      X ^ (n - k)
  have hexp : imCentralDiff (X ^ n) = ∑ k ∈ range (n + 1), f k := by
    simp only [imCentralDiff, pow_comp, X_comp, f]
    rw [show (X - C (Complex.I / 2) : ℂ[X]) = C (-(Complex.I / 2)) + X by rw [C_neg]; ring,
      add_comm X, add_pow, add_pow, ← sum_sub_distrib, Finset.mul_sum]
    refine sum_congr rfl fun k _ ↦ by simp only [← C_pow, C_mul, C_sub, map_natCast]; ring
  rw [hexp, ← sum_filter_add_sum_filter_not (range (n + 1)) (fun k ↦ k % 2 = 1)]
  have heven : ∑ k ∈ (range (n + 1)).filter (fun k ↦ ¬ k % 2 = 1), f k = 0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    have hmod := (mem_filter.mp hk).right
    simp only [f]
    rw [show k = 2 * (k / 2) by omega, pow_mul, pow_mul, neg_sq, sub_self, mul_zero, mul_zero,
      map_zero, zero_mul]
  rw [heven, add_zero]
  symm
  refine sum_nbij (fun m ↦ 2 * m + 1) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ by dsimp only at h; omega)
    (fun k hk ↦ ?_) (fun m _ ↦ ?_)
  · rw [mem_range] at hm; rw [mem_filter, mem_range]; omega
  · rw [mem_coe, mem_filter, mem_range] at hk
    exact ⟨k / 2, by rw [mem_coe, mem_range]; omega, by dsimp only; omega⟩
  · simp only [f, inv_I_mul_pow_sub_neg_pow_odd, show n - 1 - 2 * m = n - (2 * m + 1) by omega]

/-- `δ_x (X²) = 2 X`. -/
theorem imCentralDiff_X_sq : imCentralDiff (X ^ 2) = 2 * X := by
  rw [imCentralDiff_X_pow 2]; norm_num [range_one]

/-- `δ_x (X³) = 3 X² - 1 / 4`. -/
theorem imCentralDiff_X_cube : imCentralDiff (X ^ 3) = 3 * X ^ 2 - C (1 / 4 : ℂ) := by
  rw [imCentralDiff_X_pow 3, show (3 + 1) / 2 = 2 by omega, sum_range_succ, sum_range_one]
  norm_num [sub_eq_add_neg, map_ofNat]

private theorem imCentralDiff_mul_descFactorial (n m : ℕ) :
    (-1 : ℂ) ^ m / (4 ^ m * ((2 * m + 1).factorial : ℂ)) * n.descFactorial (2 * m + 1) =
      (n.choose (2 * m + 1) : ℂ) * ((-1) ^ m / 4 ^ m) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hfac : ((2 * m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

private theorem imCentralDiff_X_pow_eq_sum_derivative (k : ℕ) {N : ℕ} (hkN : (k + 1) / 2 ≤ N) :
    imCentralDiff (X ^ k) =
      ∑ m ∈ range N,
        C ((-1 : ℂ) ^ m / ((4 : ℂ) ^ m * ((2 * m + 1).factorial : ℂ))) *
          derivative^[2 * m + 1] (X ^ k : ℂ[X]) := by
  rw [imCentralDiff_X_pow, ← sum_subset (range_mono hkN)]
  · refine sum_congr rfl fun m _ ↦ ?_
    rw [iterate_derivative_X_pow_eq_C_mul, ← mul_assoc, ← C_mul,
      show k - 1 - 2 * m = k - (2 * m + 1) by omega]
    rw [imCentralDiff_mul_descFactorial]
  · intro m _ hm
    have hlt : (X ^ k : ℂ[X]).natDegree < 2 * m + 1 := by
      rw [natDegree_X_pow]; rw [mem_range] at hm; omega
    rw [iterate_derivative_eq_zero hlt, mul_zero]

/-- Finite derivative-series expansion of `imCentralDiff` (formally `2 sin(D / 2)`), valid for
every truncation order `N ≥ (p.natDegree + 1) / 2`. -/
theorem imCentralDiff_eq_sum_derivative_of_le (p : ℂ[X]) {N : ℕ}
    (hN : (p.natDegree + 1) / 2 ≤ N) :
    imCentralDiff p =
      ∑ m ∈ range N,
        C ((-1 : ℂ) ^ m / ((4 : ℂ) ^ m * ((2 * m + 1).factorial : ℂ))) *
          derivative^[2 * m + 1] p := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [imCentralDiff_sum]
  calc
    ∑ k ∈ range (p.natDegree + 1), imCentralDiff (C (p.coeff k) * X ^ k)
        = ∑ k ∈ range (p.natDegree + 1), ∑ m ∈ range N,
            C ((-1 : ℂ) ^ m / ((4 : ℂ) ^ m * ((2 * m + 1).factorial : ℂ))) *
              derivative^[2 * m + 1] (C (p.coeff k) * X ^ k) :=
          sum_congr rfl fun k hk ↦ by
            have hkN : (k + 1) / 2 ≤ N := by have hk' := mem_range.mp hk; omega
            rw [imCentralDiff_C_mul, imCentralDiff_X_pow_eq_sum_derivative k hkN, Finset.mul_sum]
            exact sum_congr rfl fun m _ ↦ by rw [iterate_derivative_C_mul, mul_left_comm]
    _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum, iterate_derivative_sum]

/-- Finite derivative-series expansion of `imCentralDiff`:
`δ_x p = ∑_{m < (deg p + 1) / 2} ((-1)^m / (4^m (2m + 1)!)) p^{(2m + 1)}`. -/
theorem imCentralDiff_eq_sum_derivative (p : ℂ[X]) :
    imCentralDiff p =
      ∑ m ∈ range ((p.natDegree + 1) / 2),
        C ((-1 : ℂ) ^ m / ((4 : ℂ) ^ m * ((2 * m + 1).factorial : ℂ))) *
          derivative^[2 * m + 1] p :=
  imCentralDiff_eq_sum_derivative_of_le p le_rfl

/-- Explicit coefficient formula for `imCentralDiff p`. -/
theorem coeff_imCentralDiff (p : ℂ[X]) (k : ℕ) :
    (imCentralDiff p).coeff k =
      ∑ m ∈ range ((p.natDegree - k + 1) / 2),
        ((k + 2 * m + 1).choose (2 * m + 1) : ℂ) * ((-1 : ℂ) ^ m / (4 : ℂ) ^ m) *
          p.coeff (k + 2 * m + 1) := by
  rw [imCentralDiff_eq_sum_derivative, finsetSum_coeff,
    ← sum_subset (range_mono (by omega : (p.natDegree - k + 1) / 2 ≤ (p.natDegree + 1) / 2))]
  · refine sum_congr rfl fun m _ ↦ ?_
    rw [coeff_C_mul, coeff_iterate_derivative, nsmul_eq_mul, add_assoc]
    rw [← add_assoc, ← mul_assoc, imCentralDiff_mul_descFactorial]
  · intro m _ hm
    have hlt : p.natDegree < k + (2 * m + 1) := by rw [mem_range] at hm; omega
    rw [coeff_C_mul, coeff_iterate_derivative, coeff_eq_zero_of_natDegree_lt hlt,
      smul_zero, mul_zero]

/-- All coefficients of `imCentralDiff p` at index `≥ p.natDegree` vanish. -/
theorem coeff_imCentralDiff_of_natDegree_le (p : ℂ[X]) {k : ℕ} (hk : p.natDegree ≤ k) :
    (imCentralDiff p).coeff k = 0 := by
  rw [coeff_imCentralDiff, show (p.natDegree - k + 1) / 2 = 0 by omega, range_zero, sum_empty]

/-- The `(deg p - 1)`-th coefficient of `imCentralDiff p` is `deg p * p.leadingCoeff`
(holding unconditionally, including when `p.natDegree = 0`). -/
theorem coeff_imCentralDiff_pred (p : ℂ[X]) :
    (imCentralDiff p).coeff (p.natDegree - 1) = (p.natDegree : ℂ) * p.leadingCoeff := by
  by_cases hp : p.natDegree = 0
  · conv_lhs => rw [eq_C_of_natDegree_eq_zero hp]
    rw [imCentralDiff_C, coeff_zero, hp, Nat.cast_zero, zero_mul]
  · rw [coeff_imCentralDiff, show (p.natDegree - (p.natDegree - 1) + 1) / 2 = 1 by omega,
      range_one, sum_singleton, show p.natDegree - 1 + 2 * 0 + 1 = p.natDegree by omega,
      coeff_natDegree]
    simp

/-- `imCentralDiff` lowers `natDegree` by one (unconditionally, with `0 - 1 = 0`). -/
@[simp]
theorem natDegree_imCentralDiff (p : ℂ[X]) : (imCentralDiff p).natDegree = p.natDegree - 1 := by
  by_cases hp : p.natDegree = 0
  · conv_lhs => rw [eq_C_of_natDegree_eq_zero hp]
    rw [imCentralDiff_C, natDegree_zero, hp]
  · have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero hp
    have hne : (imCentralDiff p).coeff (p.natDegree - 1) ≠ 0 := by
      rw [coeff_imCentralDiff_pred p]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hp)
        (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hpos))
    exact le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦
      coeff_imCentralDiff_of_natDegree_le p (by omega)) (le_natDegree_of_ne_zero hne)

/-- `imCentralDiff` multiplies `leadingCoeff` by `p.natDegree` (unconditionally). -/
@[simp]
theorem leadingCoeff_imCentralDiff (p : ℂ[X]) :
    (imCentralDiff p).leadingCoeff = (p.natDegree : ℂ) * p.leadingCoeff := by
  rw [leadingCoeff, natDegree_imCentralDiff, coeff_imCentralDiff_pred]

/-- `δ_x` lowers the degree by one and multiplies the leading coefficient by the degree. -/
theorem imCentralDiff_natDegree_leadingCoeff (p : ℂ[X]) :
    (imCentralDiff p).natDegree = p.natDegree - 1 ∧
      (imCentralDiff p).leadingCoeff = (p.natDegree : ℂ) * p.leadingCoeff :=
  ⟨natDegree_imCentralDiff p, leadingCoeff_imCentralDiff p⟩

/-- For a nonconstant polynomial `p`, `(imCentralDiff p).natDegree + 1 = p.natDegree`. -/
theorem natDegree_imCentralDiff_add_one {p : ℂ[X]} (hp : 0 < p.natDegree) :
    (imCentralDiff p).natDegree + 1 = p.natDegree := by
  rw [natDegree_imCentralDiff]; omega

/-- `imCentralDiff p = 0` iff `p.natDegree = 0`. -/
@[simp]
theorem imCentralDiff_eq_zero_iff_natDegree (p : ℂ[X]) :
    imCentralDiff p = 0 ↔ p.natDegree = 0 := by
  constructor
  · intro h; by_contra hp
    have hlead := leadingCoeff_imCentralDiff p; rw [h, leadingCoeff_zero] at hlead
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hp)
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hp))) hlead.symm
  · intro hp; rw [eq_C_of_natDegree_eq_zero hp, imCentralDiff_C]

/-- The kernel of `imCentralDiff` consists exactly of the constant polynomials. -/
theorem imCentralDiff_eq_zero_iff (p : ℂ[X]) : imCentralDiff p = 0 ↔ ∃ c : ℂ, p = C c := by
  rw [imCentralDiff_eq_zero_iff_natDegree]
  exact ⟨fun h ↦ ⟨p.coeff 0, eq_C_of_natDegree_eq_zero h⟩, fun ⟨c, hc⟩ ↦ by rw [hc, natDegree_C]⟩

/-- The `k`-th iterate of `imCentralDiff` lowers `natDegree` by `k`. -/
theorem natDegree_imCentralDiff_iter (p : ℂ[X]) (k : ℕ) :
    (imCentralDiff^[k] p).natDegree = p.natDegree - k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', natDegree_imCentralDiff, ih, Nat.sub_sub]

/-- The `k`-th iterate of `imCentralDiff` scales `leadingCoeff` by `p.natDegree.descFactorial k`. -/
theorem leadingCoeff_imCentralDiff_iter (p : ℂ[X]) (k : ℕ) :
    (imCentralDiff^[k] p).leadingCoeff =
      (p.natDegree.descFactorial k : ℂ) * p.leadingCoeff := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', leadingCoeff_imCentralDiff, natDegree_imCentralDiff_iter,
      ih, ← mul_assoc, Nat.descFactorial_succ, Nat.cast_mul]

/-- The `(deg p)`-th imaginary central difference of `p` is `(deg p)! * p.leadingCoeff`. -/
theorem imCentralDiff_iter_natDegree (p : ℂ[X]) :
    imCentralDiff^[p.natDegree] p = C ((p.natDegree.factorial : ℂ) * p.leadingCoeff) := by
  have hdeg : (imCentralDiff^[p.natDegree] p).natDegree = 0 := by
    rw [natDegree_imCentralDiff_iter, Nat.sub_self]
  have hlead := leadingCoeff_imCentralDiff_iter p p.natDegree
  rw [Nat.descFactorial_self, leadingCoeff, hdeg] at hlead
  rw [eq_C_of_natDegree_eq_zero hdeg, hlead]

/-- Every imaginary central difference of order strictly greater than `p.natDegree` vanishes. -/
theorem imCentralDiff_iter_eq_zero_of_natDegree_lt {p : ℂ[X]} {k : ℕ} (hk : p.natDegree < k) :
    imCentralDiff^[k] p = 0 := by
  rw [← leadingCoeff_eq_zero, leadingCoeff_imCentralDiff_iter,
    Nat.descFactorial_eq_zero_iff_lt.mpr hk, Nat.cast_zero, zero_mul]

/-- The `(deg p + 1)`-th imaginary central difference of `p` vanishes. -/
theorem imCentralDiff_iter_natDegree_add_one (p : ℂ[X]) :
    imCentralDiff^[p.natDegree + 1] p = 0 :=
  imCentralDiff_iter_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)

/-- Exact kernel characterization of the `k`-th iterate `imCentralDiff^[k]`. -/
theorem imCentralDiff_iter_eq_zero_iff (p : ℂ[X]) (k : ℕ) :
    imCentralDiff^[k] p = 0 ↔ p = 0 ∨ p.natDegree < k := by
  rw [← leadingCoeff_eq_zero, leadingCoeff_imCentralDiff_iter, mul_eq_zero, Nat.cast_eq_zero,
    Nat.descFactorial_eq_zero_iff_lt, leadingCoeff_eq_zero, or_comm]

/-! ### Conjugation symmetry and preservation of real polynomials -/

/-- `imCentralDiff` commutes with coefficient-wise complex conjugation. -/
theorem map_conj_imCentralDiff (p : ℂ[X]) :
    (imCentralDiff p).map (starRingEnd ℂ) = imCentralDiff (p.map (starRingEnd ℂ)) := by
  simp only [imCentralDiff, Polynomial.map_mul, Polynomial.map_sub, map_comp, map_C,
    Polynomial.map_add, map_X, map_inv₀, map_div₀, Complex.conj_I, map_ofNat]
  rw [inv_neg, C_neg, neg_mul, ← mul_neg, neg_sub,
    show (X + C (-Complex.I / 2) : ℂ[X]) = X - C (Complex.I / 2) by
      rw [neg_div, C_neg, sub_eq_add_neg],
    show (X - C (-Complex.I / 2) : ℂ[X]) = X + C (Complex.I / 2) by
      rw [neg_div, C_neg, sub_neg_eq_add]]

/-- Iterated `imCentralDiff` commutes with coefficient-wise complex conjugation. -/
theorem map_conj_imCentralDiff_iter (p : ℂ[X]) (n : ℕ) :
    (imCentralDiff^[n] p).map (starRingEnd ℂ) = imCentralDiff^[n] (p.map (starRingEnd ℂ)) :=
  Function.Semiconj.iterate_right (f := Polynomial.map (starRingEnd ℂ))
    map_conj_imCentralDiff n p

/-- For any `ℚ`-algebra `R` mapped into `ℂ` by `φ : R →+* ℂ`, `imCentralDiff (p.map φ)` is the
image under `φ` of the explicit derivative series in `R[X]`. -/
theorem imCentralDiff_map_eq_sum {R : Type*} [Semiring R] [Algebra ℚ R] (φ : R →+* ℂ)
    (p : R[X]) :
    imCentralDiff (p.map φ) =
      (∑ m ∈ range ((p.natDegree + 1) / 2),
        C (algebraMap ℚ R ((-1 : ℚ) ^ m / ((4 : ℚ) ^ m * ((2 * m + 1).factorial : ℚ)))) *
          derivative^[2 * m + 1] p).map φ := by
  have hdeg : ((p.map φ).natDegree + 1) / 2 ≤ (p.natDegree + 1) / 2 := by
    have h : (p.map φ).natDegree ≤ p.natDegree := natDegree_map_le; omega
  rw [imCentralDiff_eq_sum_derivative_of_le (p.map φ) hdeg, Polynomial.map_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.map_mul, map_C, iterate_derivative_map]
  rw [RingHom.map_rat_algebraMap]
  simp only [map_div₀, map_pow, map_neg, map_one, map_mul, map_ofNat, map_natCast]

/-- The image of the induced polynomial map is stable under the imaginary central difference
exactly when the coefficient image contains `-1/4`. No injectivity is required. -/
theorem imCentralDiff_map_mem_range_iff {R : Type*} [Semiring R] (φ : R →+* ℂ) :
    (∀ p : R[X], ∃ q : R[X], imCentralDiff (p.map φ) = q.map φ) ↔
      -(1 / 4 : ℂ) ∈ Set.range φ := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h (X ^ 3)
    rw [Polynomial.map_pow, map_X, imCentralDiff_X_cube] at hq
    have hc := congrArg (fun r : ℂ[X] ↦ r.coeff 0) hq
    rw [coeff_sub, ← C_ofNat, coeff_C_mul, coeff_X_pow, coeff_C_zero, coeff_map] at hc
    exact ⟨q.coeff 0, by simpa using hc.symm⟩
  · rintro ⟨u, hu⟩ p
    refine ⟨∑ k ∈ range (p.natDegree + 1), C (p.coeff k) *
      ∑ m ∈ range ((k + 1) / 2),
        C ((k.choose (2 * m + 1) : R) * u ^ m) * X ^ (k - 1 - 2 * m), ?_⟩
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, Polynomial.map_sum, imCentralDiff_sum]
    rw [Polynomial.map_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, imCentralDiff_C_mul,
      imCentralDiff_X_pow, Polynomial.map_mul, map_C, Polynomial.map_sum]
    congr 1
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, map_mul φ, map_natCast, map_pow,
      hu, ← neg_div, div_pow]

/-- If `2` is a unit in `R`, the imaginary central difference preserves the image of
`R[X] → ℂ[X]` under `φ`. -/
theorem imCentralDiff_map_mem_range {R : Type*} [Ring R] (φ : R →+* ℂ) (h2 : IsUnit (2 : R))
    (p : R[X]) : ∃ q : R[X], imCentralDiff (p.map φ) = q.map φ := by
  obtain ⟨u, hu⟩ := h2
  have hφu : φ (u⁻¹ : Rˣ) = (2 : ℂ)⁻¹ := by
    rw [map_units_inv, hu, map_ofNat]
  refine (imCentralDiff_map_mem_range_iff φ).mpr ?_ p
  exact ⟨-(↑u⁻¹ * ↑u⁻¹ : R), by rw [map_neg, map_mul, hφu]; norm_num⟩

/-- Over a ring in which `2` is a unit, every iterate preserves the polynomial image. -/
theorem imCentralDiff_iter_map_mem_range {R : Type*} [Ring R] (φ : R →+* ℂ)
    (h2 : IsUnit (2 : R)) (p : R[X]) (n : ℕ) :
    ∃ q : R[X], imCentralDiff^[n] (p.map φ) = q.map φ := by
  have hm : Set.MapsTo imCentralDiff (Set.range (Polynomial.map φ))
      (Set.range (Polynomial.map φ)) := by
    rintro _ ⟨q, rfl⟩
    exact (imCentralDiff_map_mem_range φ h2 q).imp fun _ he ↦ he.symm
  exact (hm.iterate n (Set.mem_range_self p)).imp fun _ he ↦ he.symm

/-- `δ_x` maps real polynomials to real polynomials. -/
theorem imCentralDiff_map_real (p : ℝ[X]) :
    ∃ q : ℝ[X], imCentralDiff (p.map (algebraMap ℝ ℂ)) = q.map (algebraMap ℝ ℂ) :=
  imCentralDiff_map_mem_range (algebraMap ℝ ℂ) (isUnit_iff_ne_zero.mpr two_ne_zero) p

/-- Every iterate `δ_xⁿ` maps real polynomials to real polynomials. -/
theorem imCentralDiff_iter_map_real (p : ℝ[X]) (n : ℕ) :
    ∃ q : ℝ[X], imCentralDiff^[n] (p.map (algebraMap ℝ ℂ)) = q.map (algebraMap ℝ ℂ) :=
  imCentralDiff_iter_map_mem_range (algebraMap ℝ ℂ) (isUnit_iff_ne_zero.mpr two_ne_zero) p n

/-- For an injective ring homomorphism `φ : R →+* ℂ`, `imCentralDiff` preserves the image of
`R[X] → ℂ[X]` if and only if `2` is a unit in `R`. -/
theorem imCentralDiff_map_mem_range_iff_isUnit_two {R : Type*} [Ring R] {φ : R →+* ℂ}
    (hφ : Function.Injective φ) :
    (∀ p : R[X], ∃ q : R[X], imCentralDiff (p.map φ) = q.map φ) ↔ IsUnit (2 : R) := by
  refine ⟨fun h ↦ ?_, fun h2 p ↦ imCentralDiff_map_mem_range φ h2 p⟩
  obtain ⟨u, hu⟩ := (imCentralDiff_map_mem_range_iff φ).mp h
  refine isUnit_iff_exists.mpr ⟨-2 * u, hφ ?_, hφ ?_⟩ <;>
    simp only [map_mul, map_neg, map_ofNat, map_one, hu] <;> ring

/-- Every coefficient of `imCentralDiff` of a real polynomial has zero imaginary part. -/
theorem im_coeff_imCentralDiff_map_real (p : ℝ[X]) (k : ℕ) :
    ((imCentralDiff (p.map (algebraMap ℝ ℂ))).coeff k).im = 0 := by
  obtain ⟨q, hq⟩ := imCentralDiff_map_real p
  rw [hq, coeff_map, Complex.coe_algebraMap, Complex.ofReal_im]

/-- Evaluating `imCentralDiff` of a real polynomial at a real point gives a real value. -/
theorem im_eval_imCentralDiff_map_real (p : ℝ[X]) (x : ℝ) :
    ((imCentralDiff (p.map (algebraMap ℝ ℂ))).eval (x : ℂ)).im = 0 := by
  obtain ⟨q, hq⟩ := imCentralDiff_map_real p
  rw [hq, eval_map, ← Complex.coe_algebraMap, eval₂_at_apply, Complex.coe_algebraMap,
    Complex.ofReal_im]

/-! ### Continuous Hahn and Wilson difference calculus -/

private theorem comp_C_add_C_mul_X_shift (a s c : ℂ) :
    (C a + C s * X).comp (X + C c) = C (a + s * c) + C s * X := by
  simp only [add_comp, C_comp, mul_comp, X_comp, mul_add, ← C_mul]
  rw [← add_assoc, add_right_comm, ← C_add]

private theorem add_I_mul_I_div_two (a : ℂ) : a + Complex.I * (Complex.I / 2) = a - 1 / 2 := by
  calc a + Complex.I * (Complex.I / 2) = a + Complex.I ^ 2 / 2 := by ring
    _ = a - 1 / 2 := by rw [Complex.I_sq]; ring

private theorem add_I_mul_neg_I_div_two (a : ℂ) :
    a + Complex.I * -(Complex.I / 2) = a + 1 / 2 := by
  linear_combination -(add_I_mul_I_div_two a)

private theorem ascPochhammer_succ_left_shift (a s : ℂ) (k : ℕ) :
    (ascPochhammer ℂ (k + 1)).comp (C (a - 1 / 2) + C s * X) =
      (C (a - 1 / 2) + C s * X) * (ascPochhammer ℂ k).comp (C (a + 1 / 2) + C s * X) := by
  rw [ascPochhammer_succ_left, mul_comp, X_comp, comp_assoc,
    show (X + 1).comp (C (a - 1 / 2) + C s * X) = C (a + 1 / 2) + C s * X by
      rw [add_comp, X_comp, one_comp, ← C_1, add_right_comm, ← C_add]; congr 2; ring]

private theorem ascPochhammer_succ_right_shift (a s : ℂ) (k : ℕ) :
    (ascPochhammer ℂ (k + 1)).comp (C (a + 1 / 2) + C s * X) =
      (ascPochhammer ℂ k).comp (C (a + 1 / 2) + C s * X) * (C (a + k + 1 / 2) + C s * X) := by
  rw [ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp, ← C_eq_natCast]
  congr 1; rw [add_right_comm, ← C_add]; congr 2; ring

/-- Continuous Hahn / Meixner-Pollaczek rising-factorial difference formula:
`δ_x ((a + i X)_{k + 1}) = i (k + 1) (a + 1 / 2 + i X)_k`. -/
theorem imCentralDiff_ascPochhammer_add_I_mul (a : ℂ) (k : ℕ) :
    imCentralDiff ((ascPochhammer ℂ (k + 1)).comp (C a + C Complex.I * X)) =
      C (Complex.I * (k + 1 : ℂ)) *
        (ascPochhammer ℂ k).comp (C (a + 1 / 2) + C Complex.I * X) := by
  simp only [imCentralDiff_def, comp_assoc, sub_eq_add_neg X, ← C_neg,
    comp_C_add_C_mul_X_shift, add_I_mul_I_div_two, add_I_mul_neg_I_div_two,
    ascPochhammer_succ_left_shift, ascPochhammer_succ_right_shift]
  set P := (ascPochhammer ℂ k).comp (C (a + 1 / 2) + C Complex.I * X)
  have hd : (C (a - 1 / 2) + C Complex.I * X) - (C (a + k + 1 / 2) + C Complex.I * X) =
      -C ((k : ℂ) + 1) := by
    rw [add_sub_add_right_eq_sub, ← C_sub, ← C_neg]
    congr 1
    ring
  rw [mul_comm P, ← sub_mul, hd, Complex.inv_I, C_neg, C_mul]
  ring

/-- Conjugate rising-factorial difference formula:
`δ_x ((a - i X)_{k + 1}) = -i (k + 1) (a + 1 / 2 - i X)_k`. -/
theorem imCentralDiff_ascPochhammer_sub_I_mul (a : ℂ) (k : ℕ) :
    imCentralDiff ((ascPochhammer ℂ (k + 1)).comp (C a - C Complex.I * X)) =
      C (-Complex.I * (k + 1 : ℂ)) *
        (ascPochhammer ℂ k).comp (C (a + 1 / 2) - C Complex.I * X) := by
  have hcomp : (ascPochhammer ℂ (k + 1)).comp (C a - C Complex.I * X) =
      ((ascPochhammer ℂ (k + 1)).comp (C a + C Complex.I * X)).comp (-X) := by
    rw [comp_assoc]; simp [sub_eq_add_neg]
  have harg : (C (a + 1 / 2) + C Complex.I * X).comp (-X) = C (a + 1 / 2) - C Complex.I * X := by
    simp [sub_eq_add_neg]
  rw [hcomp, imCentralDiff_comp_neg_X, imCentralDiff_ascPochhammer_add_I_mul, mul_comp, C_comp,
    comp_assoc, harg, ← neg_mul, ← C_neg]
  congr 2; ring

/-- Wilson / continuous dual Hahn rising-factorial difference formula:
`δ_x ((a + i X)_{k + 1} (a - i X)_{k + 1}) = 2 (k + 1) X (a + 1 / 2 + i X)_k (a + 1 / 2 - i X)_k`.
-/
theorem imCentralDiff_ascPochhammer_add_mul_sub_I_mul (a : ℂ) (k : ℕ) :
    imCentralDiff
        ((ascPochhammer ℂ (k + 1)).comp (C a + C Complex.I * X) *
          (ascPochhammer ℂ (k + 1)).comp (C a - C Complex.I * X)) =
      C (2 * (k + 1 : ℂ)) * X *
        ((ascPochhammer ℂ k).comp (C (a + 1 / 2) + C Complex.I * X) *
          (ascPochhammer ℂ k).comp (C (a + 1 / 2) - C Complex.I * X)) := by
  have hsub : ∀ c : ℂ, C c - C Complex.I * X = C c + C (-Complex.I) * X := fun c ↦ by
    rw [C_neg, neg_mul, sub_eq_add_neg]
  have hp2 : a + -Complex.I * (Complex.I / 2) = a + 1 / 2 := by
    linear_combination add_I_mul_neg_I_div_two a
  have hm2 : a + -Complex.I * -(Complex.I / 2) = a - 1 / 2 := by
    linear_combination add_I_mul_I_div_two a
  simp only [hsub, imCentralDiff, mul_comp, comp_assoc, sub_eq_add_neg X, ← C_neg,
    comp_C_add_C_mul_X_shift, add_I_mul_I_div_two, add_I_mul_neg_I_div_two, hp2, hm2,
    ascPochhammer_succ_left_shift, ascPochhammer_succ_right_shift]
  set P : ℂ[X] := (ascPochhammer ℂ k).comp (C (a + 1 / 2) + C Complex.I * X)
  set Q : ℂ[X] := (ascPochhammer ℂ k).comp (C (a + 1 / 2) + C (-Complex.I) * X)
  have hC : C (a + (k : ℂ) + 1 / 2) - C (a - 1 / 2) = C ((k : ℂ) + 1) := by
    rw [← C_sub]; congr 1; ring
  have hdiff :
      (C (a - 1 / 2) + C Complex.I * X) * P * (Q * (C (a + k + 1 / 2) + C (-Complex.I) * X)) -
        P * (C (a + k + 1 / 2) + C Complex.I * X) * ((C (a - 1 / 2) + C (-Complex.I) * X) * Q) =
        C (2 * Complex.I * (k + 1 : ℂ)) * X * (P * Q) := by
    rw [show C (2 * Complex.I * ((k : ℂ) + 1)) = 2 * C Complex.I * C ((k : ℂ) + 1) by
      rw [C_mul, C_mul, map_ofNat], ← hC, C_neg]; ring
  rw [hdiff, ← mul_assoc (C Complex.I⁻¹), ← mul_assoc (C Complex.I⁻¹), ← C_mul]
  congr 3; field_simp [Complex.I_ne_zero]

private theorem exists_imCentralDiff_comp_X_sq_aux (q : ℂ[X]) :
    ∃ r : ℂ[X], imCentralDiff (q.comp (X ^ 2)) = C 2 * X * r.comp (X ^ 2) := by
  rw [q.as_sum_range_C_mul_X_pow]
  have hmon : ∀ k : ℕ, ∃ r : ℂ[X],
      imCentralDiff ((X ^ k).comp (X ^ 2)) = C 2 * X * r.comp (X ^ 2) := fun k ↦
    ⟨∑ m ∈ range k,
        C (((2 * k).choose (2 * m + 1) : ℂ) * ((-1 : ℂ) ^ m / (2 * (4 : ℂ) ^ m))) *
          X ^ (k - 1 - m), by
      rw [pow_comp, X_comp, ← pow_mul, imCentralDiff_X_pow, sum_comp, Finset.mul_sum,
        show (2 * k + 1) / 2 = k by omega]
      refine sum_congr rfl fun m hm ↦ ?_
      have hmk : m < k := mem_range.mp hm
      rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul,
        show 2 * k - 1 - 2 * m = 1 + 2 * (k - 1 - m) by omega, pow_add, pow_one, ← mul_assoc,
        ← mul_assoc (C 2 * X), mul_right_comm (C 2), ← C_mul]
      congr 3; field_simp⟩
  choose r hr using hmon
  refine ⟨∑ k ∈ range (q.natDegree + 1), C (q.coeff k) * r k, ?_⟩
  rw [sum_comp, imCentralDiff_sum, sum_comp, Finset.mul_sum]
  exact sum_congr rfl fun k _ ↦ by
    rw [mul_comp, C_comp, imCentralDiff_C_mul, hr k, mul_comp, C_comp]; ring

/-- Wilson divided-difference property on even polynomials: for every `q : ℂ[X]`,
`δ_x (q(X²)) = 2 X r(X²)` with `r.natDegree = q.natDegree - 1` and
`r.leadingCoeff = q.natDegree * q.leadingCoeff`. -/
theorem exists_imCentralDiff_comp_X_sq (q : ℂ[X]) :
    ∃ r : ℂ[X], imCentralDiff (q.comp (X ^ 2)) = C 2 * X * r.comp (X ^ 2) ∧
      r.natDegree = q.natDegree - 1 ∧
      r.leadingCoeff = (q.natDegree : ℂ) * q.leadingCoeff := by
  obtain ⟨r, hr⟩ := exists_imCentralDiff_comp_X_sq_aux q
  refine ⟨r, hr, ?_⟩
  have h2X_ne : (C 2 * X : ℂ[X]) ≠ 0 := mul_ne_zero (C_ne_zero.mpr two_ne_zero) X_ne_zero
  by_cases hq : q.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hq, C_comp, imCentralDiff_C] at hr
    have hr0 : r = 0 := by
      have h0 : r.comp (X ^ 2) = 0 := (mul_eq_zero.mp hr.symm).resolve_left h2X_ne
      exact (expand_eq_zero two_pos).mp (by rw [expand_eq_comp_X_pow, h0])
    rw [hr0, natDegree_zero, leadingCoeff_zero, hq]; simp
  · have hq_deg : (q.comp (X ^ 2)).natDegree = 2 * q.natDegree := by
      rw [natDegree_comp, natDegree_X_pow, mul_comm]
    have hr_ne : r.comp (X ^ 2) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hr
      have hdeg := (imCentralDiff_eq_zero_iff_natDegree _).mp hr; rw [hq_deg] at hdeg; omega
    have hdeg_eq := congrArg natDegree hr
    rw [natDegree_imCentralDiff, hq_deg, natDegree_mul h2X_ne hr_ne, natDegree_C_mul two_ne_zero,
      natDegree_X, natDegree_comp, natDegree_X_pow, mul_comm r.natDegree] at hdeg_eq
    have hlead_eq := congrArg leadingCoeff hr
    rw [leadingCoeff_imCentralDiff, hq_deg, ← expand_eq_comp_X_pow, leadingCoeff_expand two_pos,
      Nat.cast_mul, Nat.cast_ofNat, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_X, mul_one, ← expand_eq_comp_X_pow, leadingCoeff_expand two_pos] at hlead_eq
    exact ⟨by omega, mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by linear_combination -hlead_eq)⟩

/-! ### Explicit evaluations and sharpness checks -/

section Checks

/-- Explicit evaluations on `1, X, X², X³` and contrast with `fwdDiff 1` on `X²`. -/
example (z : ℂ) :
    imCentralDiff (1 : ℂ[X]) = 0 ∧ imCentralDiff X = 1 ∧
      imCentralDiff (X ^ 2) = 2 * X ∧ imCentralDiff (X ^ 3) = 3 * X ^ 2 - C (1 / 4 : ℂ) ∧
      (imCentralDiff (X ^ 2)).eval z ≠ Δ_[(1 : ℂ)] (fun w : ℂ ↦ w ^ 2) z := by
  refine ⟨imCentralDiff_one, imCentralDiff_X, imCentralDiff_X_sq, imCentralDiff_X_cube, ?_⟩
  rw [imCentralDiff_X_sq, fwdDiff]; simp only [eval_mul, eval_ofNat, eval_X]
  exact fun h ↦ one_ne_zero (by linear_combination -h : (1 : ℂ) = 0)

/-- Without the factor `i⁻¹`, `p(X + i / 2) - p(X - i / 2)` does not preserve real polynomials. -/
example :
    ¬ ∃ q : ℝ[X],
      (X : ℂ[X]).comp (X + C (Complex.I / 2)) - (X : ℂ[X]).comp (X - C (Complex.I / 2)) =
        q.map (algebraMap ℝ ℂ) := by
  rintro ⟨q, hq⟩
  rw [X_comp, X_comp, add_sub_sub_cancel, ← C_add, add_halves] at hq
  have hc := congrArg (fun r : ℂ[X] ↦ (r.coeff 0).im) hq
  simp [Complex.coe_algebraMap] at hc

/-- Sharpness of `0 < p.natDegree` in `natDegree_imCentralDiff_add_one` (at `p = 1`),
`p.natDegree < k` in `imCentralDiff_iter_eq_zero_of_natDegree_lt` (at `p = X`, `k = 1`), and real
coefficients in `im_coeff_imCentralDiff_map_real` (at `p = i X`). -/
example :
    (imCentralDiff (1 : ℂ[X])).natDegree + 1 ≠ (1 : ℂ[X]).natDegree ∧
      imCentralDiff^[1] X ≠ 0 ∧ ((imCentralDiff (C Complex.I * X)).coeff 0).im ≠ 0 := by
  simp

/-- Sharpness of `IsUnit (2 : R)` in `imCentralDiff_map_mem_range`: `ℤ[X]` is not preserved
because `2` is not a unit in `ℤ` (witnessed by `imCentralDiff (X³) = 3 X² - 1 / 4`). -/
example :
    ¬ ∃ q : ℤ[X],
      imCentralDiff ((X ^ 3 : ℤ[X]).map (Int.castRingHom ℂ)) = q.map (Int.castRingHom ℂ) := by
  rintro ⟨q, hq⟩
  rw [Polynomial.map_pow, map_X, imCentralDiff_X_cube] at hq
  have hc := congrArg (fun r : ℂ[X] ↦ r.coeff 0) hq
  simp only [coeff_sub, coeff_C_zero, coeff_map, Int.coe_castRingHom] at hc
  rw [show ((3 * X ^ 2 : ℂ[X]).coeff 0) = 0 by rw [← C_ofNat, coeff_C_mul, coeff_X_pow]; simp,
    zero_sub] at hc
  have h4 : (4 : ℤ) * q.coeff 0 = -1 := Int.cast_injective
    (by push_cast; linear_combination -4 * hc : ((4 * q.coeff 0 : ℤ) : ℂ) = (-1 : ℤ))
  omega

end Checks

end Polynomial
