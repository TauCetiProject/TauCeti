/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.GradedAlgebra.Polynomial

/-!
# Twisting an algebra map by the degree

Let `B` be an `ℕ`-graded algebra over `R` and `φ : B →ₐ[R] A` an algebra map to a commutative
algebra. For `a : A`, the **twist of `φ` by `a`** (`AlgHom.twistByDegree`) multiplies the value of
`φ` in degree `n` by `a ^ n`:

`b ↦ ∑ₙ φ(bₙ) aⁿ`, where `bₙ` is the component of `b` of degree `n`.

Since degrees add under multiplication, this is again an algebra map. At `a = 1` it is `φ`, at
`a = 0` it is `φ` on the component of degree `0`, and it is natural in the target. For the universal
choice, `a` a variable of a polynomial ring, it records all the values `φ(bₙ)` separately, as the
coefficients at the powers of that variable (`AlgHom.coeff_twistByDegree_X`).

Where `TauCeti.GradedAlgebra.rescale` rescales the graded algebra itself by scalars of `R`, the
twist takes place in the target, so that `a` may be any element of `A`.
-/

public section

open DirectSum Polynomial

namespace AlgHom

variable {R B A A' : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
  [CommSemiring A] [Algebra R A] [CommSemiring A'] [Algebra R A']

/-- The **twist of an algebra map by the degree**: for `φ : B →ₐ[R] A` on an algebra graded by
`𝒜 : ℕ → Submodule R B` and `a : A`, the algebra map `b ↦ ∑ₙ φ(bₙ) aⁿ`, with value `φ b * a ^ n` at
an element `b` of degree `n`. -/
noncomputable def twistByDegree (φ : B →ₐ[R] A) (𝒜 : ℕ → Submodule R B) [GradedAlgebra 𝒜] (a : A) :
    B →ₐ[R] A where
  toRingHom := (eval₂RingHom (φ : B →+* A) a).comp (TauCeti.GradedAlgebra.toPolynomial 𝒜)
  commutes' r := by
    simp [TauCeti.GradedAlgebra.toPolynomial_of_mem (SetLike.algebraMap_mem_graded 𝒜 r)]

variable (φ : B →ₐ[R] A) (𝒜 : ℕ → Submodule R B) [GradedAlgebra 𝒜] (a : A)

variable {𝒜} in
/-- On an element of degree `n` the twist by `a` is multiplication by `a ^ n`. -/
theorem twistByDegree_of_mem {b : B} {n : ℕ} (hb : b ∈ 𝒜 n) :
    φ.twistByDegree 𝒜 a b = φ b * a ^ n := by
  simp [twistByDegree, TauCeti.GradedAlgebra.toPolynomial_of_mem hb]

/-- The twist by `1` is the original map. -/
@[simp]
theorem twistByDegree_one : φ.twistByDegree 𝒜 1 = φ := by
  ext b
  induction b using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous b => simp [φ.twistByDegree_of_mem 1 b.property]
  | add b c hb hc => rw [map_add, map_add, hb, hc]

/-- The twist by `0` applies the original map to the component of degree `0`. -/
@[simp]
theorem twistByDegree_zero_apply (b : B) : φ.twistByDegree 𝒜 0 b = φ (decompose 𝒜 b 0) := by
  induction b using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous n b =>
    rw [φ.twistByDegree_of_mem 0 b.property]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [zero_pow hn, mul_zero, decompose_of_mem_ne 𝒜 b.property hn, map_zero]
  | add b c hb hc => simp [hb, hc]

/-- **The twist is natural in the target.** -/
theorem comp_twistByDegree (f : A →ₐ[R] A') :
    f.comp (φ.twistByDegree 𝒜 a) = (f.comp φ).twistByDegree 𝒜 (f a) := by
  ext b
  induction b using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous b =>
    simp [φ.twistByDegree_of_mem a b.property, (f.comp φ).twistByDegree_of_mem (f a) b.property]
  | add b c hb hc => rw [map_add, map_add, hb, hc]

/-- **The coefficients of the twist by a variable**: over the polynomial ring `A[x_i : i ∈ σ]`, the
twist of `φ` by the variable `x_i` sends `b` to `∑ₙ φ(bₙ) x_iⁿ`, so that its coefficient at an
exponent vector `t` is `φ(bₙ)` if `t` is the exponent vector of `x_iⁿ`, and `0` if `t` involves
another variable. -/
theorem coeff_twistByDegree_X {σ : Type*} [DecidableEq σ] (i : σ) (t : σ →₀ ℕ) (b : B) :
    (((IsScalarTower.toAlgHom R A (MvPolynomial σ A)).comp φ).twistByDegree 𝒜
        (MvPolynomial.X i) b).coeff t =
      if t = Finsupp.single i (t i) then φ (GradedAlgebra.proj 𝒜 (t i) b) else 0 := by
  induction b using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous n b =>
    have hb : ((IsScalarTower.toAlgHom R A (MvPolynomial σ A)).comp φ).twistByDegree 𝒜
        (MvPolynomial.X i) b = MvPolynomial.monomial (Finsupp.single i n) (φ b) := by
      refine (twistByDegree_of_mem _ (MvPolynomial.X i) b.property).trans ?_
      simp [MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_X_pow_eq_monomial]
    rw [hb, MvPolynomial.coeff_monomial]
    by_cases ht : t = Finsupp.single i (t i)
    · by_cases hn : t i = n
      · rw [hn] at ht ⊢
        rw [TauCeti.GradedAlgebra.proj_of_mem_same b.property]
        simp [← ht]
      · rw [TauCeti.GradedAlgebra.proj_of_mem_ne b.property (Ne.symm hn), map_zero, ite_self,
          ite_eq_right fun h => hn (by rw [← h, Finsupp.single_eq_same])]
    · rw [ite_eq_right ht, ite_eq_right fun h => ht (by rw [← h, Finsupp.single_eq_same])]
  | add b c hb hc =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hb, hc]
    split_ifs <;> simp

end AlgHom
