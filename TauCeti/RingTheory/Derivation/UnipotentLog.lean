/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.Log
public import TauCeti.RingTheory.Derivation.TaylorExp
import TauCeti.Algebra.Group.ForwardDiff.Basic

/-!
# The logarithm of a locally unipotent algebra endomorphism

Let `σ` be an endomorphism of a commutative algebra `A` over `ℚ` which is *locally unipotent*:
every element is killed by some power of `σ - 1`. Its logarithm

```text
log σ a = ∑ i ≥ 1, (-1) ^ (i + 1) / i • (σ - 1)ⁱ a
```

is then a finite sum for each `a`, and it is a locally nilpotent derivation of `A`
(`AlgHom.locallyUnipotentLog`). Its Taylor exponential `Derivation.taylorExp` is `σ`, and the
logarithm of the Taylor exponential of a locally nilpotent derivation `D` is `D`. So the Taylor
exponential and the logarithm are mutually inverse bijections between the locally nilpotent
derivations and the locally unipotent endomorphisms of `A`. No global bound on the orders of
nilpotence is needed, so the statement applies to translations by unipotent points of an affine
group acting on its coordinate ring.

The Leibniz rule comes from the powers of `σ`, which are algebra endomorphisms: for fixed `a`,
the value `σᵐ a = ∑ mᵏ (log σ)ᵏ a / k!` is a polynomial in `m`, the identity
`σᵐ (a * b) = σᵐ a * σᵐ b` between polynomials in `m` holds at all natural numbers and hence
identically, and its coefficient of `m` is the Leibniz rule for `log σ`.

## Main declarations

* `AlgHom.locallyUnipotentLog`: the logarithm of a locally unipotent algebra endomorphism, as a
  derivation.
* `AlgHom.exists_iterate_locallyUnipotentLog_eq_zero`: it is locally nilpotent.
* `AlgHom.taylorExp_locallyUnipotentLog`: its Taylor exponential is the endomorphism.
* `AlgHom.map_locallyUnipotentLog`: logarithms are natural for additive maps intertwining two
  locally unipotent endomorphisms.
* `Derivation.locallyUnipotentLog_taylorExp`: the logarithm of the Taylor exponential of a locally
  nilpotent derivation is the derivation.

## References

* G. Freudenburg, *Algebraic Theory of Locally Nilpotent Derivations*, Encyclopaedia of
  Mathematical Sciences 136, Springer (2006), Chapter 1.
* A. van den Essen, *Polynomial Automorphisms and the Jacobian Conjecture*, Progress in
  Mathematics 190, Birkhäuser (2000), §1.3.
-/

public section

open Finset Polynomial

namespace AlgHom

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] [Algebra ℚ A]
  (σ : A →ₐ[R] A) (hσ : ∀ a, ∃ n : ℕ, ((σ.toLinearMap - 1) ^ n) a = 0)

/-- **The Leibniz rule for the logarithm** of a locally unipotent algebra endomorphism. -/
theorem locallyUnipotentLog_toLinearMap_apply_mul (a b : A) :
    Module.End.locallyUnipotentLog σ.toLinearMap hσ (a * b) =
      a • Module.End.locallyUnipotentLog σ.toLinearMap hσ b +
        b • Module.End.locallyUnipotentLog σ.toLinearMap hσ a := by
  have : HasUniqueDiv A := .of_module_rat A
  set L := Module.End.locallyUnipotentLog σ.toLinearMap hσ
  have hL := Module.End.exists_pow_locallyUnipotentLog_apply_eq_zero σ.toLinearMap hσ
  obtain ⟨n₁, h₁⟩ := hL a
  obtain ⟨n₂, h₂⟩ := hL b
  obtain ⟨n₃, h₃⟩ := hL (a * b)
  -- Truncate the three exponential series at a common length `n ≥ 2`.
  obtain ⟨n, hn₁, hn₂, hn₃, hn⟩ : ∃ n, n₁ ≤ n ∧ n₂ ≤ n ∧ n₃ ≤ n ∧ 2 ≤ n :=
    ⟨n₁ + n₂ + n₃ + 2, by lia, by lia, by lia, by lia⟩
  -- The value `σᵐ x` as a polynomial in `m`.
  let p (x : A) : A[X] := ∑ k ∈ range n, monomial k ((k.factorial : ℚ)⁻¹ • (L ^ k) x)
  have heval (x : A) (hx : (L ^ n) x = 0) (m : ℕ) : (p x).eval (m : A) = (σ ^ m) x := by
    rw [← AlgHom.toLinearMap_apply, ← AlgHom.toEnd_apply, map_pow, AlgHom.toEnd_apply,
      Module.End.pow_apply_eq_sum_range_locallyUnipotentLog σ.toLinearMap hσ m hx, eval_finsetSum]
    exact sum_congr rfl fun k _ ↦ by
      rw [eval_monomial, smul_mul_assoc, nsmul_eq_mul, Nat.cast_pow, mul_comm]
  have hcoeff (x : A) (j : ℕ) (hj : j < n) :
      (p x).coeff j = (j.factorial : ℚ)⁻¹ • (L ^ j) x := by
    simp only [p, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq, Finset.mem_range, hj,
      ite_true]
  have hzero : p (a * b) - p a * p b = 0 := eq_zero_of_eval_natCast_eq_zero _ fun m _ ↦ by
    rw [eval_sub, eval_mul, heval _ (Module.End.pow_map_zero_of_le hn₃ h₃),
      heval _ (Module.End.pow_map_zero_of_le hn₁ h₁),
      heval _ (Module.End.pow_map_zero_of_le hn₂ h₂), map_mul, sub_self]
  -- The coefficient of `m` in `σᵐ (a * b) = σᵐ a * σᵐ b` is the Leibniz rule.
  have h := congrArg (fun q : A[X] ↦ q.coeff 1) hzero
  simp only [coeff_sub, mul_coeff_one, hcoeff _ 0 (by lia), hcoeff _ 1 (by lia), coeff_zero,
    Nat.factorial, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, one_apply_eq_self,
    mul_one] at h
  rw [sub_eq_zero.1 h, smul_eq_mul, smul_eq_mul]
  ring

/-- **The logarithm of a locally unipotent algebra endomorphism**, a derivation: the finite sum
`a ↦ ∑ i ≥ 1, (-1) ^ (i + 1) / i • (σ - 1)ⁱ a`. -/
noncomputable def locallyUnipotentLog : Derivation R A A :=
  Derivation.mk' (Module.End.locallyUnipotentLog σ.toLinearMap hσ)
    (locallyUnipotentLog_toLinearMap_apply_mul σ hσ)

/-- The linear map underlying the logarithm of a locally unipotent algebra endomorphism is the
logarithm of the underlying linear endomorphism. -/
@[simp]
theorem toLinearMap_locallyUnipotentLog :
    (σ.locallyUnipotentLog hσ : A →ₗ[R] A) = Module.End.locallyUnipotentLog σ.toLinearMap hσ :=
  Derivation.coe_mk'_linearMap _ _

/-- The logarithm of a locally unipotent algebra endomorphism evaluates as the logarithm of the
underlying linear endomorphism. -/
theorem locallyUnipotentLog_apply (a : A) :
    σ.locallyUnipotentLog hσ a = Module.End.locallyUnipotentLog σ.toLinearMap hσ a :=
  (rfl)

/-- The logarithm depends only on the endomorphism, not on the proof of its local unipotence. -/
theorem locallyUnipotentLog_congr {σ' : A →ₐ[R] A}
    (hσ' : ∀ a, ∃ n : ℕ, ((σ'.toLinearMap - 1) ^ n) a = 0) (h : σ = σ') :
    σ.locallyUnipotentLog hσ = σ'.locallyUnipotentLog hσ' := by
  subst h
  rfl

/-- **The logarithm of the identity is zero.** -/
@[simp]
theorem locallyUnipotentLog_id
    (h : ∀ a, ∃ n : ℕ, (((AlgHom.id R A).toLinearMap - 1) ^ n) a = 0) :
    (AlgHom.id R A).locallyUnipotentLog h = 0 := by
  ext a
  rw [locallyUnipotentLog_apply, LinearMap.congr_fun (Module.End.locallyUnipotentLog_congr _ h
    (fun _ ↦ ⟨1, by simp⟩) (toLinearMap_id.trans Module.End.one_eq_id.symm)) a,
    Module.End.locallyUnipotentLog_one, LinearMap.zero_apply, zero_apply]

/-- **Finite expansion of the logarithm.** If `(σ - 1) ^ k` kills `a`, then the logarithm of `σ`
at `a` is the sum of the first `k` terms of the logarithm series. -/
theorem locallyUnipotentLog_apply_eq_sum {a : A} {k : ℕ}
    (hk : ((σ.toLinearMap - 1) ^ k) a = 0) :
    σ.locallyUnipotentLog hσ a =
      ∑ i ∈ range k, ((-1 : ℚ) ^ (i + 1) / i) • ((σ.toLinearMap - 1) ^ i) a :=
  Module.End.locallyUnipotentLog_apply_eq_sum σ.toLinearMap hσ hk

/-- **The logarithm of a locally unipotent algebra endomorphism is locally nilpotent.** -/
theorem exists_iterate_locallyUnipotentLog_eq_zero (a : A) :
    ∃ n, (σ.locallyUnipotentLog hσ)^[n] a = 0 :=
  (Module.End.exists_pow_locallyUnipotentLog_apply_eq_zero σ.toLinearMap hσ a).imp fun n hn ↦ by
    rwa [← Derivation.coeFn_coe, ← _root_.pow_apply_eq_iterate, toLinearMap_locallyUnipotentLog]

/-- **The Taylor exponential of the logarithm.** The Taylor exponential of the logarithm of a
locally unipotent algebra endomorphism `σ` is `σ`. -/
@[simp]
theorem taylorExp_locallyUnipotentLog (h : ∀ a, ∃ n, (σ.locallyUnipotentLog hσ)^[n] a = 0) :
    (σ.locallyUnipotentLog hσ).taylorExp h = σ := by
  ext a
  rw [Derivation.taylorExp_apply_eq_locallyNilpotentExp,
    LinearEquiv.congr_fun (Module.End.locallyNilpotentExp_congr _ _
      (Module.End.exists_pow_locallyUnipotentLog_apply_eq_zero σ.toLinearMap hσ)
      (toLinearMap_locallyUnipotentLog σ hσ)) a,
    Module.End.locallyNilpotentExp_locallyUnipotentLog, AlgHom.toLinearMap_apply]

/-- **Naturality of the logarithm.** An additive map intertwining two locally unipotent algebra
endomorphisms, possibly over different base rings, intertwines their logarithms. -/
theorem map_locallyUnipotentLog {R' B : Type*} [CommSemiring R'] [CommRing B] [Algebra R' B]
    [Algebra ℚ B] (σ' : B →ₐ[R'] B) (hσ' : ∀ b, ∃ n : ℕ, ((σ'.toLinearMap - 1) ^ n) b = 0)
    {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] (f : F) (hf : ∀ a, f (σ a) = σ' (f a))
    (a : A) : f (σ.locallyUnipotentLog hσ a) = σ'.locallyUnipotentLog hσ' (f a) :=
  Module.End.map_locallyUnipotentLog σ.toLinearMap hσ hσ' f hf a

end AlgHom

namespace Derivation

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] [Algebra ℚ A]
  (D : Derivation R A A) (hD : ∀ a, ∃ n, D^[n] a = 0)

/-- **The logarithm of the Taylor exponential.** The logarithm of the Taylor exponential of a
locally nilpotent derivation `D` is `D`. -/
@[simp]
theorem locallyUnipotentLog_taylorExp
    (h : ∀ a, ∃ n : ℕ, (((D.taylorExp hD).toLinearMap - 1) ^ n) a = 0) :
    (D.taylorExp hD).locallyUnipotentLog h = D := by
  ext a
  rw [AlgHom.locallyUnipotentLog_apply,
    LinearMap.congr_fun (Module.End.locallyUnipotentLog_congr _ h
      (Module.End.exists_pow_locallyNilpotentExp_sub_one_apply_eq_zero _
        (fun b ↦ D.exists_pow_toLinearMap_apply_eq_zero_iff.2 (hD b)))
      (D.toLinearMap_taylorExp hD)) a,
    Module.End.locallyUnipotentLog_locallyNilpotentExp, coeFn_coe]

end Derivation
