/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Idempotents
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.RingTheory.Idempotents.Combination

/-!
# Polynomial quasicommutators and their divided-difference expansion

Let `A` and `B` be continuous linear endomorphisms of `F` and `E`, and let `q = ∑ₙ cₙ Xⁿ` be a
polynomial. The *quasicommutator expansion* of `q` at `(A, B)` is the linear map
`T ↦ ∑ₙ cₙ ∑_{k < n} Aᵏ T Bⁿ⁻¹⁻ᵏ` on `E →L F`; its coefficient of `Aⁱ T Bʲ` is `c_{i+j+1}`, the
coefficient of `aⁱ bʲ` in the divided difference of `q`. Applied to `A V - V B` it telescopes to
the polynomial quasicommutator `q(A) V - V q(B)`. If `A = ∑ᵢ aᵢ Pᵢ` and `B = ∑ⱼ bⱼ Qⱼ` for complete
orthogonal families of idempotents, the expansion is the Schur multiplier
`T ↦ ∑ᵢⱼ Dq(aᵢ, bⱼ) Pᵢ T Qⱼ` with the divided difference `Dq` as symbol
(`Polynomial.dslope_eval_eq_sum` identifies `Dq` with `dslope` over a normed field).

These are the algebraic steps of the polynomial case of the operator-Lipschitz estimate in
Schatten classes: on finite spectra the Schur estimate bounds the expansion, and its value at
`A V - V B` is the quasicommutator to be estimated.

## Main definitions

* `Polynomial.quasicommutatorExpansion q A B`: the linear map
  `T ↦ ∑ₙ cₙ ∑_{k < n} Aᵏ T Bⁿ⁻¹⁻ᵏ`, linear in `q`
  (`Polynomial.quasicommutatorExpansion_add`, `Polynomial.quasicommutatorExpansion_smul`), with
  `Polynomial.quasicommutatorExpansion_monomial`, `Polynomial.quasicommutatorExpansion_C`,
  `Polynomial.quasicommutatorExpansion_X` and `Polynomial.quasicommutatorExpansion_X_pow` on the
  generators, and the Leibniz rule `Polynomial.quasicommutatorExpansion_mul`.

## Main results

* `ContinuousLinearMap.sum_range_pow_comp_sub_comp_pow`: the telescoping identity
  `∑_{k < n} Aᵏ (A V - V B) Bⁿ⁻¹⁻ᵏ = Aⁿ V - V Bⁿ`.
* `Polynomial.quasicommutatorExpansion_mul`: the Leibniz rule
  `D(qr)(A, B) T = q(A) Dr(A, B) T + Dq(A, B) T r(B)`.
* `Polynomial.quasicommutatorExpansion_comp_sub_comp`: the expansion of `q` sends `A V - V B` to
  `q(A) V - V q(B)`.
* `Polynomial.quasicommutatorExpansion_sum_smul_sum_smul`: on combinations of complete orthogonal
  families of idempotents the expansion is the Schur multiplier with the divided difference of `q`
  as symbol.

## References

* D. Potapov, F. Sukochev, *Operator-Lipschitz functions in Schatten–von Neumann classes*,
  Acta Math. **207** (2011), 375–389.
* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, §5.4.
-/

public section

open Finset

namespace ContinuousLinearMap

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F] [IsTopologicalAddGroup F]

/-- **Telescoping of power quasicommutators.**
`∑_{k < n} Aᵏ (A V - V B) Bⁿ⁻¹⁻ᵏ = Aⁿ V - V Bⁿ`. -/
theorem sum_range_pow_comp_sub_comp_pow (A : F →L[R] F) (B : E →L[R] E) (V : E →L[R] F)
    (n : ℕ) :
    ∑ k ∈ range n, (A ^ k) ∘L (A ∘L V - V ∘L B) ∘L (B ^ (n - 1 - k)) =
      (A ^ n) ∘L V - V ∘L (B ^ n) := by
  have hterm : ∀ k ∈ range n, (A ^ k) ∘L (A ∘L V - V ∘L B) ∘L (B ^ (n - 1 - k)) =
      (A ^ (k + 1)) ∘L V ∘L (B ^ (n - (k + 1))) - (A ^ k) ∘L V ∘L (B ^ (n - k)) := fun k hk ↦ by
    have hk : n - k = n - (k + 1) + 1 := by
      have := mem_range.1 hk
      omega
    rw [hk, pow_succ' B, pow_succ A, show n - 1 - k = n - (k + 1) by omega]
    simp only [mul_def, sub_comp, comp_sub, comp_assoc]
  rw [sum_congr rfl hterm, sum_range_sub (fun k ↦ (A ^ k) ∘L V ∘L (B ^ (n - k)))]
  simp [one_def]

end ContinuousLinearMap

namespace Polynomial

variable {𝕜 E F : Type*} [CommRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul 𝕜 F]

/-- The **quasicommutator expansion** of `q = ∑ₙ cₙ Xⁿ` at `(A, B)`: the linear map
`T ↦ ∑ₙ cₙ ∑_{k < n} Aᵏ T Bⁿ⁻¹⁻ᵏ`, whose coefficient of `Aⁱ T Bʲ` is `c_{i+j+1}`. It sends
`A V - V B` to `q(A) V - V q(B)` (`Polynomial.quasicommutatorExpansion_comp_sub_comp`). -/
def quasicommutatorExpansion (q : 𝕜[X]) (A : F →L[𝕜] F) (B : E →L[𝕜] E) :
    (E →L[𝕜] F) →ₗ[𝕜] E →L[𝕜] F where
  toFun T := q.sum fun n c ↦ c • ∑ k ∈ range n, (A ^ k) ∘L T ∘L (B ^ (n - 1 - k))
  map_add' T S := by
    simp only [Polynomial.sum_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      sum_add_distrib, smul_add]
  map_smul' c T := by
    simp only [Polynomial.sum_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ smul_comm _ _ _

theorem quasicommutatorExpansion_apply (q : 𝕜[X]) (A : F →L[𝕜] F) (B : E →L[𝕜] E)
    (T : E →L[𝕜] F) :
    q.quasicommutatorExpansion A B T =
      q.sum fun n c ↦ c • ∑ k ∈ range n, (A ^ k) ∘L T ∘L (B ^ (n - 1 - k)) := by
  rw [quasicommutatorExpansion]
  rfl

/-- The expansion of the monomial `c Xⁿ` is `T ↦ c ∑_{k < n} Aᵏ T Bⁿ⁻¹⁻ᵏ`. -/
@[simp]
theorem quasicommutatorExpansion_monomial (n : ℕ) (c : 𝕜) (A : F →L[𝕜] F) (B : E →L[𝕜] E)
    (T : E →L[𝕜] F) :
    (monomial n c).quasicommutatorExpansion A B T =
      c • ∑ k ∈ range n, (A ^ k) ∘L T ∘L (B ^ (n - 1 - k)) := by
  rw [quasicommutatorExpansion_apply, sum_monomial_index]
  exact zero_smul _ _

/-- The expansion of a constant polynomial vanishes. -/
@[simp]
theorem quasicommutatorExpansion_C (c : 𝕜) (A : F →L[𝕜] F) (B : E →L[𝕜] E) :
    (C c).quasicommutatorExpansion A B = 0 := by
  ext1 T
  simp [← monomial_zero_left]

/-- The expansion of the zero polynomial vanishes. -/
@[simp]
theorem quasicommutatorExpansion_zero (A : F →L[𝕜] F) (B : E →L[𝕜] E) :
    (0 : 𝕜[X]).quasicommutatorExpansion A B = 0 := by
  simpa using quasicommutatorExpansion_C (0 : 𝕜) A B

/-- The expansion of `X` is the identity. -/
@[simp]
theorem quasicommutatorExpansion_X (A : F →L[𝕜] F) (B : E →L[𝕜] E) :
    (X : 𝕜[X]).quasicommutatorExpansion A B = LinearMap.id := by
  ext1 T
  simp [← monomial_one_one_eq_X, ContinuousLinearMap.one_def]

/-- The quasicommutator expansion is additive in the polynomial. -/
@[simp]
theorem quasicommutatorExpansion_add (q r : 𝕜[X]) (A : F →L[𝕜] F) (B : E →L[𝕜] E) :
    (q + r).quasicommutatorExpansion A B =
      q.quasicommutatorExpansion A B + r.quasicommutatorExpansion A B := by
  ext1 T
  simp only [LinearMap.add_apply, quasicommutatorExpansion_apply]
  exact sum_add_index _ _ _ (fun _ ↦ zero_smul _ _) fun _ _ _ ↦ add_smul _ _ _

/-- The quasicommutator expansion is homogeneous in the polynomial. -/
@[simp]
theorem quasicommutatorExpansion_smul (c : 𝕜) (q : 𝕜[X]) (A : F →L[𝕜] F) (B : E →L[𝕜] E) :
    (c • q).quasicommutatorExpansion A B = c • q.quasicommutatorExpansion A B := by
  ext1 T
  rw [LinearMap.smul_apply, quasicommutatorExpansion_apply, quasicommutatorExpansion_apply,
    sum_smul_index, Polynomial.sum_def, Polynomial.sum_def, smul_sum]
  · exact sum_congr rfl fun _ _ ↦ mul_smul _ _ _
  · exact fun _ ↦ zero_smul _ _

/-- The quasicommutator expansion commutes with negation of the polynomial. -/
@[simp]
theorem quasicommutatorExpansion_neg (q : 𝕜[X]) (A : F →L[𝕜] F) (B : E →L[𝕜] E) :
    (-q).quasicommutatorExpansion A B = -q.quasicommutatorExpansion A B := by
  ext1 T
  rw [← neg_one_smul 𝕜 q, quasicommutatorExpansion_smul, LinearMap.smul_apply,
    LinearMap.neg_apply, neg_one_smul]

/-- The quasicommutator expansion commutes with subtraction of polynomials. -/
@[simp]
theorem quasicommutatorExpansion_sub (q r : 𝕜[X]) (A : F →L[𝕜] F) (B : E →L[𝕜] E) :
    (q - r).quasicommutatorExpansion A B =
      q.quasicommutatorExpansion A B - r.quasicommutatorExpansion A B := by
  simp [sub_eq_add_neg]

/-- The expansion of the constant polynomial `1` vanishes. -/
@[simp]
theorem quasicommutatorExpansion_one (A : F →L[𝕜] F) (B : E →L[𝕜] E) :
    (1 : 𝕜[X]).quasicommutatorExpansion A B = 0 := by
  simpa using quasicommutatorExpansion_C (1 : 𝕜) A B

/-- The expansion of `Xⁿ` is `T ↦ ∑_{k < n} Aᵏ T Bⁿ⁻¹⁻ᵏ`. -/
@[simp]
theorem quasicommutatorExpansion_X_pow (n : ℕ) (A : F →L[𝕜] F) (B : E →L[𝕜] E)
    (T : E →L[𝕜] F) :
    (X ^ n : 𝕜[X]).quasicommutatorExpansion A B T =
      ∑ k ∈ range n, (A ^ k) ∘L T ∘L (B ^ (n - 1 - k)) := by
  rw [X_pow_eq_monomial, quasicommutatorExpansion_monomial, one_smul]

variable [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]

/-- **Leibniz rule for the quasicommutator expansion.** The operator form of the product rule
`D(qr)(a, b) = q(a) Dr(a, b) + Dq(a, b) r(b)` for divided differences. -/
theorem quasicommutatorExpansion_mul (q r : 𝕜[X]) (A : F →L[𝕜] F) (B : E →L[𝕜] E)
    (T : E →L[𝕜] F) :
    (q * r).quasicommutatorExpansion A B T =
      aeval A q ∘L r.quasicommutatorExpansion A B T +
        q.quasicommutatorExpansion A B T ∘L aeval B r := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    simp only [add_mul, quasicommutatorExpansion_add, LinearMap.add_apply, h₁, h₂, map_add,
      ContinuousLinearMap.add_comp]
    abel
  | monomial m c =>
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ h₁ h₂ =>
      simp only [mul_add, quasicommutatorExpansion_add, LinearMap.add_apply, h₁, h₂, map_add,
        ContinuousLinearMap.comp_add]
      abel
    | monomial n d =>
      simp only [monomial_mul_monomial, quasicommutatorExpansion_monomial, aeval_monomial,
        ← Algebra.smul_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum, smul_smul,
        Finset.sum_range_add, smul_add, ← smul_sum]
      rw [add_comm, mul_comm d c]
      congr 2
      · refine sum_congr rfl fun k _ ↦ ?_
        rw [show m + n - 1 - (m + k) = n - 1 - k by omega, pow_add A,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      · refine sum_congr rfl fun k hk ↦ ?_
        rw [show m + n - 1 - k = m - 1 - k + n by have := mem_range.1 hk; omega, pow_add B,
          ContinuousLinearMap.mul_def]
        simp only [ContinuousLinearMap.comp_assoc]

/-- **The divided-difference expansion of a quasicommutator.** The quasicommutator expansion of
`q` sends `A V - V B` to `q(A) V - V q(B)`. -/
theorem quasicommutatorExpansion_comp_sub_comp (q : 𝕜[X]) (A : F →L[𝕜] F) (B : E →L[𝕜] E)
    (V : E →L[𝕜] F) :
    q.quasicommutatorExpansion A B (A ∘L V - V ∘L B) = aeval A q ∘L V - V ∘L aeval B q := by
  simp only [quasicommutatorExpansion_apply, ContinuousLinearMap.sum_range_pow_comp_sub_comp_pow,
    aeval_def, eval₂_eq_sum, Polynomial.sum_def, ← Algebra.smul_def,
    ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ← sum_sub_distrib, smul_sub]

/-- **Finite spectral form of the quasicommutator expansion.** If `A = ∑ᵢ aᵢ Pᵢ` and
`B = ∑ⱼ bⱼ Qⱼ` for complete orthogonal families of idempotents `P` and `Q`, the expansion of `q`
is the Schur multiplier `T ↦ ∑ᵢⱼ Dq(aᵢ, bⱼ) Pᵢ T Qⱼ`, where
`Dq(a, b) = ∑ₙ cₙ ∑_{k < n} aᵏ bⁿ⁻¹⁻ᵏ` is the divided difference of `q`. -/
theorem quasicommutatorExpansion_sum_smul_sum_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : ι → F →L[𝕜] F} {Q : κ → E →L[𝕜] E} (hP : CompleteOrthogonalIdempotents P)
    (hQ : CompleteOrthogonalIdempotents Q) (a : ι → 𝕜) (b : κ → 𝕜) (q : 𝕜[X])
    (T : E →L[𝕜] F) :
    q.quasicommutatorExpansion (∑ i, a i • P i) (∑ j, b j • Q j) T =
      ∑ i, ∑ j, (q.sum fun n c ↦ c * ∑ k ∈ range n, a i ^ k * b j ^ (n - 1 - k)) •
        P i ∘L T ∘L Q j := by
  have hA (k : ℕ) : (∑ i, a i • P i) ^ k = ∑ i, a i ^ k • P i := by
    simpa using hP.aeval_sum_smul a (X ^ k : 𝕜[X])
  have hB (k : ℕ) : (∑ j, b j • Q j) ^ k = ∑ j, b j ^ k • Q j := by
    simpa using hQ.aeval_sum_smul b (X ^ k : 𝕜[X])
  simp only [quasicommutatorExpansion_apply, hA, hB, ContinuousLinearMap.finsetSum_comp,
    ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, Polynomial.sum_def, smul_sum, sum_smul, mul_sum, smul_smul]
  refine (sum_congr rfl fun n _ ↦ (sum_congr rfl fun k _ ↦ sum_comm).trans sum_comm).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ((sum_congr rfl fun n _ ↦ sum_comm).trans sum_comm).trans ?_
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun n _ ↦ sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm (b j ^ _)]

end Polynomial
