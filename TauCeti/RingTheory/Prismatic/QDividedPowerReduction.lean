/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Lucas
public import TauCeti.RingTheory.DividedPowerAlgebra.RankOne

/-!
# Divided powers after reduction by a q-integer

Suppose `[n]_q! bₙ = yⁿ` in an algebra on which all q-factorials act regularly.
Modulo `[p]_q` for prime `p`, the family `b₀, bₚ, b₂ₚ, …` satisfies the ordinary
divided-power product rule, hence defines a map from the rank-one divided power
algebra. Every `bₙ` reduces to the product of a low monomial and a divided power.
The q-Lucas congruence handles the carries without inverting p or any factorial.

This gives the product law in the one-variable calculation of Bhatt and Scholze,
*Prisms and prismatic cohomology*, §12.2.
-/

public noncomputable section

namespace TauCeti.Prismatic.QDividedPower

open QCrys Ideal

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {q : A} {y : B}
  {b : ℕ → B} {p : ℕ} (hp : p.Prime) (hreg : ∀ n, IsSMulRegular B (qFactorial q n))
  (hb : ∀ n, qFactorial q n • b n = y ^ n)

local notation "J" => span {algebraMap A B (qInteger q p)}
local notation "π" => Ideal.Quotient.mk (span {algebraMap A B (qInteger q p)})

include hb in
/-- The degree-zero divided monomial is one. -/
theorem zero_eq_one : b 0 = 1 := by
  simpa using hb 0

include hreg hb in
/-- The product of normalized monomials before reduction. -/
theorem mul_eq_gaussianBinomial_smul (m n : ℕ) :
    b m * b n = gaussianBinomial q (m + n) m • b (m + n) := by
  apply hreg m
  apply hreg n
  dsimp only
  rw [← smul_mul_assoc, hb, ← mul_smul_comm, hb, ← pow_add, ← hb,
    smul_smul, smul_smul, mul_comm _ (gaussianBinomial _ _ _), ← mul_assoc,
    mul_right_comm, gaussianBinomial_add_mul_qFactorial_mul_qFactorial]

private theorem mk_smul_eq_of_dvd {s t : A} (h : qInteger q p ∣ s - t) (x : B) :
    π (s • x) = π (t • x) := by
  rw [Ideal.Quotient.eq, ← sub_smul, Algebra.smul_def, mem_span_singleton]
  exact dvd_mul_of_dvd_left (map_dvd (algebraMap A B) h) _

include hp hreg hb in
/-- The reduced monomials in degrees divisible by `p` satisfy the ordinary
divided-power multiplication law. -/
theorem mk_mul_multiples (m n : ℕ) :
    π (b (p * m)) * π (b (p * n)) = (m + n).choose m • π (b (p * (m + n))) := by
  rw [← map_mul, mul_eq_gaussianBinomial_smul hreg hb, ← Nat.mul_add,
    mk_smul_eq_of_dvd (qInteger_dvd_gaussianBinomial_mul_sub_choose hp q (m + n) m),
    Nat.cast_smul_eq_nsmul, map_nsmul]

include hp hreg hb in
/-- The residual digit is unchanged when translated by a whole block. -/
theorem mk_mul_low {r : ℕ} (hr : r < p) (n : ℕ) :
    π (b (p * n)) * π (b r) = π (b (p * n + r)) := by
  have h : qInteger q p ∣ gaussianBinomial q (p * n + r) (p * n) - 1 := by
    simpa using qInteger_dvd_gaussianBinomial_sub hp hr hp.pos q n n
  rw [← map_mul, mul_eq_gaussianBinomial_smul hreg hb, mk_smul_eq_of_dvd h, one_smul]

include hp hreg hb in
/-- Every normalized monomial splits according to quotient and remainder. -/
theorem mk_eq_mul_div_mod (n : ℕ) :
    π (b n) = π (b (p * (n / p))) * π (b (n % p)) := by
  rw [mk_mul_low hp hreg hb (Nat.mod_lt _ hp.pos), Nat.div_add_mod]

include hp hreg hb in
/-- Carrying between low digits kills the entire product after reduction. -/
theorem mk_mul_low_eq_zero {r s : ℕ} (hr : r < p) (hs : s < p) (hc : p ≤ r + s) :
    π (b r) * π (b s) = 0 := by
  have h : qInteger q p ∣ gaussianBinomial q (r + s) r - 0 := by
    have h' := qInteger_dvd_gaussianBinomial_sub hp
      (show r + s - p < p by omega) hr q 1 0
    rw [Nat.mul_one, Nat.add_sub_of_le hc, Nat.mul_zero, Nat.zero_add,
      gaussianBinomial_eq_zero_of_lt _ (show r + s - p < r by omega), mul_zero] at h'
    exact h'
  rw [← map_mul, mul_eq_gaussianBinomial_smul hreg hb, mk_smul_eq_of_dvd h, zero_smul, map_zero]

variable (S : Type*) [CommRing S] [Algebra S (B ⧸ span {algebraMap A B (qInteger q p)})]

/-- The ordinary rank-one divided power algebra acting through the block generators
in the reduction. The coefficient algebra structure on the reduction is arbitrary. -/
def blockMap : DividedPowerAlgebra S S →ₐ[S] (B ⧸ J) :=
  DividedPowerAlgebra.liftRankOne (fun n ↦ π (b (p * n)))
    (by rw [Nat.mul_zero, zero_eq_one hb, map_one]) (mk_mul_multiples hp hreg hb)

/-- Each divided power of one is carried to a normalized monomial. -/
@[simp]
theorem blockMap_dp (n : ℕ) :
    blockMap hp hreg hb S (DividedPowerAlgebra.dp S n (1 : S)) = π (b (p * n)) :=
  DividedPowerAlgebra.liftRankOne_dp_at_one _ _ _ _

end TauCeti.Prismatic.QDividedPower
