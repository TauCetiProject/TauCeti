/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.RingTheory.Jacobson.Ideal
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.RingTheory.DividedPowers.DPMorphism
import TauCeti.RingTheory.DividedPowers.Induced
import TauCeti.RingTheory.DividedPowers.RegularFactorial

/-!
# The largest divided power structure on rings with regular factorials

Let `A` be a commutative semiring in which every factorial `n !` is a regular element (for
instance, a ring in which a natural number `p` is regular and every integer coprime to `p` is a
unit, such as a `p`-torsion-free ring with `p` in its Jacobson radical). For every
`x ∈ TauCeti.factorialDvdPowIdeal A` and `n ≠ 0`, the unique `y : A` with `n ! * y = x ^ n` again
lies in `factorialDvdPowIdeal A` (`TauCeti.mem_factorialDvdPowIdeal_of_factorial_mul_eq_pow`).

Hence `factorialDvdPowIdeal A` carries a unique divided power structure
`TauCeti.dividedPowers_factorialDvdPowIdeal`, which is maximal among all divided power ideals of
`A` and terminal for divided power morphisms into `A`.

## Main definitions

* `TauCeti.dividedPowers_factorialDvdPowIdeal`: the divided power structure on
  `TauCeti.factorialDvdPowIdeal A` when every factorial `n !` is regular in `A`.

## Main results

* `TauCeti.mem_factorialDvdPowIdeal_of_factorial_mul_eq_pow`: closure of `𝔡(A)` under dividing
  `x ^ n` by `n !` for `n ≠ 0` when `n !` is regular.
* `TauCeti.dividedPowers_factorialDvdPowIdeal_dpow_eq_iff`: characterization
  `γₙ(x) = y ↔ n! * y = x ^ n`.
* `TauCeti.dividedPowers_eq_dividedPowers_factorialDvdPowIdeal`: uniqueness on `𝔡(A)`.
* `TauCeti.dpow_eq_dividedPowers_factorialDvdPowIdeal`: every divided power structure on an ideal
  `I` of `A` agrees with `dividedPowers_factorialDvdPowIdeal` on `I`.
* `TauCeti.isDPMorphism_to_dividedPowers_factorialDvdPowIdeal`: every ring homomorphism into `A`
  is a divided power morphism from any divided power ideal into `𝔡(A)`.
* `TauCeti.isSMulRegular_natCast_of_isSMulRegular_of_coprime_isUnit` and
  `TauCeti.isSMulRegular_natCast_of_isSMulRegular_of_mem_jacobson`: regularity of every nonzero
  natural number (hence every factorial) from regularity of `p` when integers coprime to `p` are
  units (in particular when `p ∈ Ring.jacobson S`).

## References

* P. Berthelot and A. Ogus, *Notes on crystalline cohomology*, Princeton University Press, 1978,
  §3 (divided powers and uniqueness in the absence of torsion).
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/PadicComparison/Descent/TestCategory.lean` (`New.Variety.pdIdeal`) and
  `src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean` (`New.Variety.HasUniqueDiv`).
-/

public section

open scoped Nat

namespace TauCeti

section RegularFactorial

variable {A : Type*} [CommSemiring A]

/-- If `x ∈ 𝔡(A)`, `n ≠ 0`, `n !` is regular in `A`, and `n ! * y = x ^ n`, then `y ∈ 𝔡(A)`. -/
theorem mem_factorialDvdPowIdeal_of_factorial_mul_eq_pow {x y : A}
    (hx : x ∈ factorialDvdPowIdeal A) {n : ℕ} (hn : n ≠ 0)
    (hreg : IsSMulRegular A (n ! : A)) (hxy : (n ! : A) * y = x ^ n) :
    y ∈ factorialDvdPowIdeal A := by
  refine mem_factorialDvdPowIdeal.mpr fun m ↦ ?_
  obtain ⟨c, hc⟩ := mem_factorialDvdPowIdeal.mp hx (m * n)
  refine ⟨Nat.uniformBell m n * c, (hreg.pow m) ?_⟩
  have hbell : (Nat.uniformBell m n * n ! ^ m * m ! : A) = ((m * n)! : A) := by
    simpa using congrArg (Nat.cast : ℕ → A) (Nat.uniformBell_mul_eq m hn)
  simp only [smul_eq_mul]
  calc (n ! : A) ^ m * y ^ m = ((n ! : A) * y) ^ m := (mul_pow _ _ m).symm
    _ = x ^ (m * n) := by rw [hxy, ← pow_mul, mul_comm m n]
    _ = ((m * n)! : A) * c := hc
    _ = (n ! : A) ^ m * ((m ! : A) * (Nat.uniformBell m n * c)) := by rw [← hbell]; ring

/-- The canonical divided power structure on `TauCeti.factorialDvdPowIdeal A` when every factorial
`n !` is a regular element of `A`, sending `x ∈ 𝔡(A)` to the unique `y` with `n ! * y = x ^ n`. -/
noncomputable def dividedPowers_factorialDvdPowIdeal (h : ∀ n : ℕ, IsSMulRegular A (n ! : A)) :
    DividedPowers (factorialDvdPowIdeal A) :=
  DividedPowers.ofIsSMulRegularFactorial h fun _ hx n hn ↦
    let ⟨y, hy⟩ := mem_factorialDvdPowIdeal.mp hx n
    ⟨y, mem_factorialDvdPowIdeal_of_factorial_mul_eq_pow hx hn (h n) hy.symm, hy.symm⟩

/-- For `x ∈ 𝔡(A)`, the divided power `γₙ(x)` of `dividedPowers_factorialDvdPowIdeal h` is
characterized by `n ! * y = x ^ n`. -/
theorem dividedPowers_factorialDvdPowIdeal_dpow_eq_iff
    (h : ∀ n : ℕ, IsSMulRegular A (n ! : A)) {n : ℕ} {x y : A}
    (hx : x ∈ factorialDvdPowIdeal A) :
    (dividedPowers_factorialDvdPowIdeal h).dpow n x = y ↔ (n ! : A) * y = x ^ n :=
  DividedPowers.ofIsSMulRegularFactorial_dpow_eq_iff h _ hx

/-- `dividedPowers_factorialDvdPowIdeal h` is the unique divided power structure on `𝔡(A)`. -/
theorem dividedPowers_eq_dividedPowers_factorialDvdPowIdeal
    (h : ∀ n : ℕ, IsSMulRegular A (n ! : A)) (δ : DividedPowers (factorialDvdPowIdeal A)) :
    δ = dividedPowers_factorialDvdPowIdeal h :=
  DividedPowers.eq_of_isSMulRegular_factorial h δ (dividedPowers_factorialDvdPowIdeal h)

/-- Every divided power structure `δ` on any ideal `I` of `A` agrees on `I` with
`dividedPowers_factorialDvdPowIdeal h`. -/
theorem dpow_eq_dividedPowers_factorialDvdPowIdeal
    (h : ∀ n : ℕ, IsSMulRegular A (n ! : A)) {I : Ideal A} (δ : DividedPowers I)
    {n : ℕ} {x : A} (hx : x ∈ I) :
    δ.dpow n x = (dividedPowers_factorialDvdPowIdeal h).dpow n x :=
  ((dividedPowers_factorialDvdPowIdeal_dpow_eq_iff h (δ.le_factorialDvdPowIdeal hx)).mpr
    (δ.factorial_mul_dpow_eq_pow hx)).symm

/-- Every ring homomorphism `f : R →+* A` into a commutative semiring with regular factorials is a
divided power morphism from any divided power ideal `(I, δ)` of `R` into
`(𝔡(A), dividedPowers_factorialDvdPowIdeal h)`. -/
theorem isDPMorphism_to_dividedPowers_factorialDvdPowIdeal
    {R : Type*} [CommSemiring R] {I : Ideal R} (δ : DividedPowers I)
    (h : ∀ n : ℕ, IsSMulRegular A (n ! : A)) (f : R →+* A) :
    DividedPowers.IsDPMorphism δ (dividedPowers_factorialDvdPowIdeal h) f :=
  DividedPowers.isDPMorphism_of_isSMulRegular_factorial δ (dividedPowers_factorialDvdPowIdeal h)
    (Ideal.map_le_iff_le_comap.mpr
      (δ.le_factorialDvdPowIdeal.trans (factorialDvdPowIdeal_le_comap f))) h

end RegularFactorial

section RegularCriterion

/-- If `p : ℕ` is regular in a semiring `A` and every natural number coprime to `p` is a unit in
`A`, then every nonzero natural number `k` is regular in `A` (in particular, every factorial `n !`
is regular in `A`). -/
theorem isSMulRegular_natCast_of_isSMulRegular_of_coprime_isUnit
    {A : Type*} [Semiring A] {p : ℕ} (hp : IsSMulRegular A (p : A))
    (hcop : ∀ m : ℕ, Nat.Coprime p m → IsUnit (m : A)) {k : ℕ} (hk : k ≠ 0) :
    IsSMulRegular A (k : A) := by
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_left k (p ^ k)
  have hcop_m : Nat.Coprime p m := Nat.coprime_of_dvd fun q hq hqp hqm ↦ by
    have hv_le : k.factorization q ≤ k :=
      (Nat.lt_pow_self hq.one_lt).le.trans
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (Nat.ordProj_dvd k q))
    have hv : q ^ k.factorization q ∣ Nat.gcd k (p ^ k) :=
      Nat.dvd_gcd (Nat.ordProj_dvd k q)
        ((Nat.pow_dvd_pow q hv_le).trans (pow_dvd_pow_of_dvd hqp k))
    refine Nat.pow_succ_factorization_not_dvd hk hq ?_
    rw [pow_succ]
    exact (mul_dvd_mul hv hqm).trans (dvd_of_eq hm.symm)
  obtain ⟨d, hd⟩ := Nat.gcd_dvd_right k (p ^ k)
  have hg : IsSMulRegular A (Nat.gcd k (p ^ k) : A) :=
    IsSMulRegular.of_mul (a := (d : A)) <| by
      rw [← Nat.cast_mul, mul_comm d _, ← hd, Nat.cast_pow]
      exact hp.pow k
  rw [hm, Nat.cast_mul]
  exact hg.mul ((hcop m hcop_m).isSMulRegular (M := A))

/-- If `p : ℕ` is regular in a commutative ring `S` and lies in `Ring.jacobson S` (for instance, if
`S` is `p`-torsion-free and `p`-adically complete), then every nonzero natural number `k` is regular
in `S`. -/
theorem isSMulRegular_natCast_of_isSMulRegular_of_mem_jacobson
    {S : Type*} [CommRing S] {p : ℕ} (hp : IsSMulRegular S (p : S))
    (hjac : (p : S) ∈ Ring.jacobson S) {k : ℕ} (hk : k ≠ 0) :
    IsSMulRegular S (k : S) := by
  refine isSMulRegular_natCast_of_isSMulRegular_of_coprime_isUnit hp (fun m hcop ↦ ?_) hk
  obtain ⟨a, b, hab⟩ := hcop.isCoprime.map (Int.castRingHom S)
  simp only [map_natCast] at hab
  have hbm : b * (m : S) = p * -a + 1 := by linear_combination hab
  exact isUnit_of_mul_isUnit_right (x := b) (hbm ▸ Ring.mem_jacobson_iff.mp hjac (-a))

end RegularCriterion

end TauCeti
