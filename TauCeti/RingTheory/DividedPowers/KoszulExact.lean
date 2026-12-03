/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Bijective
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-!
# Koszul exactness on the divided power line

Let `B → E` be `p`-adically complete commutative algebras over a commutative ring `A`, with `p`
regular on `E`. Suppose `E` carries a topological `B`-basis `u a * y n` (`a : I`, `n : ℕ`) with
`u i₀ = 1` and divided-power elements `y n` satisfying `(algebraMap B E t - v) ^ n = n ! * y n`
for some `t : B` and unit `v : E`. Given a `B`-algebra endomorphism `γ` of `E` scaling `v` by
`q + 1` (with `p ^ 3 ∣ q`) and each `u a` (`a ≠ i₀`) by `η + 1` (with `p * η ∣ q`), this file
proves that after base change to any `A`-algebra `K` in which `q` is a unit, the Koszul sequence
`0 → K ⊗[A] B → K ⊗[A] E →^{γ - 1} K ⊗[A] E → 0` is exact.

The argument has three parts:

1. **Taylor expansion for divided powers** (`TauCeti.exists_dividedPower_taylor`): since `p` and
   `t - v` lie in `TauCeti.factorialDvdPowIdeal`, the polynomial `((t - v) + p X) ^ (n + 1)` is
   divisible by `(n + 1)!` in `E[X]`. Evaluating the quotient polynomial at `0` and at `-q v / p`
   via `Polynomial.binomExpansion` yields `γ (y (n + 1)) = y (n + 1) - q v (y n + p w)`.
2. **Shift and homotopy operators** (`TauCeti.exists_dividedPowerLine_operators`): extending linear
   maps from the free `B`-module `T` along the completion bijection `j : T →ₗ[B] E` constructs a
   retraction `κ : E →ₗ[B] B` and endomorphisms `S, W, G : Module.End B E` satisfying
   `γ ∘ S - S = q v (1 - p W)` and `m ∘ (q t κ) - q v = S ∘ G`.
3. **Koszul exactness after inverting `q`** (`TauCeti.exact_baseChange_dividedPowerLine`): derived
   `p`-completeness makes `1 - p W` bijective on `E`; since `v` is a unit in `E` and `q` is a unit
   in `K`, the base-changed operators `q v (1 - p W)` and `q v` are bijective on `K ⊗[A] E`,
   yielding exactness of `0 → K ⊗[A] B → K ⊗[A] E →^{γ - 1} K ⊗[A] E → 0`.

## Main results

* `TauCeti.isSMulRegular_factorial_of_mem_factorialDvdPowIdeal`: if `p` is regular on `E` and lies
  in `factorialDvdPowIdeal E`, then every factorial `n !` is regular on `E`.
* `TauCeti.exists_dividedPower_taylor`: first-order Taylor expansion of divided powers under a
  ring endomorphism fixing `t` and scaling `v` by `1 + q` with `p ^ 3 ∣ q`.
* `TauCeti.exists_dividedPowerLine_operators`: constructs the retraction `κ` and shift/homotopy
  endomorphisms `S, W, G` on a `p`-adically complete divided power line.
* `TauCeti.exact_baseChange_of_dividedPowerLine_operators`: deduces Koszul exactness of the
  base-changed sequence from the retraction and shift/homotopy operator identities.
* `TauCeti.exact_baseChange_dividedPowerLine`: exactness of the Koszul sequence
  `0 → K ⊗[A] B → K ⊗[A] E →^{γ - 1} K ⊗[A] E → 0` after inverting `q`.

## References

* ShortProof, `grh/src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean` in
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207>,
  Apache 2.0, Copyright 2026 Anthropic, PBC. The Taylor step, operator construction, and Koszul
  exactness theorem follow `New.Variety.koszulExact_pd_line`.
* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013),
  Lemmas 4.5 and 5.5.
* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  Lemma 7.3.
-/

public section

open scoped Nat Polynomial TensorProduct

namespace TauCeti

/-- If `p` is regular on `E` and lies in `factorialDvdPowIdeal E`, then every factorial `n !` is
regular on `E` (since `n ! ∣ p ^ n` in `E`). -/
theorem isSMulRegular_factorial_of_mem_factorialDvdPowIdeal {E : Type*} [CommSemiring E]
    {p : ℕ} (hp_reg : IsSMulRegular E p) (hp_dp : (p : E) ∈ factorialDvdPowIdeal E) (n : ℕ) :
    IsSMulRegular E (n !) := by
  obtain ⟨c, hc⟩ := mem_factorialDvdPowIdeal.mp hp_dp n
  have hpow : IsSMulRegular E ((p : E) ^ n) := by
    simpa [IsSMulRegular, ← nsmul_eq_mul, ← Nat.cast_pow] using hp_reg.pow n
  rw [hc, mul_comm] at hpow
  simpa [IsSMulRegular, ← nsmul_eq_mul] using hpow.of_mul

/-- **First-order Taylor expansion for divided powers.** Let `y : ℕ → E` satisfy
`(t - v) ^ n = n ! * y n`, where `p` is regular on `E` and lies in `factorialDvdPowIdeal E`. If a
ring endomorphism `γ` of `E` fixes `t` and satisfies `γ v = (q + 1) * v` with `p ^ 3 ∣ q`, then
`γ (y (n + 1)) = y (n + 1) - q * v * (y n + p * w)` for some `w : E`. -/
theorem exists_dividedPower_taylor {E : Type*} [CommRing E] {p : ℕ}
    (hp_reg : IsSMulRegular E p) (hp_dp : (p : E) ∈ factorialDvdPowIdeal E)
    (γ : E →+* E) {t v q : E} {y : ℕ → E}
    (hy : ∀ n, (t - v) ^ n = (n ! : E) * y n)
    (hγt : γ t = t) (hγv : γ v = (q + 1) * v) (hq : (p : E) ^ 3 ∣ q) (n : ℕ) :
    ∃ w : E, γ (y (n + 1)) = y (n + 1) - q * v * (y n + (p : E) * w) := by
  obtain ⟨d, rfl⟩ := hq
  let x : E := t - v
  let z : E := -(d * v)
  have h_mem_pd : Polynomial.C x + Polynomial.X * Polynomial.C (p : E) ∈
      factorialDvdPowIdeal E[X] :=
    (factorialDvdPowIdeal _).add_mem
      (map_mem_factorialDvdPowIdeal Polynomial.C (mem_factorialDvdPowIdeal.mpr fun k ↦ ⟨y k, hy k⟩))
      (Ideal.mul_mem_left _ Polynomial.X (map_mem_factorialDvdPowIdeal Polynomial.C hp_dp))
  obtain ⟨P, hP⟩ := mem_factorialDvdPowIdeal.mp h_mem_pd (n + 1)
  have hreg : IsSMulRegular E ((n + 1)! : E) := by
    simpa [IsSMulRegular, ← nsmul_eq_mul] using
      isSMulRegular_factorial_of_mem_factorialDvdPowIdeal hp_reg hp_dp (n + 1)
  have h_eval_zero : P.eval 0 = y (n + 1) :=
    hreg (by simpa [x, hy] using (congrArg (Polynomial.eval 0) hP).symm)
  have h_deriv_zero : P.derivative.eval 0 = (p : E) * y n := by
    have h_deriv : ((n + 1 : ℕ) : E) * ((n ! : E) * y n) * (p : E) =
        ((n + 1)! : E) * P.derivative.eval 0 := by
      simpa [Polynomial.derivative_pow, x, hy] using
        congrArg (fun Q : E[X] ↦ Q.derivative.eval 0) hP
    apply hreg
    push_cast [Nat.factorial_succ] at h_deriv ⊢
    linear_combination -h_deriv
  have h_eval_pt : P.eval ((p : E) ^ 2 * z) = γ (y (n + 1)) := by
    have h₁ : (x + (p : E) ^ 2 * z * (p : E)) ^ (n + 1) =
        ((n + 1)! : E) * P.eval ((p : E) ^ 2 * z) := by
      simpa using congrArg (Polynomial.eval ((p : E) ^ 2 * z)) hP
    have hγx : γ (t - v) = x + (p : E) ^ 3 * z := by
      simp only [map_sub, hγt, hγv, x, z]
      ring
    have h₂ : (x + (p : E) ^ 3 * z) ^ (n + 1) = ((n + 1)! : E) * γ (y (n + 1)) := by
      simpa [hγx] using congrArg γ (hy (n + 1))
    apply hreg
    linear_combination h₂ - h₁
  obtain ⟨k, hk⟩ := P.binomExpansion 0 ((p : E) ^ 2 * z)
  rw [zero_add, h_eval_pt, h_eval_zero, h_deriv_zero] at hk
  refine ⟨z * k, ?_⟩
  simp only [z] at hk ⊢
  linear_combination hk

/-- **Shift and homotopy operators on a divided power line.** On a `p`-adically complete `B`-algebra
`E` with topological basis `u a * y n` (`u i₀ = 1`, `(t - v) ^ n = n ! * y n`) and an endomorphism
`γ` scaling `v` by `q + 1` (`p ^ 3 ∣ q`) and `u a` (`a ≠ i₀`) by `η + 1` (`p * η ∣ q`), there
exist a `B`-linear retraction `κ : E →ₗ[B] B` and `S, W, G : Module.End B E` satisfying
`κ ∘ m = 1`, `γ ∘ S - S = q • v • (1 - p • W)`, and `m ∘ (q • t • κ) - q • v • 1 = S ∘ G`. -/
theorem exists_dividedPowerLine_operators {A B E T I : Type*}
    [CommRing A] [CommRing B] [CommRing E] [Algebra A B] [Algebra A E] [Algebra B E]
    [IsScalarTower A B E] [AddCommGroup T] [Module B T] {p : ℕ}
    [IsAdicComplete (Ideal.span {(p : B)}) B] [IsAdicComplete (Ideal.span {(p : E)}) E]
    (hp_reg : IsSMulRegular E p) {b : Module.Basis (I × ℕ) B T} {j : T →ₗ[B] E}
    (hj : Function.Bijective (AdicCompletion.map (Ideal.span {(p : B)}) j))
    {i₀ : I} {u : I → E} {y : ℕ → E} {v : E} {t : B} {q : A}
    (hb : ∀ a n, j (b (a, n)) = u a * y n)
    (hy : ∀ n, (algebraMap B E t - v) ^ n = (n ! : E) * y n)
    (hu₀ : u i₀ = 1) (hq_dvd : (p : A) ^ 3 ∣ q) (γ : E →ₐ[B] E)
    (hγv : γ v = (q + 1) • v)
    (hγu : ∀ a, a ≠ i₀ → ∃ η : A, γ (u a) = (η + 1) • u a ∧ (p : A) * η ∣ q) :
    ∃ (κ : E →ₗ[B] B) (S W G : Module.End B E),
      κ ∘ₗ Algebra.linearMap B E = LinearMap.id ∧
      γ.toLinearMap ∘ₗ S - S = q • v • (1 - (p : B) • W) ∧
      Algebra.linearMap B E ∘ₗ (q • t • κ) - q • v • (1 : Module.End B E) = S ∘ₗ G := by
  classical
  have hE_c : IsAdicComplete (Ideal.span {(p : B)}) E :=
    (IsAdicComplete.map_algebraMap_iff (Ideal.span {(p : B)}) (S := E) E).mp
      (by simpa [Ideal.map_span] using ‹IsAdicComplete (Ideal.span {(p : E)}) E›)
  have hp_dp : (p : E) ∈ factorialDvdPowIdeal E :=
    span_natCast_le_factorialDvdPowIdeal E p (Ideal.mem_span_singleton_self _)
  have hy₀ : y 0 = 1 := by simpa using (hy 0).symm
  choose! η hγu c hη using hγu
  choose w hw using fun n ↦ (by
    simpa [Algebra.smul_def] using exists_dividedPower_taylor hp_reg hp_dp γ.toRingHom hy
      (γ.commutes t) (by simpa [Algebra.smul_def] using hγv)
      (by simpa [map_pow, map_natCast] using map_dvd (algebraMap A E) hq_dvd) n :
    ∃ w : E, γ (y (n + 1)) = y (n + 1) - q • v * (y n + (p : E) * w))
  have h_ext_E := AdicCompletion.bijective_comp_of_map_bijective (P := E) hj
  have h_ext (g : I × ℕ → E) : ∃ f : E →ₗ[B] E, ∀ x, f (j x) = b.constr B g x := by
    simpa [LinearMap.ext_iff] using h_ext_E.surjective (b.constr B g)
  choose F hF using h_ext
  obtain ⟨κ, hκ⟩ : ∃ κ : E →ₗ[B] B, ∀ x, κ (j x) = b.repr x (i₀, 0) := by simpa [LinearMap.ext_iff]
    using (AdicCompletion.bijective_comp_of_map_bijective (P := B) hj).surjective (b.coord (i₀, 0))
  let S : Module.End B E :=
    F fun (a, n) ↦ if a = i₀ then -y (n + 1) else (p : A) • c a • v * j (b (a, n))
  let W : Module.End B E := -F fun (a, n) ↦ if a = i₀ then w n else
    c a • γ (u a) * (y n - γ v * match n with | 0 => 0 | k + 1 => y k + (p : E) * w k)
  let G : Module.End B E := F fun (a, n) ↦ if a = i₀ then
    -q • j ((n + 1 : B) • b (a, n) - match n with | 0 => 0 | k + 1 => t • b (a, k))
    else -η a • j (b (a, n))
  refine ⟨κ, S, W, G, by simpa [hb, hu₀, hy₀, LinearMap.ext_ring_iff] using hκ (b (i₀, 0)), ?_, ?_⟩
  · refine h_ext_E.injective (b.ext fun (a, n) ↦ ?_)
    by_cases ha : a = i₀ <;> rcases n with _ | n <;> simp +zetaDelta [hF, ha]
    · simp [Algebra.smul_def, hw, hy₀, hb, hu₀]; ring
    · simp [Algebra.smul_def, hw, hb, hu₀]; ring
    · simp [Algebra.smul_def, hη a, hb, hy₀, hγv, ha, hγu]; ring
    · simp [Algebra.smul_def, hη a, hb, hγv, ha, hγu, hw]; ring
  · refine h_ext_E.injective (b.ext fun (a, n) ↦
      isSMulRegular_factorial_of_mem_factorialDvdPowIdeal hp_reg hp_dp n ?_)
    by_cases ha : a = i₀ <;> rcases n with _ | n <;> simp +zetaDelta [hF, hκ, ha]
    · simp only [Algebra.smul_def, hb, hu₀, hy₀, mul_one]
      linear_combination (algebraMap A E q) * (by simpa using hy 1 : algebraMap B E t - v = y 1)
    · have hyn := hy (n + 1); have hys := hy (n + 2)
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hyn hys
      simp only [Algebra.smul_def, hb, hu₀, one_mul, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
      linear_combination (algebraMap A E q) * (hys - (algebraMap B E t - v) * hyn)
    · simp [Algebra.smul_def, hη a, ha, hb, hy₀]; ring
    · simp [Algebra.smul_def, hη a, ha, hb]; ring

/-- **Koszul exactness from shift and homotopy operators.** Given a `B`-linear retraction
`κ : E →ₗ[B] B` and endomorphisms `S, W, G : Module.End B E` on a `p`-adically complete `B`-algebra
`E` satisfying `κ ∘ m = 1`, `γ ∘ S - S = q • v • (1 - p • W)`, and
`m ∘ (q • t • κ) - q • v • 1 = S ∘ G`, if `v` is a unit of `E` and `q` is a unit in an
`A`-algebra `K`, then `0 → K ⊗[A] B → K ⊗[A] E →^{γ - 1} K ⊗[A] E → 0` is exact. -/
theorem exact_baseChange_of_dividedPowerLine_operators {A B E K : Type*}
    [CommRing A] [CommRing B] [CommRing E] [CommRing K]
    [Algebra A B] [Algebra A E] [Algebra B E] [IsScalarTower A B E] [Algebra A K]
    {p : ℕ} [IsAdicComplete (Ideal.span {(p : E)}) E]
    {v : E} {t : B} {q : A} (hv : IsUnit v) (hq_unit : IsUnit (algebraMap A K q))
    (γ : E →ₐ[B] E) (κ : E →ₗ[B] B) (S W G : Module.End B E)
    (hκ : κ ∘ₗ Algebra.linearMap B E = LinearMap.id)
    (hS : γ.toLinearMap ∘ₗ S - S = q • v • (1 - (p : B) • W))
    (hG : Algebra.linearMap B E ∘ₗ (q • t • κ) - q • v • (1 : Module.End B E) = S ∘ₗ G) :
    let mK : K ⊗[A] B →ₗ[K] K ⊗[A] E := ((Algebra.linearMap B E).restrictScalars A).baseChange K
    let gK : K ⊗[A] E →ₗ[K] K ⊗[A] E := ((γ.toLinearMap.restrictScalars A).baseChange K) - .id
    Function.Injective mK ∧ Function.Exact mK gK ∧ Function.Surjective gK := by
  have hE_c : IsAdicComplete (Ideal.span {(p : B)}) E :=
    (IsAdicComplete.map_algebraMap_iff (Ideal.span {(p : B)}) (S := E) E).mp
      (by simpa [Ideal.map_span] using ‹IsAdicComplete (Ideal.span {(p : E)}) E›)
  have hE_dc : IsDerivedComplete (Ideal.span {(p : B)}) E := .of_isAdicComplete
  have h_one_sub (W' : Module.End B E) : Function.Bijective (1 - (p : B) • W' : Module.End B E) :=
    ⟨fun x z hxz ↦ by
      have ht : telescope E (p : B) (fun n ↦ (W' ^ n) x) =
          telescope E (p : B) (fun n ↦ (W' ^ n) z) := funext fun n ↦ by
        simpa [telescope_apply, pow_succ, mul_apply_eq_comp, map_sub, map_smul] using
          congrArg (W' ^ n) hxz
      simpa using congrFun
        ((isDerivedComplete_iff.mp hE_dc (p : B) (Ideal.mem_span_singleton_self _)).injective ht) 0,
    fun x ↦ hE_dc.subset_range_of_subset_range_add_smul hE_dc (Ideal.mem_span_singleton_self _)
      (1 - (p : B) • W' : Module.End B E) (S := Set.univ) (fun a _ ↦
        ⟨(1 - (p : B) • W') a, ⟨a, rfl⟩, (p : B) • W' a, ⟨W' a, trivial, rfl⟩, by simp⟩) trivial⟩
  let mK : K ⊗[A] B →ₗ[K] K ⊗[A] E := ((Algebra.linearMap B E).restrictScalars A).baseChange K
  let bcE (f : Module.End B E) : Module.End K (K ⊗[A] E) := (f.restrictScalars A).baseChange K
  have h_bij (W' : Module.End B E) : Function.Bijective (bcE (q • v • (1 - (p : B) • W'))) := by
    have hcomp : ⇑(bcE (q • v • (1 - (p : B) • W'))) =
        (algebraMap A K q • ·) ∘ ⇑(bcE (v • (1 - (p : B) • W'))) := funext fun _ ↦ by simp [bcE]
    rw [hcomp]; exact hq_unit.smul_bijective.comp (TensorProduct.map_bijective (f := LinearMap.id)
      Function.bijective_id (hv.smul_bijective.comp (h_one_sub W')))
  have hκ' : (κ.restrictScalars A).baseChange K ∘ₗ mK = LinearMap.id := by
    simpa [mK, LinearMap.baseChange_comp] using
      congrArg (fun f : B →ₗ[B] B ↦ (f.restrictScalars A).baseChange K) hκ
  have hm (a) : ((γ.toLinearMap.restrictScalars A).baseChange K) (mK a) = mK a := by
    induction a using TensorProduct.inductionOn with
    | add _ _ hx hy => simp [hx, hy] | tmul _ _ => simp [mK]
  have hS_bij : Function.Bijective ((bcE γ.toLinearMap - LinearMap.id) ∘ₗ bcE S) := by
    convert h_bij W using 2; rw [← hS]; ext; simp [bcE, TensorProduct.tmul_sub]
  have hG' : mK ∘ₗ ((q • t • κ).restrictScalars A).baseChange K -
      bcE (q • v • (1 : Module.End B E)) = bcE S ∘ₗ bcE G := by
    simpa [bcE, mK, LinearMap.baseChange_comp, sub_eq_add_neg] using congrArg bcE hG
  refine ⟨Function.LeftInverse.injective (g := (κ.restrictScalars A).baseChange K)
    (LinearMap.congr_fun hκ'), fun z ↦ ⟨fun hz ↦ ?_, fun ⟨x, hx⟩ ↦ by subst hx; simp [mK, hm]⟩,
    fun z ↦ let ⟨x, hx⟩ := hS_bij.surjective z; ⟨bcE S x, hx⟩⟩
  obtain ⟨x, rfl⟩ := (by simpa using h_bij 0 :
    Function.Bijective (bcE (q • v • (1 : Module.End B E)))).surjective z
  have hx : bcE S (bcE G x) =
      mK (((q • t • κ).restrictScalars A).baseChange K x) - bcE (q • v • 1) x :=
    (LinearMap.congr_fun hG' x).symm
  have hG_zero : bcE G x = 0 := hS_bij.injective (by
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_zero, hx,
      map_sub, bcE, hm] at hz ⊢; linear_combination -hz)
  exact ⟨_, sub_eq_zero.mp (by rw [← hx, hG_zero, map_zero])⟩

/-- **Koszul exactness on the divided power line.** Under the hypotheses of
`exists_dividedPowerLine_operators`, if `v` is a unit of `E` and `K` is an `A`-algebra in which
`q` is a unit, then the base-changed sequence
`0 → K ⊗[A] B → K ⊗[A] E →^{γ - 1} K ⊗[A] E → 0` is exact: the map `K ⊗[A] B → K ⊗[A] E` is
injective, its range equals the kernel of `K ⊗[A] γ - 1`, and `K ⊗[A] γ - 1` is surjective. -/
theorem exact_baseChange_dividedPowerLine {A B E K T I : Type*}
    [CommRing A] [CommRing B] [CommRing E] [CommRing K]
    [Algebra A B] [Algebra A E] [Algebra B E] [IsScalarTower A B E] [Algebra A K]
    [AddCommGroup T] [Module B T] {p : ℕ}
    [IsAdicComplete (Ideal.span {(p : B)}) B] [IsAdicComplete (Ideal.span {(p : E)}) E]
    (hp_reg : IsSMulRegular E p) {b : Module.Basis (I × ℕ) B T} {j : T →ₗ[B] E}
    (hj : Function.Bijective (AdicCompletion.map (Ideal.span {(p : B)}) j))
    {i₀ : I} {u : I → E} {y : ℕ → E} {v : E} {t : B} {q : A}
    (hb : ∀ a n, j (b (a, n)) = u a * y n)
    (hy : ∀ n, (algebraMap B E t - v) ^ n = (n ! : E) * y n)
    (hv : IsUnit v) (hu₀ : u i₀ = 1) (hq_dvd : (p : A) ^ 3 ∣ q)
    (hq_unit : IsUnit (algebraMap A K q)) (γ : E →ₐ[B] E)
    (hγv : γ v = (q + 1) • v)
    (hγu : ∀ a, a ≠ i₀ → ∃ η : A, γ (u a) = (η + 1) • u a ∧ (p : A) * η ∣ q) :
    let mK : K ⊗[A] B →ₗ[K] K ⊗[A] E := ((Algebra.linearMap B E).restrictScalars A).baseChange K
    let gK : K ⊗[A] E →ₗ[K] K ⊗[A] E := ((γ.toLinearMap.restrictScalars A).baseChange K) - .id
    Function.Injective mK ∧ Function.Exact mK gK ∧ Function.Surjective gK := by
  obtain ⟨κ, S, W, G, hκ, hS, hG⟩ := exists_dividedPowerLine_operators hp_reg hj hb hy hu₀
    hq_dvd γ hγv hγu
  exact exact_baseChange_of_dividedPowerLine_operators hv hq_unit γ κ S W G hκ hS hG

end TauCeti
