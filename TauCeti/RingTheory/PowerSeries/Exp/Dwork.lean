/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.DieudonneDwork
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Dwork's lemma in several variables

Let `K` be a commutative `ℚ`-algebra, `A` a subring of `K` in which every natural number prime to
the prime `p` is invertible, and `σ` a ring endomorphism of `K` that lifts the Frobenius of
`A / p A`, in the sense that `σ(a) ≡ a ^ p` modulo `p A` for `a ∈ A`. A power series is
*integral* if its coefficients lie in `A`. For a power series `Ψ` without constant term, in any
number of variables, write `exp(Ψ)` for the substitution `(PowerSeries.exp K).subst Ψ` and
`Ψ^σ(X ^ p)` for the series obtained by applying `σ` to the coefficients of `Ψ` and raising every
variable to the `p`-th power.

**Dwork's lemma** says that `exp(Ψ)` is integral if and only if `Ψ^σ(X ^ p) - p Ψ` lies in
`p A⟦X⟧`. For instance, the Artin–Hasse exponent `Ψ = ∑ₑ X ^ (p ^ e) / p ^ e` (with `σ = id`) has
`Ψ(X ^ p) - p Ψ = -p X`, so `exp(Ψ)` is integral, while `exp(X)` is not, as `X ^ p - p X` is not
divisible by `p`.

The proof combines three facts.

* `exp(Ψ)^σ(X ^ p) = exp(Ψ^σ(X ^ p) - p Ψ) exp(Ψ) ^ p`, the functional equation of the exponential
  (`PowerSeries.expand_map_subst_exp`).
* For integral `Φ` without constant term, `exp(p Φ) ≡ 1` modulo `p`: the coefficients
  `p ^ k / k!` of `exp(p X) - 1` lie in `p A`, since `v_p(k!) < k`
  (`PowerSeries.exists_subst_exp_natCast_smul_eq`). Conversely, if `exp(D) = 1 + p G` with `G`
  integral, then `D = log(1 + p G)` lies in `p A⟦X⟧`, since the coefficients `± p ^ k / k` of
  `log(1 + p X)` lie in `p A` (`PowerSeries.exists_eq_natCast_smul_of_subst_exp_eq`).
* The Dieudonné–Dwork criterion `MvPowerSeries.coeff_mem_iff_exists_expand_map_eq_pow_mul`:
  a series `F` with constant coefficient `1` is integral if and only if
  `F^σ(X ^ p) = F ^ p (1 + p G)` for an integral `G`.

Write `f ≃ g` (`TauCeti.ExpIntegralRel`) when `f - g` has no constant term and `exp(f - g)` is
integral. This is an equivalence relation, compatible with addition and with substitution of
integral series without constant term, and `f ≃ 0` implies `f / N ≃ 0` for `N` invertible in `A`;
by Dwork's lemma, `f ≃ g` exactly when `(f - g)^σ(X ^ p) - p (f - g)` lies in `p A⟦X⟧`.

The statement in several variables is that of Levent Alpöge's formalization of the Riemann
hypothesis for Dirichlet L-functions, `Formalism.InvariantFactorPaths.G7.DworkMv`
(<https://github.com/leanprover-community/riemann-hypothesis>, commit `40e56ba`).

## Main results

* `PowerSeries.expand_map_subst_exp`: the Frobenius twist of `exp(Ψ)`.
* `PowerSeries.exists_subst_exp_natCast_smul_eq`: `exp(p Φ) = 1 + p G` with `G` integral.
* `PowerSeries.exists_eq_natCast_smul_of_subst_exp_eq`: if `exp(D) = 1 + p G` with `G` integral,
  then `D = p Φ` with `Φ` integral.
* `PowerSeries.coeff_subst_exp_mem_iff`: **Dwork's lemma**.
* `TauCeti.ExpIntegralRel`: the relation `f ≃ g`, with `TauCeti.expIntegralRel_equivalence`,
  `TauCeti.ExpIntegralRel.add`, `TauCeti.ExpIntegralRel.subst`,
  `TauCeti.ExpIntegralRel.inv_natCast_smul` and its Dwork form `TauCeti.expIntegralRel_iff_coeff`.

## References

* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, 2nd ed., Chapter IV
  (Dwork's lemma and the Artin–Hasse exponential, in one variable).
-/

public section

namespace PowerSeries

variable {τ K : Type*} [CommRing K] [Algebra ℚ K] {A : Subring K} {p : ℕ} [hp : Fact p.Prime]

/-- If every natural number prime to `p` is invertible in `A` and `n ≠ 0` has at most `j` factors
`p`, then `p ^ j / n` lies in `A`. -/
private theorem algebraMap_pow_div_mem (hA : ∀ m : ℕ, ¬p ∣ m → ∃ u ∈ A, u * m = 1) {n j : ℕ}
    (hn : n ≠ 0) (hj : n.factorization p ≤ j) : algebraMap ℚ K ((p : ℚ) ^ j / n) ∈ A := by
  obtain ⟨u, hu, hum⟩ := hA (ordCompl[p] n) (Nat.not_dvd_ordCompl hp.out hn)
  -- `p ^ j = p ^ (j - vₚ(n)) u n`, where `u` inverts the part of `n` prime to `p`
  have hcn : (p : K) ^ (j - n.factorization p) * u * n = (p : K) ^ j := by
    have hn' : (n : K) = (p : K) ^ n.factorization p * (ordCompl[p] n : ℕ) := by
      conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
      push_cast
      rfl
    rw [hn', show (p : K) ^ j = (p : K) ^ (j - n.factorization p) * (p : K) ^ n.factorization p by
      rw [← pow_add, Nat.sub_add_cancel hj]]
    linear_combination (p : K) ^ (j - n.factorization p) * (p : K) ^ n.factorization p * hum
  have h1 : (n : K) * algebraMap ℚ K (n : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ K), ← map_mul, mul_inv_cancel₀ (by exact_mod_cast hn),
      map_one]
  have hval : algebraMap ℚ K ((p : ℚ) ^ j / n) = p ^ (j - n.factorization p) * u := by
    rw [div_eq_mul_inv, map_mul, map_pow, map_natCast, ← hcn, mul_assoc, h1, mul_one]
  rw [hval]
  exact mul_mem (pow_mem (natCast_mem A p) _) hu

/-- Over a `ℚ`-algebra, the prime `p` is a unit, hence not a zero divisor. -/
private theorem isLeftRegular_natCast : IsLeftRegular (p : K) := by
  have h : IsUnit (algebraMap ℚ K p) :=
    (isUnit_iff_ne_zero.mpr (by exact_mod_cast hp.out.ne_zero)).map _
  rw [map_natCast] at h
  exact h.isRegular.left

/-- **The Frobenius twist of an exponential.** For `Ψ` without constant term and a ring
endomorphism `σ`, `exp(Ψ)^σ(X ^ p) = exp(Ψ^σ(X ^ p) - p Ψ) exp(Ψ) ^ p`. -/
theorem expand_map_subst_exp (p : ℕ) [NeZero p] (σ : K →+* K) {Ψ : MvPowerSeries τ K}
    (hΨ₀ : MvPowerSeries.constantCoeff Ψ = 0) :
    MvPowerSeries.expand p (NeZero.ne p) (MvPowerSeries.map σ ((exp K).subst Ψ)) =
      (exp K).subst (MvPowerSeries.expand p (NeZero.ne p) (MvPowerSeries.map σ Ψ) -
        (p : K) • Ψ) * ((exp K).subst Ψ) ^ p := by
  have hΨ : HasSubst Ψ := .of_constantCoeff_zero hΨ₀
  set Ψσ := MvPowerSeries.expand p (NeZero.ne p) (MvPowerSeries.map σ Ψ)
  have hΨσ : HasSubst (MvPowerSeries.map σ Ψ) := .of_constantCoeff_zero (by simp [hΨ₀])
  have hD : HasSubst (Ψσ - (p : K) • Ψ) := .of_constantCoeff_zero (by simp [Ψσ, hΨ₀])
  have hpΨ : HasSubst (p • Ψ) := .of_constantCoeff_zero (by simp [hΨ₀])
  rw [map_subst hΨ, map_exp, expand_subst p (NeZero.ne p) hΨσ, ← TauCeti.subst_exp_nsmul hΨ,
    ← subst_exp_add hD hpΨ, Nat.cast_smul_eq_nsmul, sub_add_cancel]

/-- **The exponential of `p` times an integral series.** If every natural number prime to `p` is
invertible in `A` and `Φ` is integral without constant term, then `exp(p Φ) = 1 + p G` for an
integral `G`: the coefficients `p ^ k / k!` of `exp(p X) - 1` lie in `p A`, since `v_p(k!) < k`. -/
theorem exists_subst_exp_natCast_smul_eq (hA : ∀ m : ℕ, ¬p ∣ m → ∃ u ∈ A, u * m = 1)
    {Φ : MvPowerSeries τ K} (hΦ₀ : MvPowerSeries.constantCoeff Φ = 0)
    (hΦ : ∀ d, MvPowerSeries.coeff d Φ ∈ A) :
    ∃ G : MvPowerSeries τ K, (∀ d, MvPowerSeries.coeff d G ∈ A) ∧
      (exp K).subst ((p : K) • Φ) = 1 + (p : K) • G := by
  have hΦs : HasSubst Φ := .of_constantCoeff_zero hΦ₀
  -- `exp(p X) = 1 + p e` with `e = ∑_{k ≥ 1} p ^ (k - 1) / k! X ^ k` integral
  set e : K⟦X⟧ := mk fun k ↦ if k = 0 then 0 else algebraMap ℚ K ((p : ℚ) ^ (k - 1) / k.factorial)
  have he : ∀ k, coeff k e ∈ A := fun k ↦ by
    rw [coeff_mk]
    split_ifs with hk
    · exact zero_mem A
    refine algebraMap_pow_div_mem hA (Nat.factorial_ne_zero k) (Nat.le_sub_one_of_lt ?_)
    rw [← Nat.multiplicity_eq_factorization hp.out]
    exact multiplicity_factorial_lt_of_ne_zero p hk
  have hexp : rescale (p : K) (exp K) = 1 + (p : K) • e := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [e]
    rw [coeff_rescale, coeff_exp, map_add, coeff_one, ite_eq_right hk, zero_add, coeff_smul,
      coeff_mk, ite_eq_right hk, smul_eq_mul, ← map_natCast (algebraMap ℚ K), ← map_pow,
      ← map_mul, ← map_mul]
    congr 1
    rw [show (p : ℚ) ^ k = p * p ^ (k - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)]]
    ring
  refine ⟨e.subst Φ, coeff_subst_mem hΦs hΦ he, ?_⟩
  rw [subst_smul_eq_subst_rescale hΦs, hexp, ← coe_substAlgHom hΦs, map_add, map_one, map_smul]

/-- **Integral logarithms.** If every natural number prime to `p` is invertible in `A`, `D` has no
constant term and `exp(D) = 1 + p G` with `G` integral, then `D = p Φ` with `Φ` integral:
`D = log(1 + p G)`, and the coefficients `± p ^ k / k` of `log(1 + p X)` lie in `p A`, since
`v_p(k) < k`. -/
theorem exists_eq_natCast_smul_of_subst_exp_eq (hA : ∀ m : ℕ, ¬p ∣ m → ∃ u ∈ A, u * m = 1)
    {D G : MvPowerSeries τ K} (hD₀ : MvPowerSeries.constantCoeff D = 0)
    (hG : ∀ d, MvPowerSeries.coeff d G ∈ A) (h : (exp K).subst D = 1 + (p : K) • G) :
    ∃ Φ : MvPowerSeries τ K, (∀ d, MvPowerSeries.coeff d Φ ∈ A) ∧ D = (p : K) • Φ := by
  have hDs : HasSubst D := .of_constantCoeff_zero hD₀
  -- `G` has no constant term: compare constant coefficients and cancel `p`
  have hG₀ : MvPowerSeries.constantCoeff G = 0 := by
    have h0 := congrArg MvPowerSeries.constantCoeff h
    rw [constantCoeff_subst_of_constantCoeff_zero hD₀, constantCoeff_exp, map_one, map_add,
      map_one, MvPowerSeries.constantCoeff_smul, smul_eq_mul, left_eq_add] at h0
    exact isLeftRegular_natCast (show (p : K) * _ = p * 0 by rw [h0, mul_zero])
  have hGs : HasSubst G := .of_constantCoeff_zero hG₀
  -- `log(1 + p X) = p l` with `l = ∑_{k ≥ 1} (-1) ^ (k + 1) p ^ (k - 1) / k X ^ k` integral
  set l : K⟦X⟧ := mk fun k ↦
    if k = 0 then 0 else (-1) ^ (k + 1) * algebraMap ℚ K ((p : ℚ) ^ (k - 1) / k)
  have hl : ∀ k, coeff k l ∈ A := fun k ↦ by
    rw [coeff_mk]
    split_ifs with hk
    · exact zero_mem A
    exact mul_mem (pow_mem (neg_mem (one_mem A)) _) (algebraMap_pow_div_mem hA hk
      (Nat.le_sub_one_of_lt (Nat.factorization_lt p hk)))
  have hlog : rescale (p : K) (log K) = (p : K) • l := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [l]
    have hneg : (-1 : K) ^ (k + 1) = algebraMap ℚ K ((-1) ^ (k + 1)) := by simp
    rw [coeff_rescale, coeff_log, ite_eq_right hk, coeff_smul, coeff_mk, ite_eq_right hk,
      smul_eq_mul, hneg, ← map_natCast (algebraMap ℚ K), ← map_pow, ← map_mul, ← map_mul,
      ← map_mul]
    congr 1
    rw [show (p : ℚ) ^ k = p * p ^ (k - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)]]
    ring
  -- `D = log(exp(D)) = log(1 + p G)`
  have hDlog : D = (log K).subst ((p : K) • G) := by
    have hsub : (exp K).subst D - 1 = (exp K - 1).subst D := by
      rw [← coe_substAlgHom hDs, map_sub, map_one]
    rw [← add_sub_cancel_left 1 ((p : K) • G), ← h, hsub,
      ← subst_comp_subst_apply HasSubst.exp_sub_one hDs, subst_log_exp_sub_one, subst_X hDs]
  refine ⟨l.subst G, coeff_subst_mem hGs hG hl, ?_⟩
  rw [hDlog, subst_smul_eq_subst_rescale hGs, hlog, ← coe_substAlgHom hGs, map_smul]

/-- **Dwork's lemma** in several variables. Let `K` be a `ℚ`-algebra, let `A` be a subring of `K`
in which every natural number prime to the prime `p` is invertible, and let `σ` be a ring
endomorphism of `K` that lifts the Frobenius of `A / p A`, `σ(a) ≡ a ^ p` modulo `p A`. For a power
series `Ψ` without constant term, `exp(Ψ)` has coefficients in `A` if and only if
`Ψ^σ(X ^ p) - p Ψ` has coefficients in `p A`. -/
theorem coeff_subst_exp_mem_iff {σ : K →+* K}
    (hσp : ∀ a ∈ A, ∃ b ∈ A, σ a - a ^ p = p * b) (hA : ∀ m : ℕ, ¬p ∣ m → ∃ u ∈ A, u * m = 1)
    {Ψ : MvPowerSeries τ K} (hΨ₀ : MvPowerSeries.constantCoeff Ψ = 0) :
    (∀ d, MvPowerSeries.coeff d ((exp K).subst Ψ) ∈ A) ↔
      ∀ d, ∃ b ∈ A, MvPowerSeries.coeff d
        (MvPowerSeries.expand p (NeZero.ne p) (MvPowerSeries.map σ Ψ) - (p : K) • Ψ) = p * b := by
  have htwist := expand_map_subst_exp p σ hΨ₀
  set D := MvPowerSeries.expand p (NeZero.ne p) (MvPowerSeries.map σ Ψ) - (p : K) • Ψ
  have hD₀ : MvPowerSeries.constantCoeff D = 0 := by simp [D, hΨ₀]
  have hE₀ : MvPowerSeries.constantCoeff ((exp K).subst Ψ) = 1 := by
    rw [constantCoeff_subst_of_constantCoeff_zero hΨ₀, constantCoeff_exp, map_one]
  constructor
  · -- `exp(D) exp(Ψ) ^ p = exp(Ψ) ^ p (1 + p G)`, and `exp(Ψ) ^ p` is a unit
    intro hE
    obtain ⟨G, hG, hEG⟩ :=
      MvPowerSeries.exists_expand_map_eq_pow_mul_of_coeff_mem hσp hE₀ hE
    have hunit : IsUnit (((exp K).subst Ψ) ^ p) :=
      MvPowerSeries.isUnit_iff_constantCoeff.mpr (by rw [map_pow, hE₀, one_pow]; exact isUnit_one)
    have hexpD : (exp K).subst D = 1 + (p : K) • G :=
      hunit.mul_left_cancel (by rw [mul_comm, ← htwist, hEG])
    obtain ⟨Φ, hΦ, hDΦ⟩ := exists_eq_natCast_smul_of_subst_exp_eq hA hD₀ hG hexpD
    exact fun d ↦ ⟨MvPowerSeries.coeff d Φ, hΦ d, by
      rw [hDΦ, MvPowerSeries.coeff_smul]⟩
  · -- `D = p Φ` gives `exp(D) = 1 + p G`, and the Dieudonné–Dwork criterion applies
    intro hD
    choose b hb hbd using hD
    set Φ : MvPowerSeries τ K := b
    have hDΦ : D = (p : K) • Φ := MvPowerSeries.ext fun d ↦ by
      rw [hbd, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_apply]
    have hΦ₀ : MvPowerSeries.constantCoeff Φ = 0 := by
      have h0 := congrArg MvPowerSeries.constantCoeff hDΦ
      rw [hD₀, MvPowerSeries.constantCoeff_smul, smul_eq_mul] at h0
      exact isLeftRegular_natCast (show (p : K) * _ = p * 0 by rw [← h0, mul_zero])
    obtain ⟨G, hG, hexpD⟩ := exists_subst_exp_natCast_smul_eq hA hΦ₀ fun d ↦ by
      rw [MvPowerSeries.coeff_apply]
      exact hb d
    refine MvPowerSeries.coeff_mem_of_expand_map_eq_pow_mul hσp isLeftRegular_natCast hE₀ hG ?_
    rw [htwist, hDΦ, hexpD, mul_comm]

end PowerSeries

namespace TauCeti

open PowerSeries

variable {τ υ K : Type*} [CommRing K] [Algebra ℚ K] {A : Subring K}

/-! ### The relation `f ≃ g` -/

/-- The relation `f ≃ g` of Dwork's lemma: the difference `f - g` has no constant term and its
exponential `exp(f - g)` has coefficients in `A`. -/
def ExpIntegralRel (A : Subring K) (f g : MvPowerSeries τ K) : Prop :=
  MvPowerSeries.constantCoeff (f - g) = 0 ∧
    ∀ d, MvPowerSeries.coeff d ((exp K).subst (f - g)) ∈ A

theorem expIntegralRel_iff {f g : MvPowerSeries τ K} :
    ExpIntegralRel A f g ↔ MvPowerSeries.constantCoeff (f - g) = 0 ∧
      ∀ d, MvPowerSeries.coeff d ((exp K).subst (f - g)) ∈ A :=
  Iff.rfl

/-- The relation `≃` is reflexive. -/
@[refl]
theorem ExpIntegralRel.refl (f : MvPowerSeries τ K) : ExpIntegralRel A f f := by
  classical
  refine ⟨by rw [sub_self, map_zero], fun d ↦ ?_⟩
  rw [sub_self, subst_zero_eq_C_constantCoeff, constantCoeff_exp, map_one, map_one,
    MvPowerSeries.coeff_one]
  split_ifs
  exacts [one_mem A, zero_mem A]

/-- The relation `≃` is symmetric: `exp(g - f)` is the inverse of `exp(f - g)`, which is a unit of
`A⟦X⟧`. -/
theorem ExpIntegralRel.symm {f g : MvPowerSeries τ K} (h : ExpIntegralRel A f g) :
    ExpIntegralRel A g f := by
  obtain ⟨h₀, hA⟩ := h
  have h₀' : MvPowerSeries.constantCoeff (g - f) = 0 := by rw [← neg_sub, map_neg, h₀, neg_zero]
  refine ⟨h₀', ?_⟩
  set FA := ((exp K).subst (f - g)).toSubring A hA
  have hFA : MvPowerSeries.map A.subtype FA = (exp K).subst (f - g) :=
    MvPowerSeries.map_toSubring _ A hA
  have hFA₀ : MvPowerSeries.constantCoeff FA = 1 := by
    refine A.subtype_injective ?_
    rw [← MvPowerSeries.constantCoeff_map, hFA, constantCoeff_subst_of_constantCoeff_zero h₀,
      constantCoeff_exp, map_one, map_one]
  obtain ⟨u, hu⟩ : IsUnit FA := MvPowerSeries.isUnit_iff_constantCoeff.mpr (hFA₀ ▸ isUnit_one)
  have hprod : (exp K).subst (g - f) * (exp K).subst (f - g) = 1 := by
    rw [← subst_exp_add (.of_constantCoeff_zero h₀') (.of_constantCoeff_zero h₀),
      sub_add_sub_cancel, sub_self, subst_zero_eq_C_constantCoeff, constantCoeff_exp, map_one,
      map_one]
  have hinv : (exp K).subst (g - f) = MvPowerSeries.map A.subtype ↑u⁻¹ := by
    calc (exp K).subst (g - f)
        = (exp K).subst (g - f) * (MvPowerSeries.map A.subtype FA *
            MvPowerSeries.map A.subtype ↑u⁻¹) := by
          rw [← map_mul, ← hu, Units.mul_inv, map_one, mul_one]
      _ = MvPowerSeries.map A.subtype ↑u⁻¹ := by rw [hFA, ← mul_assoc, hprod, one_mul]
  intro d
  rw [hinv, MvPowerSeries.coeff_map]
  exact Subtype.mem _

/-- The relation `≃` is transitive: `exp(f - h) = exp(f - g) exp(g - h)`. -/
theorem ExpIntegralRel.trans {f g h : MvPowerSeries τ K} (h₁ : ExpIntegralRel A f g)
    (h₂ : ExpIntegralRel A g h) : ExpIntegralRel A f h := by
  have hsum : f - h = (f - g) + (g - h) := (sub_add_sub_cancel f g h).symm
  refine ⟨by rw [hsum, map_add, h₁.1, h₂.1, add_zero], fun d ↦ ?_⟩
  rw [hsum, subst_exp_add (.of_constantCoeff_zero h₁.1) (.of_constantCoeff_zero h₂.1)]
  exact MvPowerSeries.coeff_mul_mem h₁.2 h₂.2 d

/-- The relation `≃` is an equivalence relation. -/
theorem expIntegralRel_equivalence : Equivalence (ExpIntegralRel (τ := τ) A) :=
  ⟨.refl, .symm, .trans⟩

/-- The relation `≃` is compatible with addition: `exp((f + f') - (g + g'))` is the product of
`exp(f - g)` and `exp(f' - g')`. -/
theorem ExpIntegralRel.add {f g f' g' : MvPowerSeries τ K} (h : ExpIntegralRel A f g)
    (h' : ExpIntegralRel A f' g') : ExpIntegralRel A (f + f') (g + g') := by
  have hsum : f + f' - (g + g') = (f - g) + (f' - g') := add_sub_add_comm f f' g g'
  refine ⟨by rw [hsum, map_add, h.1, h'.1, add_zero], fun d ↦ ?_⟩
  rw [hsum, subst_exp_add (.of_constantCoeff_zero h.1) (.of_constantCoeff_zero h'.1)]
  exact MvPowerSeries.coeff_mul_mem h.2 h'.2 d

/-- The relation `≃` is stable under substitution of a family `a` of series without constant term
with coefficients in `A`: `exp(f(a) - g(a))` is `exp(f - g)` evaluated at `a`. -/
theorem ExpIntegralRel.subst {f g : MvPowerSeries τ K} (h : ExpIntegralRel A f g)
    {a : τ → MvPowerSeries υ K} (ha : MvPowerSeries.HasSubst a)
    (ha₀ : ∀ s, MvPowerSeries.constantCoeff (a s) = 0)
    (haA : ∀ s d, MvPowerSeries.coeff d (a s) ∈ A) :
    ExpIntegralRel A (f.subst a) (g.subst a) := by
  have hsub : f.subst a - g.subst a = (f - g).subst a := (MvPowerSeries.subst_sub ha f g).symm
  have hfg : HasSubst (f - g) := .of_constantCoeff_zero h.1
  refine ⟨by rw [hsub]; exact MvPowerSeries.constantCoeff_subst_eq_zero ha ha₀ h.1, fun d ↦ ?_⟩
  have hcomp : (exp K).subst ((f - g).subst a) = ((exp K).subst (f - g)).subst a := by
    rw [PowerSeries.subst, PowerSeries.subst, MvPowerSeries.subst_comp_subst_apply hfg.const ha]
  rw [hsub, hcomp]
  exact MvPowerSeries.coeff_subst_mem ha haA h.2 d

/-- **Division by an invertible integer.** If `f ≃ 0` and `N` is invertible in `A` (for instance
`N` prime to `p` when every such integer is invertible in `A`), then `f / N ≃ 0`: `exp(f / N)` is
an `N`-th root of `exp(f)` with constant coefficient `1`. -/
theorem ExpIntegralRel.inv_natCast_smul {f : MvPowerSeries τ K} (h : ExpIntegralRel A f 0)
    {N : ℕ} (hN : ∃ u ∈ A, u * N = 1) : ExpIntegralRel A ((N : ℚ)⁻¹ • f) 0 := by
  rcases eq_or_ne N 0 with rfl | hN₀
  · simpa using ExpIntegralRel.refl (A := A) (0 : MvPowerSeries τ K)
  rw [expIntegralRel_iff, sub_zero] at h
  have hg₀ : MvPowerSeries.constantCoeff ((N : ℚ)⁻¹ • f) = 0 := by simp [h.1]
  -- `exp(f / N) ^ N = exp(f)`
  have hpow : ((exp K).subst ((N : ℚ)⁻¹ • f)) ^ N = (exp K).subst f := by
    rw [← subst_exp_nsmul (.of_constantCoeff_zero hg₀) N, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast hN₀), one_smul]
  have hE₀ : MvPowerSeries.constantCoeff ((exp K).subst ((N : ℚ)⁻¹ • f)) = 1 := by
    rw [constantCoeff_subst_of_constantCoeff_zero hg₀, constantCoeff_exp, map_one]
  rw [expIntegralRel_iff, sub_zero]
  exact ⟨hg₀, MvPowerSeries.coeff_mem_of_coeff_pow_mem hN hE₀ (by rw [hpow]; exact h.2)⟩

/-- **Dwork's lemma for the relation `≃`.** Under the hypotheses of
`PowerSeries.coeff_subst_exp_mem_iff`, for `f - g` without constant term, `f ≃ g` if and only if
`(f - g)^σ(X ^ p) - p (f - g)` has coefficients in `p A`. -/
theorem expIntegralRel_iff_coeff {p : ℕ} [Fact p.Prime] {σ : K →+* K}
    (hσp : ∀ a ∈ A, ∃ b ∈ A, σ a - a ^ p = p * b) (hA : ∀ m : ℕ, ¬p ∣ m → ∃ u ∈ A, u * m = 1)
    {f g : MvPowerSeries τ K} (hfg : MvPowerSeries.constantCoeff (f - g) = 0) :
    ExpIntegralRel A f g ↔ ∀ d, ∃ b ∈ A, MvPowerSeries.coeff d
      (MvPowerSeries.expand p (NeZero.ne p) (MvPowerSeries.map σ (f - g)) - (p : K) • (f - g)) =
        p * b :=
  ⟨fun h ↦ (coeff_subst_exp_mem_iff hσp hA hfg).mp h.2,
    fun h ↦ ⟨hfg, (coeff_subst_exp_mem_iff hσp hA hfg).mpr h⟩⟩

end TauCeti
