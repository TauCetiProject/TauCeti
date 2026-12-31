/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.RingTheory.Ideal.IntegralClosure
public import TauCeti.RingTheory.Ideal.Order.Adic

import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.Analysis.Subadditive
import TauCeti.RingTheory.Ideal.IntegralClosure.DiscreteValuation
import TauCeti.RingTheory.Ideal.Reduction
import TauCeti.RingTheory.Valuation.AdicSeparated

/-!
# The asymptotic Samuel function of an ideal

For an ideal `I` of a commutative semiring `R` and `x ∈ R`, the asymptotic Samuel function is
`v_I(x) = sup_{n ≥ 1} ord_I(xⁿ) / n ∈ [0, ∞]` (written with a bar over `v` in the literature),
where `ord_I = Ideal.adicOrder I` is the `I`-adic order (`Ideal.asymptoticSamuelFunction`).
Since `n ↦ ord_I(xⁿ)` is superadditive, Fekete's lemma shows that the ratios `ord_I(xⁿ) / n`
converge to their supremum (`Ideal.tendsto_adicOrder_pow_div_asymptoticSamuelFunction`). The
function `v_I` measures how deep the powers of `x` sink into the powers of `I`: in `k[x]` with
`I = (x²)`, `ord_I(xⁿ) = ⌊n / 2⌋` and `v_I(x) = 1 / 2`, although `ord_I(x) = 0`.

The convergence gives the laws `v_I(xᵏ) = k · v_I(x)` for `k ≠ 0` and
`v_I(x) + v_I(y) ≤ v_I(x * y)`. Moreover `ord_I ≤ v_I`, `v_I = ∞` on nilpotent elements and for
`I = R`, `v_I(1) = 0` for proper `I`, `v_I(-x) = v_I(x)`, and `v_I` does not decrease along ring
homomorphisms.

The function `v_I` controls the integral closures of the powers of `I`. Over any commutative ring,
for every natural number `c`,

* if `c < v_I(x)` then `x ∈ (I ^ c)‾`, since then `xⁿ ∈ (I ^ c) ^ n` for some `n ≥ 1`;
* if `x ∈ (I ^ c)‾` then `c ≤ v_I(x)`, since `I ^ c` is a reduction of `I ^ c + (x)`, so
  `x ^ (n + k) ∈ I ^ (c k)` for some `n` and every `k`.

Over a Noetherian ring the gap closes: `x ∈ (I ^ c)‾` exactly when `c ≤ v_I(x)`
(`Ideal.natCast_le_asymptoticSamuelFunction_iff`; Huneke–Swanson, Corollary 6.9.1). By the valuative
criterion for Noetherian valuation rings this only has to be checked in a field or a discrete
valuation ring, where `I = (a)` and `v_{(a)}(a) = 1` for a nonzero nonunit `a`.

In general the gap does not close: in a valuation ring with value group `ℤ × ℤ`, ordered
lexicographically, take `t` and `x` of values `(1, 0)` and `(1, -1)`; then
`ord_{(t)}(xⁿ) = n - 1`, so `v_{(t)}(x) = 1`, while `x ∉ (t) = (t)‾`.

## Main definitions

* `Ideal.asymptoticSamuelFunction I x`: the asymptotic Samuel function `v_I(x)`, in `ℝ≥0∞`.

## Main results

* `Ideal.asymptoticSamuelFunction_le_iff`, `Ideal.lt_asymptoticSamuelFunction_iff`: bounds on
  `v_I(x)` in terms of the ratios `ord_I(xⁿ) / n` with `n ≠ 0`.
* `Ideal.tendsto_adicOrder_pow_div_asymptoticSamuelFunction`: `ord_I(xⁿ) / n → v_I(x)`.
* `Ideal.asymptoticSamuelFunction_pow`: `v_I(xᵏ) = k · v_I(x)` for `k ≠ 0`.
* `Ideal.asymptoticSamuelFunction_add_le_asymptoticSamuelFunction_mul`:
  `v_I(x) + v_I(y) ≤ v_I(x * y)`.
* `Ideal.mem_integralClosure_pow_of_natCast_lt_asymptoticSamuelFunction`: if `c < v_I(x)`, then
  `x ∈ (I ^ c)‾`.
* `Ideal.natCast_le_asymptoticSamuelFunction_of_mem_integralClosure_pow`: if `x ∈ (I ^ c)‾`, then
  `c ≤ v_I(x)`.
* `Ideal.natCast_le_asymptoticSamuelFunction_iff`: over a Noetherian ring, `c ≤ v_I(x)` if and only
  if `x ∈ (I ^ c)‾`. In particular `1 ≤ v_I(x)` if and only if `x ∈ I‾`
  (`Ideal.one_le_asymptoticSamuelFunction_iff`).
* `Ideal.asymptoticSamuelFunction_span_singleton_self`: `v_{(a)}(a) = 1` for a regular nonunit `a`.

## References

* M. Lejeune-Jalabert and B. Teissier, *Clôture intégrale des idéaux et équisingularité*, Ann.
  Fac. Sci. Toulouse Math. (6) 17 (2008), 781–859: Lemme 0.2.1, Remarque 0.2.2,
  Définition 0.2.3.
* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Corollary 6.9.1, Lemma 6.9.2,
  Definition 6.9.3.
-/

public section

open Filter Topology
open scoped ENNReal

namespace Ideal

section CommSemiring

variable {R : Type*} [CommSemiring R] (I : Ideal R) {J : Ideal R}

/-- The asymptotic Samuel function `v_I(x)`: the supremum over `n ≥ 1` of `ord_I(xⁿ) / n` in
`[0, ∞]`, where `ord_I` is the `I`-adic order. By
`Ideal.tendsto_adicOrder_pow_div_asymptoticSamuelFunction` it is also the limit of these ratios. -/
noncomputable def asymptoticSamuelFunction (x : R) : ℝ≥0∞ :=
  ⨆ n : ℕ, (I.adicOrder (x ^ (n + 1)) : ℝ≥0∞) / (n + 1)

/-- The defining supremum of `Ideal.asymptoticSamuelFunction`. -/
theorem asymptoticSamuelFunction_def (x : R) :
    I.asymptoticSamuelFunction x = ⨆ n : ℕ, (I.adicOrder (x ^ (n + 1)) : ℝ≥0∞) / (n + 1) :=
  (rfl)

/-- Every element has asymptotic Samuel function `∞` with respect to the unit ideal. -/
@[simp]
theorem asymptoticSamuelFunction_top (x : R) : (⊤ : Ideal R).asymptoticSamuelFunction x = ⊤ := by
  rw [asymptoticSamuelFunction_def]
  exact top_unique <| le_iSup_of_le 0 <| by simp

/-- Every ratio `ord_I(xⁿ) / n` is at most `v_I(x)`. For `n = 0` the ratio is `0 / 0 = 0` when
`I` is proper, and `v_I(x) = ∞` when `I = R`. -/
theorem adicOrder_pow_div_le_asymptoticSamuelFunction (x : R) (n : ℕ) :
    (I.adicOrder (x ^ n) : ℝ≥0∞) / n ≤ I.asymptoticSamuelFunction x := by
  rcases n with _ | m
  · rcases eq_or_ne I ⊤ with rfl | hI
    · simp
    · simp [hI]
  rw [asymptoticSamuelFunction_def]
  simpa only [Nat.cast_succ] using
    le_iSup (fun m : ℕ ↦ (I.adicOrder (x ^ (m + 1)) : ℝ≥0∞) / (m + 1)) m

/-- The asymptotic Samuel function dominates the order: `ord_I(x) ≤ v_I(x)`. -/
theorem adicOrder_le_asymptoticSamuelFunction (x : R) :
    (I.adicOrder x : ℝ≥0∞) ≤ I.asymptoticSamuelFunction x := by
  simpa using adicOrder_pow_div_le_asymptoticSamuelFunction I x 1

/-- The asymptotic Samuel function is at most `a` exactly when every ratio `ord_I(xⁿ) / n` with
`n ≠ 0` is. -/
theorem asymptoticSamuelFunction_le_iff {x : R} {a : ℝ≥0∞} :
    I.asymptoticSamuelFunction x ≤ a ↔ ∀ n : ℕ, n ≠ 0 → (I.adicOrder (x ^ n) : ℝ≥0∞) / n ≤ a := by
  refine ⟨fun h n _ ↦ (adicOrder_pow_div_le_asymptoticSamuelFunction I x n).trans h, fun h ↦ ?_⟩
  rw [asymptoticSamuelFunction_def]
  exact iSup_le fun n ↦ by simpa only [Nat.cast_succ] using h (n + 1) n.succ_ne_zero

/-- The asymptotic Samuel function exceeds `a` exactly when some ratio `ord_I(xⁿ) / n` with
`n ≠ 0` does. -/
theorem lt_asymptoticSamuelFunction_iff {x : R} {a : ℝ≥0∞} :
    a < I.asymptoticSamuelFunction x ↔ ∃ n : ℕ, n ≠ 0 ∧ a < (I.adicOrder (x ^ n) : ℝ≥0∞) / n := by
  simpa only [not_le, not_forall, exists_prop] using (asymptoticSamuelFunction_le_iff I).not

/-- The ratios `ord_I(xⁿ) / n` converge to `v_I(x)` (Lejeune-Jalabert–Teissier, Lemme 0.2.1;
Huneke–Swanson, Lemma 6.9.2). This is Fekete's lemma for the superadditive sequence
`n ↦ ord_I(xⁿ)`. -/
theorem tendsto_adicOrder_pow_div_asymptoticSamuelFunction (x : R) :
    Tendsto (fun n : ℕ ↦ (I.adicOrder (x ^ n) : ℝ≥0∞) / n) atTop
      (𝓝 (I.asymptoticSamuelFunction x)) := by
  rw [asymptoticSamuelFunction_def]
  exact TauCeti.tendsto_div_ennreal_of_superadditive fun m n ↦ by
    rw [pow_add, ← ENat.toENNReal_add, ENat.toENNReal_le]
    exact adicOrder_add_le_adicOrder_mul I _ _

/-- A nilpotent element has asymptotic Samuel function `∞`. -/
theorem asymptoticSamuelFunction_eq_top_of_isNilpotent {x : R} (hx : IsNilpotent x) :
    I.asymptoticSamuelFunction x = ⊤ := by
  obtain ⟨n, hn⟩ := hx
  refine top_unique ((adicOrder_pow_div_le_asymptoticSamuelFunction I x (n + 1)).trans' ?_)
  rw [pow_succ, hn, zero_mul, adicOrder_zero, ENat.toENNReal_top,
    ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)]

/-- Zero has asymptotic Samuel function `∞`. -/
@[simp]
theorem asymptoticSamuelFunction_zero : I.asymptoticSamuelFunction 0 = ⊤ :=
  asymptoticSamuelFunction_eq_top_of_isNilpotent I IsNilpotent.zero

/-- The element `1` has asymptotic Samuel function `0` with respect to every proper ideal. -/
@[simp]
theorem asymptoticSamuelFunction_one (hI : I ≠ ⊤) : I.asymptoticSamuelFunction 1 = 0 := by
  simp [asymptoticSamuelFunction_def, hI]

/-- The asymptotic Samuel function is monotone in the ideal. -/
@[gcongr]
theorem asymptoticSamuelFunction_mono (h : I ≤ J) (x : R) :
    I.asymptoticSamuelFunction x ≤ J.asymptoticSamuelFunction x :=
  (asymptoticSamuelFunction_le_iff I).2 fun n _ ↦
    (ENNReal.div_le_div_right (ENat.toENNReal_le.2 (adicOrder_mono I h _)) _).trans
      (adicOrder_pow_div_le_asymptoticSamuelFunction J x n)

/-- The asymptotic Samuel function does not decrease along a ring homomorphism:
`v_I(x) ≤ v_{IS}(f x)`. -/
theorem asymptoticSamuelFunction_le_asymptoticSamuelFunction_map {S : Type*} [CommSemiring S]
    (f : R →+* S) (x : R) :
    I.asymptoticSamuelFunction x ≤ (I.map f).asymptoticSamuelFunction (f x) :=
  (asymptoticSamuelFunction_le_iff I).2 fun n _ ↦
    (ENNReal.div_le_div_right (ENat.toENNReal_le.2 (by
      simpa only [map_pow] using adicOrder_le_adicOrder_map I f (x ^ n))) _).trans
      (adicOrder_pow_div_le_asymptoticSamuelFunction _ (f x) n)

/-- The power law `v_I(xᵏ) = k · v_I(x)` for `k ≠ 0` (Lejeune-Jalabert–Teissier,
Remarque 0.2.2). For `k = 0` it fails for `I = R` in a nonzero ring, where `v_R(1) = ∞`. -/
@[simp]
theorem asymptoticSamuelFunction_pow (x : R) {k : ℕ} (hk : k ≠ 0) :
    I.asymptoticSamuelFunction (x ^ k) = k * I.asymptoticSamuelFunction x := by
  -- `ord_I((xᵏ)ⁿ) / n = k · (ord_I(x^{kn}) / (kn))`, and the right side runs along a subsequence
  have hsub : Tendsto (fun n : ℕ ↦ k * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hk)) tendsto_id
  have hlim := ENNReal.Tendsto.const_mul
    ((tendsto_adicOrder_pow_div_asymptoticSamuelFunction I x).comp hsub)
    (Or.inr (ENNReal.natCast_ne_top k))
  refine tendsto_nhds_unique (tendsto_adicOrder_pow_div_asymptoticSamuelFunction I (x ^ k))
    (hlim.congr fun n ↦ ?_)
  rw [Function.comp_apply, ← pow_mul, Nat.cast_mul, ← mul_div_assoc,
    ENNReal.mul_div_mul_left _ _ (by exact_mod_cast hk) (ENNReal.natCast_ne_top k)]

/-- The asymptotic Samuel function is superadditive: `v_I(x) + v_I(y) ≤ v_I(x * y)`. -/
theorem asymptoticSamuelFunction_add_le_asymptoticSamuelFunction_mul (x y : R) :
    I.asymptoticSamuelFunction x + I.asymptoticSamuelFunction y ≤
      I.asymptoticSamuelFunction (x * y) :=
  le_of_tendsto_of_tendsto' ((tendsto_adicOrder_pow_div_asymptoticSamuelFunction I x).add
    (tendsto_adicOrder_pow_div_asymptoticSamuelFunction I y))
    (tendsto_adicOrder_pow_div_asymptoticSamuelFunction I (x * y)) fun n ↦ by
      rw [← ENNReal.add_div, mul_pow, ← ENat.toENNReal_add]
      exact ENNReal.div_le_div_right (ENat.toENNReal_le.2 (adicOrder_add_le_adicOrder_mul I _ _)) _

/-- The asymptotic Samuel function of a principal ideal `(a)` takes the value `1` at a regular
nonunit `a`. -/
@[simp]
theorem asymptoticSamuelFunction_span_singleton_self {a : R} (ha : IsRegular a) (hau : ¬ IsUnit a) :
    (span {a}).asymptoticSamuelFunction a = 1 := by
  refine le_antisymm ((asymptoticSamuelFunction_le_iff _).mpr fun n _ ↦ ?_) ?_
  · rw [adicOrder_span_singleton_pow_self ha hau]
    exact ENNReal.div_self_le_one
  · refine (adicOrder_le_asymptoticSamuelFunction _ a).trans' ?_
    exact_mod_cast (one_le_adicOrder_iff _).mpr (mem_span_singleton_self a)

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] (I : Ideal R) {x : R}

/-- The asymptotic Samuel function of `-x` is that of `x`. -/
@[simp]
theorem asymptoticSamuelFunction_neg (x : R) :
    I.asymptoticSamuelFunction (-x) = I.asymptoticSamuelFunction x := by
  simp only [asymptoticSamuelFunction_def]
  refine iSup_congr fun n ↦ ?_
  rcases Nat.even_or_odd (n + 1) with h | h <;> simp [h.neg_pow]

/-- If `c < v_I(x)` for a natural number `c`, then `x ∈ (I ^ c)‾`: some power of `x` satisfies
`xⁿ ∈ (I ^ c) ^ n` with `n ≥ 1`. -/
theorem mem_integralClosure_pow_of_natCast_lt_asymptoticSamuelFunction {c : ℕ}
    (h : (c : ℝ≥0∞) < I.asymptoticSamuelFunction x) : x ∈ (I ^ c).integralClosure := by
  obtain ⟨n, hn0, hn⟩ := (lt_asymptoticSamuelFunction_iff I).1 h
  rw [ENNReal.lt_div_iff_mul_lt (Or.inr (ENNReal.natCast_ne_top c))
    (Or.inl (ENNReal.natCast_ne_top n))] at hn
  have hle : ((c * n : ℕ) : ℕ∞) ≤ I.adicOrder (x ^ n) := by
    rw [← ENat.toENNReal_le]
    simpa using hn.le
  rw [natCast_le_adicOrder_iff, pow_mul] at hle
  exact mem_integralClosure_of_pow_mem_pow hn0 hle

/-- If `x ∈ (I ^ c)‾`, then `c ≤ v_I(x)` (Huneke–Swanson, Corollary 6.9.1, the direction valid
over every commutative ring). -/
theorem natCast_le_asymptoticSamuelFunction_of_mem_integralClosure_pow {c : ℕ}
    (hx : x ∈ (I ^ c).integralClosure) : (c : ℝ≥0∞) ≤ I.asymptoticSamuelFunction x := by
  -- `I ^ c` is a reduction of `I ^ c ⊔ (x)`, so `x ^ (n + k) ∈ (I ^ c) ^ k` for some `n`
  obtain ⟨n, hn⟩ :=
    (isReductionOf_sup_span_singleton (mem_integralClosure_iff.1 hx)).exists_pow_add_eq
  have hmem (k : ℕ) : x ^ (n + k) ∈ I ^ (c * k) := by
    have hx' : x ∈ I ^ c ⊔ span {x} := mem_sup_right (mem_span_singleton_self x)
    have h₁ : x ^ (n + k) ∈ (I ^ c ⊔ span {x}) ^ (n + k) := Ideal.pow_mem_pow hx' _
    rw [hn k] at h₁
    rw [pow_mul]
    exact mul_le_left h₁
  -- hence `c ≤ ord_I(x ^ (n + k)) / (n + k) + c n / (n + k)`, which tends to `v_I(x)`
  have hnk : Tendsto (fun k : ℕ ↦ n + k) atTop atTop :=
    (tendsto_add_atTop_nat n).congr fun k ↦ Nat.add_comm k n
  have hlim := ((tendsto_adicOrder_pow_div_asymptoticSamuelFunction I x).comp hnk).add
    (ENNReal.Tendsto.const_mul (ENNReal.tendsto_inv_nat_nhds_zero.comp hnk)
      (Or.inr (ENNReal.natCast_ne_top (c * n))))
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim ((eventually_ne_atTop 0).mono fun k hk ↦ ?_)
  have hck := ENat.toENNReal_le.2 ((natCast_le_adicOrder_iff I (c * k)).2 (hmem k))
  rw [Function.comp_apply, Function.comp_apply, ← div_eq_mul_inv, ← ENNReal.add_div,
    ENNReal.le_div_iff_mul_le (Or.inl (by simp [hk])) (Or.inl (ENNReal.natCast_ne_top _))]
  calc (c : ℝ≥0∞) * ((n + k : ℕ) : ℝ≥0∞) = ((c * k : ℕ) : ℕ∞) + ((c * n : ℕ) : ℝ≥0∞) := by
        push_cast
        ring
    _ ≤ _ := by gcongr

/-- Over a Noetherian valuation domain, `c ≤ v_I(y)` implies `y ∈ I ^ c`. -/
private theorem mem_pow_of_natCast_le_asymptoticSamuelFunction {V : Type*} [CommRing V] [IsDomain V]
    [ValuationRing V] [IsNoetherianRing V] {I : Ideal V} {y : V} {c : ℕ}
    (h : (c : ℝ≥0∞) ≤ I.asymptoticSamuelFunction y) : y ∈ I ^ c := by
  obtain ⟨a, rfl⟩ := (IsBezout.isPrincipal_of_FG I (IsNoetherian.noetherian I)).principal
  rw [submodule_span_eq] at h ⊢
  by_contra hy
  rw [span_singleton_pow, mem_span_singleton] at hy
  have hc : c ≠ 0 := fun hc ↦ hy (by simp [hc])
  have hau : ¬ IsUnit a := fun hau ↦ hy (hau.pow c).dvd
  obtain ⟨t, ht⟩ := (ValuationRing.dvd_total (a ^ c) y).resolve_left hy
  have htu : ¬ IsUnit t := fun htu ↦ hy (htu.dvd_mul_right.mp (by rw [← ht]))
  rcases eq_or_ne a 0 with rfl | ha
  · -- `y ^ n ≠ 0` for every `n`, so `v_{(0)}(y) = 0`.
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hy (dvd_zero _)
    have h0 : (span {(0 : V)}).asymptoticSamuelFunction y ≤ 0 :=
      (asymptoticSamuelFunction_le_iff _).mpr fun n _ ↦ by
        rw [(adicOrder_eq_zero_iff _).mpr (by simp [hy0])]
        simp
    exact hc (by exact_mod_cast nonpos_iff_eq_zero.mp (h.trans h0))
  -- `a ^ c = y t` with `t` a nonunit, so `t ^ e = a s` for some `e`, and `a ^ (c e) = y ^ e (a s)`.
  have := IsHausdorff.of_isDomain (I := span {t}) (mt span_singleton_eq_top.mp htu)
  obtain ⟨e, s, hs⟩ := TauCeti.PreValuationRing.exists_dvd_pow_of_isHausdorff (ϖ := t) ha
  have he : e ≠ 0 := by
    rintro rfl
    exact hau (.of_mul_eq_one s (by rw [← hs, pow_zero]))
  have ha1 := asymptoticSamuelFunction_span_singleton_self (IsRegular.of_ne_zero ha) hau
  set v := (span {a}).asymptoticSamuelFunction
  have hv (y z : V) : v y + v z ≤ v (y * z) :=
    asymptoticSamuelFunction_add_le_asymptoticSamuelFunction_mul _ y z
  have hpow (z : V) {n : ℕ} (hn : n ≠ 0) : v (z ^ n) = n * v z :=
    asymptoticSamuelFunction_pow _ z hn
  have hle : ((e * c + 1 : ℕ) : ℝ≥0∞) ≤ (c * e : ℕ) :=
    calc ((e * c + 1 : ℕ) : ℝ≥0∞) ≤ e * v y + (v a + v s) := by
          rw [ha1, ← add_assoc]
          push_cast
          exact le_add_right (by gcongr)
      _ ≤ v (y ^ e) + v (a * s) := by
          rw [hpow y he]
          gcongr
          exact hv a s
      _ ≤ v (a ^ (c * e)) := by
          rw [pow_mul, ht, mul_pow, hs]
          exact hv _ _
      _ = (c * e : ℕ) := by
          rw [hpow a (mul_ne_zero hc he), ha1, mul_one]
  rw [Nat.cast_le] at hle
  lia

/-- Over a Noetherian ring, `c ≤ v_I(x)` exactly when `x ∈ (I ^ c)‾`, for every natural number `c`
(Huneke–Swanson, Corollary 6.9.1). -/
@[simp]
theorem natCast_le_asymptoticSamuelFunction_iff [IsNoetherianRing R] {c : ℕ} :
    (c : ℝ≥0∞) ≤ I.asymptoticSamuelFunction x ↔ x ∈ (I ^ c).integralClosure := by
  refine ⟨fun h ↦ mem_integralClosure_iff_forall_isNoetherianRing_valuationRing.mpr
    fun V _ _ _ _ φ ↦ ?_, natCast_le_asymptoticSamuelFunction_of_mem_integralClosure_pow I⟩
  rw [Ideal.map_pow]
  exact mem_pow_of_natCast_le_asymptoticSamuelFunction
    (h.trans (asymptoticSamuelFunction_le_asymptoticSamuelFunction_map I φ x))

/-- Over a Noetherian ring, `1 ≤ v_I(x)` exactly when `x` is integral over `I`. -/
@[simp]
theorem one_le_asymptoticSamuelFunction_iff [IsNoetherianRing R] :
    1 ≤ I.asymptoticSamuelFunction x ↔ x ∈ I.integralClosure := by
  simpa using natCast_le_asymptoticSamuelFunction_iff I (x := x) (c := 1)

/-- The numeral form of `Ideal.natCast_le_asymptoticSamuelFunction_iff`: over a Noetherian ring,
`c ≤ v_I(x)` exactly when `x ∈ (I ^ c)‾`. -/
@[simp]
theorem ofNat_le_asymptoticSamuelFunction_iff [IsNoetherianRing R] {c : ℕ} [c.AtLeastTwo] :
    (ofNat(c) : ℝ≥0∞) ≤ I.asymptoticSamuelFunction x ↔
      x ∈ (I ^ (ofNat(c) : ℕ)).integralClosure := by
  rw [← Nat.cast_ofNat, natCast_le_asymptoticSamuelFunction_iff]

end CommRing

end Ideal
