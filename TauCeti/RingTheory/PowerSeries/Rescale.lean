/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.Order
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Rescaling power series

This file records general facts about Mathlib's coefficientwise rescaling
`PowerSeries.rescale` of power series.

A series `f = a X + a₂ X² + ⋯` without constant term, rescaled by a multiple `c` of its linear
coefficient `a`, is divisible by `a c`, with a quotient whose linear coefficient is `1`:

`f(c X) = a c · g(X)`, `g(X) = X + a₂ (c / a) X² + a₃ (c / a) c X³ + ⋯`.

Over a complete local ring, `g` then has a compositional inverse, so the values of `f` on `c I`
are exactly `a c I` for an adic ideal `I`. This is how multiplication by an integer `n` on a
formal group is analysed deep inside the maximal ideal of a discrete valuation ring. When left
multiplication by `u` scales every norm by `‖u‖` and `‖u‖ s = r`, rescaling by `u` transports
weighted coefficient norms at radius `r` to weighted coefficient norms at radius `s`.

A series `q` with constant term `1` that satisfies the functional equation `q(ω X) = q(X) ^ N` is
`1` as soon as no positive power of `ω` equals `N` and nonzero elements of `R` cancel: if
`q ≠ 1`, write `q = 1 + X ^ n W` with `n ≥ 1` and `W(0) ≠ 0`; the coefficient of `X ^ n` is
`ω ^ n W(0)` on the left and `N W(0)` on the right.

A series `f` satisfies the eigen-equation `f(c X) = a f(X)` exactly when `c ^ n = a` for each
index `n` at which `f` has a nonzero coefficient, provided nonzero elements cancel. Over a
commutative normed ring with multiplicative norm, with `a = c ^ k`, `c ≠ 0` and `‖c‖ ≠ 1`, only the
index `n = k` remains, so `f` is a multiple of `X ^ k`.

## Main results

* `PowerSeries.rescale_C`: rescaling the variable fixes constant power series.
* `PowerSeries.rescale_neg_one_rescale_neg_one`: rescaling the variable by `-1` is an involution.
* `PowerSeries.constantCoeff_rescale`: rescaling the variable keeps the constant coefficient.
* `PowerSeries.constantCoeff_evalNegHom`: negating the variable keeps the constant coefficient.
* `PowerSeries.rescale_smul`, `PowerSeries.evalNegHom_smul`: rescaling and negating the variable
  commute with scalar multiplication.
* `PowerSeries.rescale_subst_eq_subst_rescale`: if `T(a X) = c • V`, then `F(T(a X)) = F(c X)(V)`.
* `PowerSeries.exists_rescale_eq_C_mul`: `f(c X) = a c · g(X)` with `g(X) = X + ⋯` when `f` has no
  constant term and its linear coefficient `a` divides `c`.
* `PowerSeries.coeff_multiset_prod_rescale_C_mul_rescale`: replacing `Q(t)` by `a Q(b t)`
  multiplies the coefficient of `tᵏ` in `∏_{x ∈ s} Q(x t)` by `a ^ |s| bᵏ`.
* `PowerSeries.map_coeff_multiset_prod_rescale`: the coefficients of `∏_{x ∈ s} G(x t)` commute
  with ring homomorphisms.
* `PowerSeries.norm_coeff_rescale_mul_pow`: rescaling by an element `u` scaling all norms by
  `‖u‖`, with `‖u‖ s = r`, identifies `‖coeff n (rescale u f)‖ sⁿ` with `‖coeff n f‖ rⁿ`.
* `PowerSeries.eq_one_of_rescale_eq_pow`: over a commutative semiring in which nonzero elements
  cancel, a series `q` with `q(0) = 1` and `q(ω X) = q(X) ^ N` is `1` when `ω ^ n ≠ N` for every
  `n ≠ 0`.
* `PowerSeries.rescale_eq_smul_iff`: over a commutative semiring in which nonzero elements
  cancel, `f(c X) = a • f(X)` if and only if `c ^ n = a` whenever `coeff n f ≠ 0`.
* `PowerSeries.rescale_eq_pow_smul_iff_eq_C_mul_X_pow`: over a commutative semiring in which
  nonzero elements cancel, if `c ^ n = c ^ k` holds only for `n = k`, then
  `f(c X) = c ^ k • f(X)` if and only if `f = (coeff k f) X ^ k`. The case `k = 1` is
  `PowerSeries.rescale_eq_smul_iff_eq_C_mul_X`.
* `PowerSeries.rescale_eq_pow_smul_iff_eq_C_mul_X_pow_of_norm_ne_one`: the same statement in a
  commutative normed ring with multiplicative norm, for `c ≠ 0` and `‖c‖ ≠ 1`. The case `k = 1` is
  `PowerSeries.rescale_eq_smul_iff_eq_C_mul_X_of_norm_ne_one`.

## Provenance

Apart from `PowerSeries.eq_one_of_rescale_eq_pow`, no external source.

`PowerSeries.eq_one_of_rescale_eq_pow` is the series argument of
`New.CMLattice.thetaQuotient_eq_one` in `src/Lib/CM/ConjugateCurve.lean` of the Lean proof of the
Riemann hypothesis by Levent Alpöge with Claude, as published under Apache 2.0 at
<https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709>. There it is applied
over `ℂ` to the quotient of the theta series of two conjugate CM lattices, with `ω` a generator of
the ring of integers of `ℚ(√-d)` and `N` the norm of `ω`, the product of `ω` and its complex
conjugate; the contradiction with `ω ^ n = N` is drawn from `|ω| > 1` and `ω ∉ ℝ`. Here the
argument is separated from that setting: it holds over every commutative semiring in which nonzero
elements cancel (`IsCancelMulZero`), for any `ω` and `N` with `ω ^ n ≠ N` for `n ≠ 0`. It
splits off `X ^ n` with Mathlib's `PowerSeries.order` and `PowerSeries.divXPowOrder` instead of a
maximal power of `X` dividing `q - 1`, and it expands `q ^ N` by `geom_sum_mul_add` instead of
`mul_geom_sum`, which needs subtraction.
-/

public section

namespace PowerSeries

/-- Rescaling the power-series variable fixes constant power series. -/
@[simp]
theorem rescale_C {R : Type*} [CommSemiring R] (a b : R) :
    rescale a (C b) = C b := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h <;> simp [h]

/-- Rescaling the power-series variable by `-1` is an involution: `F(-(-X)) = F(X)`. -/
@[simp]
theorem rescale_neg_one_rescale_neg_one {R : Type*} [CommRing R] (F : R⟦X⟧) :
    rescale (-1) (rescale (-1) F) = F := by
  simp [rescale_rescale]

/-- Rescaling the variable does not change the constant coefficient. -/
@[simp]
theorem constantCoeff_rescale {R : Type*} [CommSemiring R] (a : R) (f : R⟦X⟧) :
    constantCoeff (rescale a f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp

/-- Negating the power-series variable does not change the constant coefficient. -/
@[simp]
theorem constantCoeff_evalNegHom {R : Type*} [CommRing R] (f : R⟦X⟧) :
    constantCoeff (evalNegHom f) = constantCoeff f := by
  rw [evalNegHom, constantCoeff_rescale]

/-- Rescaling commutes with scalar multiplication. -/
@[simp]
theorem rescale_smul {R S : Type*} [Semiring R] [CommSemiring S] [Module R S]
    [SMulCommClass R S S] (a : S) (r : R) (f : S⟦X⟧) :
    rescale a (r • f) = r • rescale a f := by
  ext n
  simp [coeff_rescale, mul_smul_comm]

/-- Negating the power-series variable commutes with scalar multiplication. -/
@[simp]
theorem evalNegHom_smul {R S : Type*} [Semiring R] [CommRing S] [Module R S]
    [SMulCommClass R S S] (r : R) (f : S⟦X⟧) :
    evalNegHom (r • f) = r • evalNegHom f :=
  rescale_smul (-1) r f

/-- If `T(a X) = c • V` for a substitutable series `V`, then rescaling the composite `F(T)`
by `a` gives the composite of `F(c X)` with `V`. The coefficients of `F` may lie in a base ring. -/
theorem rescale_subst_eq_subst_rescale {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (F : R⟦X⟧) {T V : S⟦X⟧} {a : S} {c : R} (hV : HasSubst V) (h : rescale a T = c • V) :
    rescale a (F.subst T) = (rescale c F).subst V := by
  have hT : HasSubst T := by
    have hs : HasSubst (c • V) := hV.smul' c
    simpa only [← h, HasSubst, ← constantCoeff_eq, constantCoeff_rescale] using hs
  calc
    rescale a (F.subst T) = F.subst (rescale a T) := by
      simp only [rescale_eq_subst, subst_comp_subst_apply hT (HasSubst.smul_X' a)]
    _ = F.subst (c • V) := congrArg (subst · F) h
    _ = (rescale c F).subst V := by
      simp only [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' c) hV,
        subst_smul hV, subst_X hV]

/-- A series without constant term, rescaled by a multiple `c` of its linear coefficient `a`, is
`a c` times a series of the form `X + ⋯`: `f(c X) = a c · g(X)`. -/
theorem exists_rescale_eq_C_mul {R : Type*} [CommSemiring R] {f : R⟦X⟧}
    (hf : constantCoeff f = 0) {c : R} (hc : coeff 1 f ∣ c) :
    ∃ g : R⟦X⟧, constantCoeff g = 0 ∧ coeff 1 g = 1 ∧
      rescale c f = C (coeff 1 f * c) * g := by
  obtain ⟨d, hd⟩ := hc
  refine ⟨mk fun i ↦ if i = 0 then 0 else if i = 1 then 1 else coeff i f * d * c ^ (i - 2),
    by simp [← coeff_zero_eq_constantCoeff_apply], by simp, ?_⟩
  ext i
  rw [coeff_rescale, coeff_C_mul, coeff_mk]
  rcases i with _ | _ | i
  · simp [hf]
  · simp [mul_comm]
  · simp [hd]
    ring

/-- **Homogeneity of `∏ Q(x t)`**: replacing `Q(t)` by `a Q(b t)` multiplies the coefficient of
`tᵏ` in `∏_{x ∈ s} Q(x t)` by `a ^ |s| bᵏ`. -/
theorem coeff_multiset_prod_rescale_C_mul_rescale {R : Type*} [CommSemiring R] (a b : R)
    (Q : PowerSeries R) (s : Multiset R) (k : ℕ) :
    coeff k (s.map fun x => rescale x (C a * rescale b Q)).prod =
      a ^ s.card * b ^ k * coeff k (s.map fun x => rescale x Q).prod := by
  have h : (s.map fun x => rescale x (C a * rescale b Q)).prod =
      C (a ^ s.card) * rescale b (s.map fun x => rescale x Q).prod := by
    simp [Multiset.prod_map_mul, map_multiset_prod, Multiset.map_map, rescale_rescale, mul_comm]
  rw [h, coeff_C_mul, coeff_rescale, mul_assoc]

/-- The coefficients of `∏_{x ∈ s} G(x t)` commute with ring homomorphisms. -/
theorem map_coeff_multiset_prod_rescale {R S F : Type*} [CommSemiring R] [CommSemiring S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (G : R⟦X⟧) (s : Multiset R) (k : ℕ) :
    f (coeff k (s.map fun x => rescale x G).prod) =
      coeff k ((s.map f).map fun x => rescale x (G.map (f : R →+* S))).prod := by
  rw [← RingHom.coe_coe f, ← coeff_map, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, ← rescale_map, RingHom.coe_coe]

/-- Rescaling by an element `u` by which left multiplication scales every norm by `‖u‖` (for
instance a multiplicative unit, `TauCeti.IsNormMulUnit`) preserves weighted coefficient norms
when the weight is changed by `‖u‖`: if `‖u‖ * s = r`, then
`‖coeff n (rescale u f)‖ * s ^ n = ‖coeff n f‖ * r ^ n`. -/
theorem norm_coeff_rescale_mul_pow {R : Type*} [CommSemiring R] [Norm R] (f : R⟦X⟧) {u : R}
    (hu : ∀ x : R, ‖u * x‖ = ‖u‖ * ‖x‖) {r s : ℝ} (hrs : ‖u‖ * s = r) (n : ℕ) :
    ‖coeff n (rescale u f)‖ * s ^ n = ‖coeff n f‖ * r ^ n := by
  rw [coeff_rescale]
  simpa only [smul_eq_mul] using
    TauCeti.norm_pow_smul_mul_pow (TauCeti.norm_smul_mul_of_norm_mul hu hrs) n (coeff n f)

/-- Over a commutative semiring in which nonzero elements cancel, a power series `q` with constant
term `1` and `q(ω X) = q(X) ^ N` is `1`, provided no positive power of `ω` equals `N`. -/
theorem eq_one_of_rescale_eq_pow {R : Type*} [CommSemiring R] [IsCancelMulZero R] {ω : R}
    {N : ℕ} (hω : ∀ n ≠ 0, ω ^ n ≠ N) {q : R⟦X⟧} (hq : constantCoeff q = 1)
    (h : rescale ω q = q ^ N) : q = 1 := by
  -- Write `q = f + 1` with `f(0) = 0`, so that `q ^ N = (∑_{i < N} q ^ i) f + 1`.
  set f : R⟦X⟧ := X * mk fun p ↦ coeff (p + 1) q
  have hqf : q = f + 1 := by
    conv_lhs => rw [eq_X_mul_shift_add_const q]
    rw [hq, map_one]
  have hf0 : constantCoeff f = 0 := by simp [f]
  have hgeom : q ^ N = (∑ i ∈ Finset.range N, q ^ i) * f + 1 := by
    rw [hqf]
    exact (geom_sum_mul_add f N).symm
  by_contra hne
  have hf : f ≠ 0 := fun hf ↦ hne (by rw [hqf, hf, zero_add])
  -- Split `f = X ^ n * W` with `n ≠ 0` and `W(0) ≠ 0`.
  obtain ⟨n, W, hn, hW, hfW⟩ :
      ∃ (n : ℕ) (W : R⟦X⟧), n ≠ 0 ∧ constantCoeff W ≠ 0 ∧ f = X ^ n * W := by
    refine ⟨f.order.toNat, divXPowOrder f, ?_, ?_, X_pow_order_mul_divXPowOrder.symm⟩
    · rw [Ne, ENat.toNat_eq_zero, not_or]
      exact ⟨order_ne_zero_iff_constCoeff_eq_zero.2 hf0, order_eq_top.not.2 hf⟩
    · rw [constantCoeff_divXPowOrder]
      exact coeff_order hf
  -- In degree `n`, `q(ω X) = q ^ N` reads `ω ^ n W(0) = N W(0)`.
  have h_coeff := congrArg (coeff n) (h.trans hgeom)
  rw [coeff_rescale, hqf, hfW] at h_coeff
  simp [coeff_X_pow_mul', coeff_one, hn, mul_left_comm] at h_coeff
  exact hω n hn (h_coeff.resolve_right hW)

/-- Over a commutative semiring in which nonzero elements cancel, rescaling the variable of `f`
by `c` equals multiplying `f` by `a` if and only if `c ^ n = a` for each index `n` at which the
coefficient of `f` is nonzero. -/
theorem rescale_eq_smul_iff {R : Type*} [CommSemiring R] [IsCancelMulZero R] (f : R⟦X⟧)
    (c a : R) : rescale c f = a • f ↔ ∀ n, coeff n f ≠ 0 → c ^ n = a := by
  rw [PowerSeries.ext_iff]
  refine forall_congr' fun n ↦ ?_
  simp only [coeff_rescale, coeff_smul, smul_eq_mul]
  refine ⟨fun h hn ↦ mul_right_cancel₀ hn h, fun h ↦ ?_⟩
  by_cases hn : coeff n f = 0
  · simp [hn]
  · rw [h hn]

/-- Over a commutative semiring in which nonzero elements cancel, if `c ^ n = c ^ k` holds only for
`n = k`, then rescaling the variable of `f` by `c` equals multiplying `f` by `c ^ k` if and only if
`f` is a multiple `a X ^ k` of `X ^ k`, namely with `a` the coefficient of `X ^ k`. -/
theorem rescale_eq_pow_smul_iff_eq_C_mul_X_pow {R : Type*} [CommSemiring R] [IsCancelMulZero R]
    (f : R⟦X⟧) {c : R} {k : ℕ} (hc : ∀ n : ℕ, c ^ n = c ^ k → n = k) :
    rescale c f = c ^ k • f ↔ f = C (coeff k f) * X ^ k := by
  rw [rescale_eq_smul_iff]
  refine ⟨fun h ↦ ?_, fun h n hn ↦ ?_⟩
  · ext n
    rw [coeff_C_mul_X_pow]
    split_ifs with hnk
    · rw [hnk]
    · by_contra hne
      exact hnk (hc n (h n hne))
  · rw [h, coeff_C_mul_X_pow] at hn
    rw [(ite_ne_right_iff.1 hn).1]

/-- Over a commutative semiring in which nonzero elements cancel, if `c ^ n = c` holds only for
`n = 1`, then rescaling the variable of `f` by `c` equals multiplying `f` by `c` if and only if
`f` is a multiple `a X` of `X`, namely with `a` the coefficient of `X`. -/
theorem rescale_eq_smul_iff_eq_C_mul_X {R : Type*} [CommSemiring R] [IsCancelMulZero R]
    (f : R⟦X⟧) {c : R} (hc : ∀ n : ℕ, c ^ n = c → n = 1) :
    rescale c f = c • f ↔ f = C (coeff 1 f) * X := by
  simpa only [pow_one] using
    rescale_eq_pow_smul_iff_eq_C_mul_X_pow f (c := c) (k := 1) (by simpa only [pow_one] using hc)

/-- Over a commutative normed ring with multiplicative norm, for `c ≠ 0` with `‖c‖ ≠ 1`, rescaling
the variable of `f` by `c` equals multiplying `f` by `c ^ k` if and only if `f` is a multiple
`a X ^ k` of `X ^ k`, namely with `a` the coefficient of `X ^ k`. -/
theorem rescale_eq_pow_smul_iff_eq_C_mul_X_pow_of_norm_ne_one {K : Type*} [NormedCommRing K]
    [NormMulClass K] (f : K⟦X⟧) {c : K} (h0 : c ≠ 0) (h1 : ‖c‖ ≠ 1) (k : ℕ) :
    rescale c f = c ^ k • f ↔ f = C (coeff k f) * X ^ k :=
  rescale_eq_pow_smul_iff_eq_C_mul_X_pow f fun _ ↦
    (TauCeti.pow_right_inj_of_norm_ne_one (norm_pos_iff.2 h0) h1).1

/-- Over a commutative normed ring with multiplicative norm, for `c ≠ 0` with `‖c‖ ≠ 1`, rescaling
the variable of `f` by `c` equals multiplying `f` by `c` if and only if `f` is a multiple `a X` of
`X`, namely with `a` the coefficient of `X`. -/
theorem rescale_eq_smul_iff_eq_C_mul_X_of_norm_ne_one {K : Type*} [NormedCommRing K]
    [NormMulClass K] (f : K⟦X⟧) {c : K} (h0 : c ≠ 0) (h1 : ‖c‖ ≠ 1) :
    rescale c f = c • f ↔ f = C (coeff 1 f) * X := by
  simpa only [pow_one] using rescale_eq_pow_smul_iff_eq_C_mul_X_pow_of_norm_ne_one f h0 h1 1

end PowerSeries
