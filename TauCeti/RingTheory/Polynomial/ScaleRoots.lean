/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.ScaleRoots

import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic

/-!
# Root scaling of finite products, derivatives and separability

Scaling roots commutes with finite products over a commutative semiring without zero
divisors, and with finite products of monic polynomials over any commutative semiring.
This transports factorizations into linear factors through integral normalization.
Over any semiring, scaling the roots by `s` also multiplies the subleading coefficient by `s`
on the right, so it preserves the vanishing of that coefficient; over any ring, subtracting two
same-degree polynomials after scaling roots by `s` multiplies each difference coefficient by
`s ^ (n - i)` (`Polynomial.coeff_scaleRoots_sub_scaleRoots`).

The derivative of `p.scaleRoots s` is `(derivative p).scaleRoots s` up to the factor
`s ^ (natDegree p - 1 - natDegree p')`, so scaling the roots by a unit preserves separability.
This is how a separable polynomial over a valued field is given integral coefficients without
losing separability. Over a commutative semiring without zero divisors, scaling the roots by a
unit defines a multiplicative automorphism `Polynomial.scaleRootsMulEquiv` of `R[X]`, and hence
preserves irreducibility (`Irreducible.scaleRoots`).

For a monic family `Q(t, Y)` with coefficients polynomial in `t`, scaling the roots of `Q(1 / s, Y)`
by a suitable power of `s` gives a monic family with coefficients polynomial in `s`, so regular at
`s = 0` (`Polynomial.Monic.exists_map_evalRingHom_eq_scaleRoots_map_evalRingHom_inv`).

For an algebra `K` over `F` that is a domain, scaling the roots of `p : F[X]` by `u` multiplies
the roots of `p` in `K` by `algebraMap F K u` when that is a unit, even if `algebraMap F K` is not
injective (`Polynomial.aroots_scaleRoots`). So for `φ : K →* L` and `c := φ (algebraMap F K u)`,
substituting `C c * X` into the product of the linear factors `X - C (φ x)` over the roots `x`
of `p.scaleRoots u` gives `C (c ^ n)` times the product of the linear factors over the roots of
`p`, where `n` is the number of roots of `p` in `K` counted with multiplicity
(`Polynomial.multiset_prod_X_sub_C_aroots_scaleRoots_comp`). The latter product therefore
divides the former
(`Polynomial.multiset_prod_X_sub_C_aroots_dvd_multiset_prod_X_sub_C_aroots_scaleRoots_comp`).
These three declarations are adapted from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/New/Congruences/GaloisRepresentations/AttachedRepresentations.lean`, porting the approach
of @weiwensangsang in [Tau Ceti PR #47705](https://github.com/TauCetiProject/TauCeti/pull/47705).
-/

public section

namespace Polynomial

variable {R ι : Type*}

/-- Scaling the roots by `s` multiplies the subleading coefficient by `s`. -/
@[simp]
theorem nextCoeff_scaleRoots [Semiring R] (p : R[X]) (s : R) :
    (p.scaleRoots s).nextCoeff = p.nextCoeff * s := by
  rcases Nat.eq_zero_or_pos p.natDegree with h | h
  · simp [nextCoeff, h]
  · simp [nextCoeff_of_natDegree_pos, h, Nat.sub_sub_self h]

/-- For polynomials of the same degree `n`, subtracting after scaling roots multiplies each
difference coefficient by `s ^ (n - i)`. -/
theorem coeff_scaleRoots_sub_scaleRoots [Ring R] {p q : R[X]} {n : ℕ}
    (hp : p.natDegree = n) (hq : q.natDegree = n) (s : R) (i : ℕ) :
    (p.scaleRoots s - q.scaleRoots s).coeff i = (p - q).coeff i * s ^ (n - i) := by
  rw [coeff_sub, coeff_scaleRoots, coeff_scaleRoots, hp, hq, coeff_sub, sub_mul]

variable [CommSemiring R]

/-- Scaling roots commutes with a finite product of monic polynomials, even when the
coefficient semiring has zero divisors. -/
theorem prod_scaleRoots_of_monic (s : Finset ι) (f : ι → R[X]) (a : R)
    (hf : ∀ i ∈ s, (f i).Monic) :
    (∏ i ∈ s, f i).scaleRoots a = ∏ i ∈ s, (f i).scaleRoots a := by
  classical
  nontriviality R
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.prod_insert hi, mul_scaleRoots', ih hf.2, Finset.prod_insert hi]
    simp [hf.1.leadingCoeff, (monic_prod_of_monic s f hf.2).leadingCoeff]

/-- Scaling all roots of a finite product scales the roots of every factor. -/
@[simp]
theorem prod_scaleRoots [NoZeroDivisors R] (s : Finset ι) (f : ι → R[X]) (a : R) :
    (∏ i ∈ s, f i).scaleRoots a = ∏ i ∈ s, (f i).scaleRoots a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, mul_scaleRoots_of_noZeroDivisors, ih]

/-- A ring map `φ` that preserves the degree of `p` sends the evaluation of `p.scaleRoots b` at
`a` to the evaluation of `(p.map φ).scaleRoots (φ b)` at `φ a`. -/
theorem map_eval_scaleRoots {S T : Type*} [Semiring S] [Semiring T]
    (φ : S →+* T) {p : S[X]} (hp : (p.map φ).natDegree = p.natDegree) (a b : S) :
    φ ((p.scaleRoots b).eval a) = ((p.map φ).scaleRoots (φ b)).eval (φ a) := by
  have hmap : (p.scaleRoots b).map φ = (p.map φ).scaleRoots (φ b) := by
    ext n
    simp [hp]
  rw [← hmap, eval_map, eval₂_at_apply]

/-- **The derivative of a root scaling.** Scaling the roots of `p` by `s` and differentiating
agrees with scaling the roots of `p'` by `s`, up to the factor `s ^ (d - 1 - d')` accounting for
the drop from `d = natDegree p` to `d' = natDegree p'`. -/
theorem derivative_scaleRoots (p : R[X]) (s : R) :
    derivative (p.scaleRoots s) =
      C (s ^ (p.natDegree - 1 - (derivative p).natDegree)) * (derivative p).scaleRoots s := by
  ext i
  rw [coeff_derivative, coeff_C_mul, coeff_scaleRoots, coeff_scaleRoots, coeff_derivative]
  rcases le_or_gt i (derivative p).natDegree with hi | hi
  · -- the exponents agree, as `i ≤ natDegree p' ≤ natDegree p - 1`
    have hd := natDegree_derivative_le p
    rw [show p.natDegree - (i + 1) = p.natDegree - 1 - (derivative p).natDegree +
      ((derivative p).natDegree - i) by omega, pow_add]
    ring
  · -- both coefficients vanish above the degree of `p'`
    have h0 : p.coeff (i + 1) * (i + 1 : R) = 0 := by
      rw [← coeff_derivative]
      exact coeff_eq_zero_of_natDegree_lt hi
    rw [mul_right_comm, h0]
    simp

/-- **Scaling the roots by a unit preserves separability.** -/
theorem Separable.scaleRoots {p : R[X]} (hp : p.Separable) {s : R} (hs : IsUnit s) :
    (p.scaleRoots s).Separable := by
  rw [Separable, derivative_scaleRoots, isCoprime_mul_unit_left_right (isUnit_C.mpr (hs.pow _))]
  exact isCoprime_scaleRoots _ _ s hs hp

/-- Scaling the roots of polynomials over a commutative semiring without zero divisors by a unit
`a : Rˣ` is a multiplicative automorphism of `R[X]`. -/
noncomputable def scaleRootsMulEquiv [NoZeroDivisors R] (a : Rˣ) : R[X] ≃* R[X] where
  toFun p := p.scaleRoots (a : R)
  invFun p := p.scaleRoots (a⁻¹ : Rˣ)
  left_inv p := by simp [← scaleRoots_mul]
  right_inv p := by simp [← scaleRoots_mul]
  map_mul' p q := mul_scaleRoots_of_noZeroDivisors p q a

@[simp]
theorem scaleRootsMulEquiv_apply [NoZeroDivisors R] (a : Rˣ) (p : R[X]) :
    scaleRootsMulEquiv a p = p.scaleRoots (a : R) := by rfl

@[simp]
theorem scaleRootsMulEquiv_symm_apply [NoZeroDivisors R] (a : Rˣ) (p : R[X]) :
    (scaleRootsMulEquiv a).symm p = p.scaleRoots (a⁻¹ : Rˣ) := by rfl

/-- **Scaling the roots by a unit preserves irreducibility.** -/
theorem _root_.Irreducible.scaleRoots [NoZeroDivisors R] {p : R[X]} (hp : Irreducible p)
    {s : R} (hs : IsUnit s) : Irreducible (p.scaleRoots s) := by
  obtain ⟨a, rfl⟩ := hs
  exact hp.map (scaleRootsMulEquiv a)

/-- **Roots scaled at infinity.** For `Q(t, Y)` monic in `Y` with coefficients in `K[t]`, there are
`D` and a polynomial `F(s, Y)`, monic in `Y` of the same degree with coefficients in `K[s]`, such
that for every `s ≠ 0` the roots of `F(s, Y)` are `s ^ D` times those of `Q(1 / s, Y)`. Thus `F` is
a model of `Q` that is regular at `t = ∞`. -/
theorem Monic.exists_map_evalRingHom_eq_scaleRoots_map_evalRingHom_inv {K : Type*} [Semifield K]
    {Q : K[X][X]} (hQ : Q.Monic) :
    ∃ (D : ℕ) (F : K[X][X]), F.Monic ∧ F.natDegree = Q.natDegree ∧
      ∀ s ≠ 0, F.map (evalRingHom s) = (Q.map (evalRingHom s⁻¹)).scaleRoots (s ^ D) := by
  set n := Q.natDegree
  set D := (Finset.range n).sup fun k ↦ (Q.coeff k).natDegree
  have hD (k : ℕ) (hk : k < n) : (Q.coeff k).natDegree ≤ (n - k) * D :=
    (Finset.le_sup (f := fun k ↦ (Q.coeff k).natDegree) (Finset.mem_range.mpr hk)).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨D, TauCeti.Polynomial.monicOfCoeff fun k : Fin n ↦ reflect ((n - k) * D) (Q.coeff k),
    TauCeti.Polynomial.monic_monicOfCoeff _, TauCeti.Polynomial.natDegree_monicOfCoeff _,
    fun s hs ↦ ?_⟩
  -- Both sides are monic of degree `n`, so it suffices to compare the lower coefficients.
  rw [TauCeti.Polynomial.map_monicOfCoeff, ← TauCeti.Polynomial.monicOfCoeff_coeff
    ((monic_scaleRoots_iff (s ^ D)).mpr (hQ.map (evalRingHom s⁻¹)))
    ((natDegree_scaleRoots _ _).trans (hQ.natDegree_map _))]
  refine congrArg _ (_root_.funext fun k ↦ ?_)
  have h : (reflect ((n - k) * D) (Q.coeff k)).eval s =
      (Q.coeff k).eval s⁻¹ * s ^ ((n - k) * D) := by
    rw [← mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hs), ← inv_pow]
    simpa using (Q.coeff k).eval₂_inv_reflect_mul_pow (RingHom.id K) (inv_ne_zero hs) (hD k k.isLt)
  simp [h, hQ.natDegree_map, n, ← pow_mul, mul_comm D]

/-- When `algebraMap F K u` is a unit of `K`, scaling the roots of `p` by `u` multiplies every
root of `p` in `K` by `algebraMap F K u`, even when `algebraMap F K` is not injective. -/
theorem aroots_scaleRoots {F K : Type*} [CommRing F] [CommRing K] [IsDomain K] [Algebra F K]
    (p : F[X]) {u : F} (hu : IsUnit (algebraMap F K u)) :
    (p.scaleRoots u).aroots K = (p.aroots K).map fun x ↦ algebraMap F K u * x := by
  obtain ⟨q, hq⟩ : ∃ q, p.map (algebraMap F K) = q := ⟨_, rfl⟩
  have hdeg : q.natDegree ≤ p.natDegree := hq ▸ natDegree_map_le
  have hmap : (p.scaleRoots u).map (algebraMap F K) =
      C (algebraMap F K u ^ (p.natDegree - q.natDegree)) * q.scaleRoots (algebraMap F K u) := by
    ext i
    have hc : q.coeff i = algebraMap F K (p.coeff i) := by rw [← hq, coeff_map]
    rw [coeff_map, coeff_scaleRoots, coeff_C_mul, coeff_scaleRoots, hc, map_mul, map_pow]
    by_cases hi : i ≤ q.natDegree
    · rw [show p.natDegree - i = (p.natDegree - q.natDegree) + (q.natDegree - i) by omega, pow_add]
      ring
    · simp [← hc, coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]
  rw [aroots, aroots, hmap, roots_C_mul _ (hu.pow _).ne_zero, roots_scaleRoots _ hu, ← hq]

/-- When `algebraMap F K u` is a unit of `K`, substituting `C (φ (algebraMap F K u)) * X` into
the linear-factor product over `(p.scaleRoots u).aroots K` pulls out
`C (φ (algebraMap F K u) ^ (p.aroots K).card)` times the linear-factor product over
`p.aroots K`. -/
theorem multiset_prod_X_sub_C_aroots_scaleRoots_comp {F K L : Type*} [CommRing F] [CommRing K]
    [IsDomain K] [Algebra F K] [CommRing L] (φ : K →* L) (p : F[X]) {u : F}
    (hu : IsUnit (algebraMap F K u)) :
    (((p.scaleRoots u).aroots K).map fun x ↦ X - C (φ x)).prod.comp
        (C (φ (algebraMap F K u)) * X) =
      C (φ (algebraMap F K u) ^ (p.aroots K).card) *
        ((p.aroots K).map fun x ↦ X - C (φ x)).prod := by
  simpa [aroots_scaleRoots p hu, Multiset.map_map, Function.comp_def] using
    multiset_prod_X_sub_C_map_mul_comp ((p.aroots K).map φ) (φ (algebraMap F K u))

/-- When `algebraMap F K u` is a unit of `K`, the linear-factor product over `p.aroots K` divides
the linear-factor product over `(p.scaleRoots u).aroots K` evaluated at
`C (φ (algebraMap F K u)) * X`. -/
theorem multiset_prod_X_sub_C_aroots_dvd_multiset_prod_X_sub_C_aroots_scaleRoots_comp
    {F K L : Type*} [CommRing F] [CommRing K] [IsDomain K] [Algebra F K] [CommRing L]
    (φ : K →* L) (p : F[X]) {u : F}
    (hu : IsUnit (algebraMap F K u)) :
    ((p.aroots K).map fun x ↦ X - C (φ x)).prod ∣
      (((p.scaleRoots u).aroots K).map fun x ↦ X - C (φ x)).prod.comp
        (C (φ (algebraMap F K u)) * X) :=
  multiset_prod_X_sub_C_aroots_scaleRoots_comp φ p hu ▸ dvd_mul_left _ _

end Polynomial
