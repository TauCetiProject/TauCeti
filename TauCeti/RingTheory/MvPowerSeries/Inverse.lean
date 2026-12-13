/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Finsupp.WellFounded

/-!
# Monoid homomorphisms, `invOfUnit` and geometric series

`MvPowerSeries.invOfUnit D u` inverts a power series whose constant coefficient is the unit `u`.
Monoid homomorphisms between power series rings preserve this inverse, provided the constant
coefficient of the image is also a specified unit. The inverse of `1 - a Xᵢ` is the geometric
series `∑ₙ aⁿ Xᵢⁿ`, so its coefficient at each power `Xᵢⁿ` is `aⁿ`.

More generally, for a nonzero exponent `e` the inverse of `1 - Xᵉ` is the geometric series
`∑ₙ Xⁿᵉ`, and for finitely many nonzero exponents `eₖ` the inverse of `∏ₖ (1 - X^(eₖ))` has
coefficient at `t` the number of ways of writing `t = ∑ₖ mₖ eₖ` with natural numbers `mₖ`. Such
products of geometric series are the generating functions of combinatorial objects built from
finitely many kinds of pieces, each of which can be used any number of times.

## Main results

* `MvPowerSeries.map_invOfUnit`: for a monoid homomorphism `φ` between multivariate power
  series rings, `φ (invOfUnit D u) = invOfUnit (φ D) v`, given `constantCoeff D = u` and
  `constantCoeff (φ D) = v`.
* `MvPowerSeries.map_inv_aux`, `MvPowerSeries.map_invOfUnit_ringHom`, `MvPowerSeries.map_inv`:
  coefficient ring homomorphisms `MvPowerSeries.map f` commute with `inv.aux`, `invOfUnit`
  (without any hypothesis on `constantCoeff`), and field inverses `φ⁻¹`.
* `PowerSeries.map_invOfUnit`, `PowerSeries.map_inv_aux`, `PowerSeries.map_invOfUnit_ringHom`,
  `PowerSeries.map_inv`: the corresponding statements in one variable.
* `MvPowerSeries.invOfUnit_invOfUnit`, `PowerSeries.invOfUnit_invOfUnit`: inverting twice
  recovers the series: if `constantCoeff φ = u`, then inverting `invOfUnit φ u` with respect to
  `u⁻¹` gives back `φ`.
* `MvPowerSeries.coeff_single_eq_pow_of_one_sub_C_mul_X_mul_eq_one`: a right inverse of
  `1 - a Xᵢ` has coefficient `aⁿ` at every power `Xᵢⁿ`.
* `MvPowerSeries.mul_one_sub_monomial_eq_one_iff`: the inverse of `1 - Xᵉ` is `∑ₙ Xⁿᵉ`.
* `MvPowerSeries.mul_prod_one_sub_monomial_eq_one_iff`: the coefficients of the inverse of
  `∏ₖ (1 - X^(eₖ))` count the decompositions `t = ∑ₖ mₖ eₖ`.

## Implementation notes

Only multiplication and `1` are needed for `map_invOfUnit`, so it uses `MonoidHomClass`. It applies
to coefficient maps, variable renamings, and substitution algebra homomorphisms. The source and
target variable types and coefficient rings may differ; neither coefficient ring needs to be
commutative. The two units independently certify the source and image constant coefficients:
no compatibility between the homomorphism and `constantCoeff` is assumed. For `MvPowerSeries.map f`
induced by a ring homomorphism `f : R →+* S`, compatibility with `inv.aux` holds unconditionally
by induction on the multi-index.

## Provenance

Adapted from Michael Stoll's `EllipticCurves` project (Apache-2.0),
[`EllipticCurves/WeierstrassFormalGroup/Chord.lean`](https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a/EllipticCurves/WeierstrassFormalGroup/Chord.lean),
the private `ringHom_invOfUnit` and its specialisation `rename_swap_invOfUnit`. The source fixes
the constant coefficients to `1` and works over a commutative ring; here the units are arbitrary
and the coefficient rings need not be commutative.
-/

public section

variable {σ τ R S : Type*} [Ring R] [Ring S]

namespace MvPowerSeries

/-- A monoid homomorphism between multivariate power series rings carries `invOfUnit` to the
`invOfUnit` of the image. -/
theorem map_invOfUnit {F : Type*} [FunLike F (MvPowerSeries σ R) (MvPowerSeries τ S)]
    [MonoidHomClass F (MvPowerSeries σ R) (MvPowerSeries τ S)] (φ : F) {D : MvPowerSeries σ R}
    {u : Rˣ} {v : Sˣ} (hD : constantCoeff D = u) (hD' : constantCoeff (φ D) = v) :
    φ (invOfUnit D u) = invOfUnit (φ D) v :=
  left_inv_eq_right_inv
    (map_mul_eq_one φ (invOfUnit_mul D u hD))
    (mul_invOfUnit (φ D) v hD')

/-- Applying a coefficient ring homomorphism to the recursive inverse series `inv.aux` is the
recursive inverse series of the image. -/
@[simp]
theorem map_inv_aux (f : R →+* S) (a : R) (φ : MvPowerSeries σ R) :
    map f (inv.aux a φ) = inv.aux (f a) (map f φ) := by
  classical
  ext n
  induction n using WellFoundedLT.induction with | ind n ih =>
  rw [coeff_map, coeff_inv_aux, coeff_inv_aux]
  split_ifs with hn
  · rfl
  · rw [map_mul, map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hlt
    · rw [map_mul, ← coeff_map, ← coeff_map, ih x.2 hlt]
    · exact f.map_zero

/-- For a unit `u : (MvPowerSeries σ R)ˣ`, its inverse in `MvPowerSeries σ R` is `invOfUnit` with
respect to the unit constant coefficient. -/
theorem val_inv_eq_invOfUnit (u : (MvPowerSeries σ R)ˣ) :
    (↑u⁻¹ : MvPowerSeries σ R) =
      invOfUnit (u : MvPowerSeries σ R)
        (Units.map (constantCoeff (σ := σ) (R := R)).toMonoidHom u) :=
  Units.inv_eq_of_mul_eq_one_right (mul_invOfUnit (u : MvPowerSeries σ R) _ rfl)

/-- Applying a coefficient ring homomorphism to `invOfUnit` is `invOfUnit` of the image with the
mapped unit, without any hypothesis on the constant coefficient of `φ`. -/
@[simp]
theorem map_invOfUnit_ringHom (f : R →+* S) (φ : MvPowerSeries σ R) (u : Rˣ) :
    map f (invOfUnit φ u) = invOfUnit (map f φ) (Units.map f u) :=
  map_inv_aux f (↑u⁻¹) φ

/-- Over fields, a coefficient ring homomorphism commutes with the totalized inverse `φ⁻¹` of a
multivariate power series. -/
@[simp]
protected theorem map_inv {k l : Type*} [Field k] [Field l] (f : k →+* l) (φ : MvPowerSeries σ k) :
    map f φ⁻¹ = (map f φ)⁻¹ := by
  -- The field inverse is defined as inv.aux with the inverse constant coefficient
  -- (MvPowerSeries.inv); Mathlib has no multivariate inv_eq_inv_aux rewrite lemma.
  change map f (inv.aux (constantCoeff φ)⁻¹ φ) =
    inv.aux (constantCoeff (map f φ))⁻¹ (map f φ)
  rw [map_inv_aux, constantCoeff_map, map_inv₀]

/-- **A right inverse of `1 - a Xᵢ` has coefficient `aⁿ` at every power `Xᵢⁿ`**: it is the
geometric series `∑ₙ aⁿ Xᵢⁿ`. -/
theorem coeff_single_eq_pow_of_one_sub_C_mul_X_mul_eq_one {g : MvPowerSeries σ R} {i : σ}
    {a : R} (hg : (1 - C a * X i) * g = 1) (n : ℕ) : coeff (Finsupp.single i n) g = a ^ n := by
  classical
  have hg' : g = 1 + C a * (X i * g) := by
    rwa [sub_mul, one_mul, sub_eq_iff_eq_add, mul_assoc] at hg
  induction n with
  | zero => rw [hg']; simp
  | succ n ih =>
    -- Multiplication by `Xᵢ` shifts the `Xᵢ`-exponent by one.
    have hX : coeff (Finsupp.single i (n + 1)) (X i * g) = coeff (Finsupp.single i n) g := by
      rw [X_def, add_comm n 1, Finsupp.single_add, coeff_add_monomial_mul, one_mul]
    rw [hg', map_add, coeff_C_mul, hX, ih, pow_succ']
    simp [coeff_one]

/-- Inverting twice with `invOfUnit` returns the original power series: when
`constantCoeff φ = u`, the `invOfUnit` of `invOfUnit φ u` with respect to `u⁻¹` is `φ`. -/
theorem invOfUnit_invOfUnit {φ : MvPowerSeries σ R} {u : Rˣ} (h : constantCoeff φ = u) :
    invOfUnit (invOfUnit φ u) u⁻¹ = φ :=
  left_inv_eq_right_inv (invOfUnit_mul _ u⁻¹ (constantCoeff_invOfUnit φ u))
    (invOfUnit_mul φ u h)

section GeometricSeries

/-! ### Products of geometric series of monomials -/

open Finset

variable {A : Type*} [CommRing A]

/-- **The inverse of `1 - Xᵉ` is the geometric series `∑ₙ Xⁿᵉ`**: for a nonzero exponent `e`, a
power series `g` satisfies `g (1 - Xᵉ) = 1` exactly when its coefficient is `1` at the multiples of
`e` and `0` elsewhere. -/
theorem mul_one_sub_monomial_eq_one_iff {e : σ →₀ ℕ} (he : e ≠ 0) {g : MvPowerSeries σ A} :
    g * (1 - monomial e 1) = 1 ↔
      ∀ u, coeff u g = if u ∈ AddSubmonoid.multiples e then 1 else 0 := by
  classical
  -- The geometric series `∑ₙ Xⁿᵉ`, given by its coefficients: a power series is the function
  -- sending an exponent to its coefficient (`MvPowerSeries.coeff_apply`).
  let geom : MvPowerSeries σ A := fun u => if u ∈ AddSubmonoid.multiples e then 1 else 0
  have hc (u : σ →₀ ℕ) : coeff u geom = if u ∈ AddSubmonoid.multiples e then 1 else 0 :=
    coeff_apply geom u
  have hgeom : geom * (1 - monomial e 1) = 1 := by
    ext u
    simp only [mul_sub, mul_one, map_sub, coeff_mul_monomial, coeff_one, hc]
    by_cases hu : u = 0
    · subst hu
      simp [he]
    -- A nonzero multiple of `e` is `e` plus a multiple of `e`.
    have key : u ∈ AddSubmonoid.multiples e ↔ e ≤ u ∧ u - e ∈ AddSubmonoid.multiples e := by
      simp only [AddSubmonoid.mem_multiples_iff]
      constructor
      · rintro ⟨n, rfl⟩
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by rintro rfl; simp at hu)
        exact ⟨by simp [succ_nsmul], n, by rw [succ_nsmul, add_tsub_cancel_right]⟩
      · rintro ⟨hle, n, hn⟩
        exact ⟨n + 1, by rw [succ_nsmul, hn, tsub_add_cancel_of_le hle]⟩
    by_cases hle : e ≤ u <;> simp [key, hle, hu]
  -- `1 - Xᵉ` is a unit, so its inverse is unique.
  rw [← Eq.congr_right hgeom, (IsUnit.of_mul_eq_one_right _ hgeom).mul_left_inj,
    MvPowerSeries.ext_iff]
  simp only [hc]

/-- The decompositions `t = ∑ₖ mₖ eₖ` match the families of multiples of the `eₖ` summing to `t`,
by `m ↦ (mₖ eₖ)ₖ`. -/
private theorem natCard_eq_card_filter_finsuppAntidiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq σ] {e : ι → σ →₀ ℕ} (he : ∀ k, e k ≠ 0) (t : σ →₀ ℕ) :
    Nat.card {m : ι → ℕ // ∑ k, m k • e k = t} =
      #{l ∈ univ.finsuppAntidiag t | ∀ k, l k ∈ AddSubmonoid.multiples (e k)} := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective
    (fun m => ⟨Finsupp.equivFunOnFinite.symm fun k => m.val k • e k,
      by simp [mem_finsuppAntidiag, m.property, AddSubmonoid.mem_multiples_iff]⟩)
    ⟨fun m m' h => ?_, fun l => ?_⟩
  · ext k
    have := congrArg (fun l : ι →₀ σ →₀ ℕ => l k) (congrArg Subtype.val h)
    obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp (he k)
    have hks := DFunLike.congr_fun this s
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.smul_apply, smul_eq_mul] at hks
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hs) hks
  · obtain ⟨l, hl⟩ := l
    simp only [mem_filter, mem_finsuppAntidiag, AddSubmonoid.mem_multiples_iff] at hl
    choose m hm using hl.2
    refine ⟨⟨m, ?_⟩, ?_⟩
    · rw [← hl.1.1]
      simp [hm]
    · ext k : 2
      simp [hm]

/-- **The inverse of a product of factors `1 - Xᵉ`**: for finitely many nonzero exponents `eₖ`, a
power series `g` satisfies `g ∏ₖ (1 - X^(eₖ)) = 1` exactly when its coefficient at `t` is the number
of families `(mₖ)` of natural numbers with `∑ₖ mₖ eₖ = t`. -/
theorem mul_prod_one_sub_monomial_eq_one_iff {ι : Type*} [Fintype ι] {e : ι → σ →₀ ℕ}
    (he : ∀ k, e k ≠ 0) {g : MvPowerSeries σ A} :
    g * ∏ k, (1 - monomial (e k) 1) = 1 ↔
      ∀ t, coeff t g = Nat.card {m : ι → ℕ // ∑ k, m k • e k = t} := by
  classical
  -- The product of the geometric series `∑ₙ Xⁿᵉₖ`, each given by its coefficients.
  let geom : ι → MvPowerSeries σ A := fun k u => if u ∈ AddSubmonoid.multiples (e k) then 1 else 0
  have hc (k : ι) (u : σ →₀ ℕ) :
      coeff u (geom k) = if u ∈ AddSubmonoid.multiples (e k) then 1 else 0 :=
    coeff_apply (geom k) u
  have hgeom : (∏ k, geom k) * ∏ k, (1 - monomial (e k) 1) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun k _ => (mul_one_sub_monomial_eq_one_iff (he k)).mpr (hc k)
  have hcoeff (t : σ →₀ ℕ) :
      coeff t (∏ k, geom k) = Nat.card {m : ι → ℕ // ∑ k, m k • e k = t} := by
    rw [coeff_prod]
    simp only [hc, prod_boole, mem_univ, forall_const, sum_boole]
    rw [natCard_eq_card_filter_finsuppAntidiag he]
  -- `∏ₖ (1 - X^(eₖ))` is a unit, so its inverse is unique.
  rw [← Eq.congr_right hgeom, (IsUnit.of_mul_eq_one_right _ hgeom).mul_left_inj,
    MvPowerSeries.ext_iff]
  simp only [hcoeff]

end GeometricSeries

end MvPowerSeries

namespace PowerSeries

/-- The one-variable form of `MvPowerSeries.map_invOfUnit`, expressed with
`PowerSeries.invOfUnit` and `PowerSeries.constantCoeff`. -/
theorem map_invOfUnit {F : Type*} [FunLike F (PowerSeries R) (PowerSeries S)]
    [MonoidHomClass F (PowerSeries R) (PowerSeries S)] (φ : F) {D : PowerSeries R}
    {u : Rˣ} {v : Sˣ} (hD : constantCoeff D = u) (hD' : constantCoeff (φ D) = v) :
    φ (invOfUnit D u) = invOfUnit (φ D) v :=
  MvPowerSeries.map_invOfUnit φ hD hD'

/-- For a unit `u : R⟦X⟧ˣ`, its inverse in `R⟦X⟧` is `invOfUnit` with respect to the unit
constant coefficient. -/
theorem val_inv_eq_invOfUnit (u : R⟦X⟧ˣ) :
    (↑u⁻¹ : R⟦X⟧) = invOfUnit (u : R⟦X⟧) (Units.map (constantCoeff (R := R)).toMonoidHom u) :=
  MvPowerSeries.val_inv_eq_invOfUnit u

/-- Applying a coefficient ring homomorphism to `PowerSeries.inv.aux` is `PowerSeries.inv.aux` of
the image. -/
@[simp]
theorem map_inv_aux (f : R →+* S) (a : R) (φ : R⟦X⟧) :
    map f (PowerSeries.inv.aux a φ) = PowerSeries.inv.aux (f a) (map f φ) :=
  MvPowerSeries.map_inv_aux f a φ

/-- Applying a coefficient ring homomorphism to `PowerSeries.invOfUnit` is `PowerSeries.invOfUnit`
of the image with the mapped unit. -/
@[simp]
theorem map_invOfUnit_ringHom (f : R →+* S) (φ : R⟦X⟧) (u : Rˣ) :
    map f (invOfUnit φ u) = invOfUnit (map f φ) (Units.map f u) :=
  MvPowerSeries.map_invOfUnit_ringHom f φ u

/-- Over fields, a coefficient ring homomorphism commutes with the totalized inverse `φ⁻¹` of a
power series. -/
@[simp]
protected theorem map_inv {k l : Type*} [Field k] [Field l] (f : k →+* l) (φ : k⟦X⟧) :
    map f φ⁻¹ = (map f φ)⁻¹ :=
  MvPowerSeries.map_inv f φ

/-- Inverting twice with `invOfUnit` returns the original power series: when
`constantCoeff φ = u`, the `invOfUnit` of `invOfUnit φ u` with respect to `u⁻¹` is `φ`. -/
theorem invOfUnit_invOfUnit {φ : R⟦X⟧} {u : Rˣ} (h : constantCoeff φ = u) :
    invOfUnit (invOfUnit φ u) u⁻¹ = φ :=
  MvPowerSeries.invOfUnit_invOfUnit h

end PowerSeries
