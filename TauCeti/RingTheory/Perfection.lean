/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfection

/-!
# Coordinates of the perfection of a monoid

For a commutative monoid `M`, Mathlib's `Perfection M p` is the monoid of compatible systems
`(xₙ)ₙ` with `xₙ₊₁ ^ p = xₙ`. If every element of `M` has a `p`-th root, every element of `M`
starts such a system, and more generally every coordinate map `Perfection M p → M` is surjective.
Mathlib proves this for rings of characteristic `p` with surjective Frobenius
(`Perfection.coeff_surjective`); the statement here needs no ring structure, and applies for
instance to the multiplicative monoid of an algebraically closed field of any characteristic.
Each coordinate map also detects units: a compatible system is invertible as soon as one of its
terms is, since the inverses of its terms are again compatible.

## Main definitions

* `TauCeti.HasCompatibleRoots`: an element starts a compatible system of `p`-power roots.
* `PreTilt.equivPerfection`: the ring isomorphism `PreTilt O p ≃+* Perfection (ModP O p) p`.
* `Perfection.powIndexEquiv`: resampling at multiples of a positive index identifies compatible
  `p`-power systems with compatible `p^f`-power systems.

## Main results

* `Perfection.ext_coeffMonoidHom_mul`: for positive `f`, the coordinates at the multiples of `f`
  determine an element.
* `Perfection.coeffMonoidHom_surjective`: if `x ↦ x ^ p` is surjective on `M`, so is every
  coordinate map `Perfection.coeffMonoidHom M p n`.
* `Perfection.coeffMonoidHom_eq_coeffMonoidHom_zero_of_isIdempotentElem`: all coordinates of an
  idempotent of `Perfection M p` agree.
* `Perfection.isLocalHom_coeffMonoidHom`, `Perfection.isLocalHom_coeff`,
  `PreTilt.isLocalHom_coeff`: an element of a perfection, or of a tilt, is a unit as soon as one
  of its coordinates is.
* `Perfection.coeff_lift_apply`: the coordinates of `Perfection.lift p k R φ x` are the values of
  `φ` at the `p ^ n`-th roots of `x`.
* `Perfection.coeff_eq_zero_iff`: in the perfection of a reduced ring of characteristic `p`, an
  element vanishes as soon as one of its coordinates does.
* `ModP.mk_bijective`: if `p = 0` in `O`, reduction `O → O ⧸ p` is bijective.
* `ModP.isReduced`: in characteristic `p`, `O ⧸ p` is reduced when `O` is.
* `PreTilt.ext`, `PreTilt.coeff_equivPerfection`, `PreTilt.coeff_equivPerfection_symm`: coordinate
  extensionality and coordinate formulas for `PreTilt.equivPerfection`.
* `PreTilt.coeff_eq_zero_iff`: in `PreTilt O p`, each coordinate detects zero when `O ⧸ p` is
  reduced.
* `PreTilt.coeff_injective`: when `O ⧸ p` is reduced, every coordinate of `PreTilt O p` is
  injective.
* `PreTilt.coeff_eq_coeff_zero_of_isIdempotentElem`: all coordinates of an idempotent of
  `PreTilt O p` agree.
* `TauCeti.map_pow_of_succ_pow_eq`: monoid homomorphisms preserve compatible root sequences.
* `TauCeti.pow_pow_of_succ_pow_eq`: in a compatible root sequence, `t (j + k)` is a `p ^ k`-th
  root of `t j`.
* `TauCeti.dvd_of_compatible_roots`: in a compatible root sequence, later roots divide earlier ones.
-/

public section

namespace Perfection

variable {M : Type*} [CommMonoid M] {p : ℕ}

/-- Restrict a compatible system of `p`-power roots to every `f`-th coordinate. For positive `f`,
the omitted coordinates are recovered by taking powers of later coordinates. -/
def powIndexEquiv {f : ℕ} (hf : f ≠ 0) : Perfection M p ≃* Perfection M (p ^ f) := by
  have hidx (n : ℕ) : n * f = n + n * (f - 1) := by
    calc
      n * f = n * (1 + (f - 1)) := by rw [Nat.add_sub_cancel' (Nat.pos_of_ne_zero hf)]
      _ = n + n * (f - 1) := by rw [Nat.mul_add, mul_one]
  exact
    { toFun := fun x ↦ ⟨fun n ↦ coeffMonoidHom M p (n * f) x, fun n ↦ by
        simp only [Nat.add_mul, one_mul, coeffMonoidHom_pow_p_pow']⟩
      invFun := fun y ↦ ⟨fun n ↦ coeffMonoidHom M (p ^ f) n y ^ p ^ (n * (f - 1)), fun n ↦ by
        have h : (n + 1) * (f - 1) + 1 = f + n * (f - 1) := by
          have hf' : f - 1 + 1 = f := Nat.sub_add_cancel (Nat.pos_of_ne_zero hf)
          rw [Nat.add_mul, one_mul, add_assoc, hf', add_comm]
        calc
          (coeffMonoidHom M (p ^ f) (n + 1) y ^ p ^ ((n + 1) * (f - 1))) ^ p =
              coeffMonoidHom M (p ^ f) (n + 1) y ^ p ^ (f + n * (f - 1)) := by
            rw [← pow_mul, ← pow_succ, h]
          _ = (coeffMonoidHom M (p ^ f) (n + 1) y ^ p ^ f) ^ p ^ (n * (f - 1)) := by
            rw [← pow_mul, ← pow_add]
          _ = _ := by rw [coeffMonoidHom_pow_p']⟩
      left_inv := fun x ↦ extMonoid fun n ↦ by
        simp only [coeffMonoidHom_mk, hidx, coeffMonoidHom_pow_p_pow']
      right_inv := fun y ↦ extMonoid fun n ↦ by
        have hexp : (n * f) * (f - 1) = f * (n * (f - 1)) := by ac_rfl
        simp only [coeffMonoidHom_mk]
        rw [hexp, pow_mul p f, hidx n, coeffMonoidHom_pow_p_pow']
      map_mul' := fun x y ↦ extMonoid fun n ↦ map_mul (coeffMonoidHom M p (n * f)) x y }

@[simp]
theorem coeffMonoidHom_powIndexEquiv {f : ℕ} (hf : f ≠ 0) (x : Perfection M p) (n : ℕ) :
    coeffMonoidHom M (p ^ f) n (powIndexEquiv hf x) = coeffMonoidHom M p (n * f) x :=
  (rfl)

/-- The inverse resampling map recovers each coordinate as a power of a retained coordinate. -/
@[simp]
theorem coeffMonoidHom_powIndexEquiv_symm {f : ℕ} (hf : f ≠ 0)
    (x : Perfection M (p ^ f)) (n : ℕ) :
    coeffMonoidHom M p n ((powIndexEquiv hf).symm x) =
      coeffMonoidHom M (p ^ f) n x ^ p ^ (n * (f - 1)) :=
  (rfl)

-- This has high priority so that `simp` tries it before `coeffMonoidHom_powIndexEquiv_symm`, which
-- gives a power of the coordinate of index `n * f`.
/-- At the multiples of `f`, the inverse resampling map returns the given coordinates. -/
@[simp high]
theorem coeffMonoidHom_mul_powIndexEquiv_symm {f : ℕ} (hf : f ≠ 0)
    (x : Perfection M (p ^ f)) (n : ℕ) :
    coeffMonoidHom M p (n * f) ((powIndexEquiv hf).symm x) = coeffMonoidHom M (p ^ f) n x := by
  rw [← coeffMonoidHom_powIndexEquiv hf, MulEquiv.apply_symm_apply]

/-- Over a semiring of characteristic `p`, the inverse resampling map returns the given coordinates
at the multiples of `f`. -/
@[simp]
theorem coeff_mul_powIndexEquiv_symm {R : Type*} [CommSemiring R] [Fact p.Prime] [CharP R p]
    {f : ℕ} (hf : f ≠ 0) (x : Perfection R (p ^ f)) (n : ℕ) :
    coeff R p (n * f) ((powIndexEquiv hf).symm x) = coeffMonoidHom R (p ^ f) n x := by
  rw [← coeffMonoidHom_eq_coeff, coeffMonoidHom_mul_powIndexEquiv_symm]

/-- For positive `f`, an element of the perfection is determined by its coordinates at the
multiples of `f`. -/
theorem ext_coeffMonoidHom_mul {f : ℕ} (hf : f ≠ 0) {x y : Perfection M p}
    (h : ∀ n, coeffMonoidHom M p (n * f) x = coeffMonoidHom M p (n * f) y) : x = y :=
  (powIndexEquiv hf).injective <| extMonoid fun n ↦ by
    simpa only [coeffMonoidHom_powIndexEquiv] using h n

/-- **If every element of `M` has a `p`-th root, every coordinate of `Perfection M p` is
surjective.** -/
theorem coeffMonoidHom_surjective (h : Function.Surjective fun x : M ↦ x ^ p) (n : ℕ) :
    Function.Surjective (coeffMonoidHom M p n) := by
  intro x
  -- iterating a choice of `p`-th roots starting at `x` gives a compatible system `f` with zeroth
  -- term `x`, and raising `f` to the `p ^ n`-th power moves `x` to the `n`-th term
  choose r hr using h
  let f : Perfection M p := ⟨fun k ↦ r^[k] x, fun k ↦ by
    simp only [Function.iterate_succ_apply', hr]⟩
  refine ⟨f ^ p ^ n, ?_⟩
  have hf := coeffMonoidHom_pow_p_pow f 0 n
  rw [zero_add] at hf
  exact hf.trans (coeffMonoidHom_mk _ _ 0)

/-- **The coordinates of an idempotent of a perfection are all equal.** Every coordinate of an
idempotent `e` of `Perfection M p` equals its zeroth coordinate. -/
theorem coeffMonoidHom_eq_coeffMonoidHom_zero_of_isIdempotentElem {e : Perfection M p}
    (he : IsIdempotentElem e) (n : ℕ) : coeffMonoidHom M p n e = coeffMonoidHom M p 0 e := by
  -- each coordinate is an idempotent, hence its own `p`-th power, and `eₙ₊₁ ^ p = eₙ`
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih, ← coeffMonoidHom_pow_p' e n]
    rcases eq_or_ne p 0 with rfl | hp
    · -- for `p = 0` every coordinate is `x ^ 0 = 1`
      rw [pow_zero, ← coeffMonoidHom_pow_p' e (n + 1), pow_zero]
    · exact ((he.map (coeffMonoidHom M p (n + 1))).pow_eq hp).symm

/-- **An element of the perfection is a unit as soon as one of its coordinates is.** Every
coordinate of `x` is a `p`-power root of its zeroth coordinate, hence a unit, and the inverses of
the coordinates form a compatible system, which is the inverse of `x`. -/
instance isLocalHom_coeffMonoidHom (n : ℕ) : IsLocalHom (coeffMonoidHom M p n) := by
  refine ⟨fun x hx ↦ ?_⟩
  have h0 : IsUnit (coeffMonoidHom M p 0 x) := by
    rw [← coeffMonoidHom_pow_p_pow_self x n]
    exact hx.pow _
  have hu (m : ℕ) : IsUnit (coeffMonoidHom M p m x) := by
    rcases eq_or_ne p 0 with rfl | hp
    · -- for `p = 0` every coordinate is a `0`-th power, hence `1`
      rw [← coeffMonoidHom_pow_p' x m, pow_zero]
      exact isUnit_one
    · rw [← coeffMonoidHom_pow_p_pow_self x m] at h0
      exact (isUnit_pow_iff (pow_ne_zero m hp)).mp h0
  let u (m : ℕ) : Mˣ := (hu m).unit
  have hpow (m : ℕ) : u (m + 1) ^ p = u m := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, u, IsUnit.unit_spec] using coeffMonoidHom_pow_p' x m
  let y : Perfection M p := ⟨fun m ↦ ↑((u m)⁻¹), fun m ↦ by
    rw [← Units.val_pow_eq_pow_val, inv_pow, hpow]⟩
  refine isUnit_iff_exists_inv.mpr ⟨y, extMonoid fun m ↦ ?_⟩
  rw [map_mul, coeffMonoidHom_mk, map_one]
  exact (hu m).mul_val_inv

/-- The `n`-th coordinate of `Perfection.lift p k R φ x` is `φ` applied to the `p ^ n`-th root of
`x` in the perfect ring `k`. -/
theorem coeff_lift_apply [Fact p.Prime] {k R : Type*} [CommSemiring k] [CharP k p]
    [PerfectRing k p] [CommSemiring R] [CharP R p] (φ : k →+* R) (n : ℕ) (x : k) :
    coeff R p n (lift p k R φ x) = φ ((iterateFrobeniusEquiv k p n).symm x) := by
  rw [iterateFrobeniusEquiv_symm, RingAut.coe_pow]
  rfl

section Reduced

variable {R : Type*} [CommSemiring R] [Fact p.Prime] [CharP R p] [IsReduced R]

/-- **In the perfection of a reduced ring, each coordinate detects zero.** For `f` in the
perfection of a reduced ring of characteristic `p`, `coeff n f = 0` if and only if `f = 0`. -/
@[simp]
theorem coeff_eq_zero_iff (n : ℕ) {f : Perfection R p} : coeff R p n f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ map_zero _⟩
  have hlater (m : ℕ) : coeff R p (n + m) f = 0 := by
    induction m with
    | zero => exact h
    | succ m ih => exact IsNilpotent.eq_zero ⟨p, by rw [← add_assoc, coeff_pow_p', ih]⟩
  ext k
  rw [map_zero]
  exact not_not.mp fun hk ↦ coeff_ne_zero_of_le hk (Nat.le_add_left k n) (hlater k)

end Reduced

/-- **An element of the perfection of a ring is a unit as soon as one of its coordinates is.** -/
instance isLocalHom_coeff {R : Type*} [CommSemiring R] [Fact p.Prime] [CharP R p] (n : ℕ) :
    IsLocalHom (coeff R p n) :=
  ⟨fun x hx ↦ isUnit_of_map_unit (coeffMonoidHom R p n) x hx⟩

end Perfection

namespace ModP

variable {O : Type*} [CommRing O] {p : ℕ}

/-- **If `p = 0` in `O`, reduction modulo `p` is bijective**, since then `O ⧸ p = O ⧸ ⊥`. This
applies for instance in characteristic `p`, through `CharP.cast_eq_zero`. -/
theorem mk_bijective (hp : (p : O) = 0) :
    Function.Bijective (Ideal.Quotient.mk (Ideal.span {(p : O)})) :=
  (Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr (by simp [hp])

/-- **In characteristic `p`, `O ⧸ p` is reduced when `O` is**, since reduction modulo `p` is an
isomorphism `O ≃+* O ⧸ p`. -/
instance isReduced [CharP O p] [IsReduced O] : IsReduced (ModP O p) :=
  isReduced_of_injective
    (RingEquiv.ofBijective _ (mk_bijective (CharP.cast_eq_zero O p))).symm
    (RingEquiv.injective _)

/-- Modulo `p`, the `p`-th power of `∑ bᵢ (e - 1)ⁱ` with natural `bᵢ` is `∑ bᵢ (e ^ p - 1)ⁱ`. -/
theorem mk_sum_sub_one_pow_pow (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)] (e : O)
    (d : ℕ) (b : ℕ → ℕ) :
    (Ideal.Quotient.mk _ (∑ i ∈ Finset.range d, (b i : O) * (e - 1) ^ i) : ModP O p) ^ p
      = Ideal.Quotient.mk _ (∑ i ∈ Finset.range d, (b i : O) * (e ^ p - 1) ^ i) := by
  rw [← frobenius_def]
  simp only [map_sum, map_mul, map_pow, map_natCast, map_sub, map_one]
  simp only [frobenius_def]

end ModP

namespace PreTilt

variable {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]

/-- Two elements of `PreTilt O p` are equal if all of their `ModP O p` coordinates agree. -/
@[ext]
theorem ext {f g : PreTilt O p} (h : ∀ n, coeff n f = coeff n g) : f = g :=
  Perfection.ext h

/-- The ring isomorphism `PreTilt O p ≃+* Perfection (ModP O p) p`. -/
def equivPerfection : PreTilt O p ≃+* Perfection (ModP O p) p :=
  RingEquiv.refl (Perfection (ModP O p) p)

/-- `PreTilt.equivPerfection` preserves coordinates in `ModP O p`. -/
@[simp]
theorem coeff_equivPerfection (x : PreTilt O p) (n : ℕ) :
    Perfection.coeff (ModP O p) p n (equivPerfection x) = coeff n x := by
  rw [equivPerfection, coeff_def]
  rfl

/-- `PreTilt.equivPerfection.symm` preserves coordinates in `ModP O p`. -/
@[simp]
theorem coeff_equivPerfection_symm (x : Perfection (ModP O p) p) (n : ℕ) :
    coeff n (equivPerfection.symm x) = Perfection.coeff (ModP O p) p n x := by
  rw [equivPerfection, coeff_def]
  rfl

/-- **If `O ⧸ p` is reduced, each coordinate of the tilt detects zero.** For `f` in
`PreTilt O p`, `coeff n f = 0` if and only if `f = 0`. -/
@[simp]
theorem coeff_eq_zero_iff [IsReduced (ModP O p)] (n : ℕ) {f : PreTilt O p} :
    coeff n f = 0 ↔ f = 0 :=
  -- `PreTilt O p` is by definition `Perfection (ModP O p) p`, with `coeff` its coordinate maps
  Perfection.coeff_eq_zero_iff (R := ModP O p) n

/-- **If `O ⧸ p` is reduced, the coordinates of the tilt are injective.** Every coordinate map
`PreTilt O p → O ⧸ p` is injective; this applies for instance to a reduced ring `O` of
characteristic `p`, through `ModP.isReduced`. -/
theorem coeff_injective [IsReduced (ModP O p)] (n : ℕ) :
    Function.Injective (coeff (O := O) (p := p) n) :=
  (injective_iff_map_eq_zero _).mpr fun _ ↦ (coeff_eq_zero_iff n).mp

/-- **The coordinates of an idempotent of the tilt are all equal.** Every coordinate of an
idempotent `e` of `PreTilt O p` equals its zeroth coordinate. -/
theorem coeff_eq_coeff_zero_of_isIdempotentElem {e : PreTilt O p} (he : IsIdempotentElem e)
    (n : ℕ) : coeff n e = coeff 0 e :=
  -- `PreTilt O p` is by definition `Perfection (ModP O p) p`, with `coeff` its coordinate maps
  Perfection.coeffMonoidHom_eq_coeffMonoidHom_zero_of_isIdempotentElem (M := ModP O p) he n

/-- **An element of the tilt is a unit as soon as one of its coordinates in `O ⧸ p` is.** -/
instance isLocalHom_coeff (n : ℕ) : IsLocalHom (coeff (O := O) (p := p) n) :=
  ⟨fun x hx ↦ (isUnit_map_iff equivPerfection x).mp <|
    isUnit_of_map_unit (Perfection.coeff (ModP O p) p n) _ (by rwa [coeff_equivPerfection])⟩

end PreTilt

namespace TauCeti

/-- A monoid homomorphism sends a compatible system of `p`-power roots to a compatible system of
`p`-power roots. -/
theorem map_pow_of_succ_pow_eq {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) {p : ℕ} {t : ℕ → M} (ht : ∀ k, t (k + 1) ^ p = t k) (k : ℕ) :
    f (t (k + 1)) ^ p = f (t k) := by
  rw [← map_pow, ht]

section Roots

open Perfection

variable {M N : Type*} {p : ℕ} {x : M}

/-- An element admits compatible `p`-power roots when it starts a sequence
`x₀, x₁, …` with `xₙ₊₁ ^ p = xₙ`. -/
def HasCompatibleRoots [Pow M ℕ] (p : ℕ) (x : M) : Prop :=
  ∃ t : Perfection M p, t.val 0 = x

theorem hasCompatibleRoots_def [CommMonoid M] :
    HasCompatibleRoots p x ↔ ∃ t : Perfection M p, coeffMonoidHom M p 0 t = x := Iff.rfl

theorem hasCompatibleRoots_iff [Pow M ℕ] :
    HasCompatibleRoots p x ↔ ∃ t : ℕ → M, t 0 = x ∧ ∀ n, t (n + 1) ^ p = t n := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.val, rfl, t.property⟩
  · rintro ⟨t, rfl, ht⟩
    exact ⟨⟨t, ht⟩, rfl⟩

/-- A homomorphism carries a compatible system of roots to one in the target. -/
theorem HasCompatibleRoots.map [Monoid M] [Monoid N] (hx : HasCompatibleRoots p x) (f : M →* N) :
    HasCompatibleRoots p (f x) := by
  obtain ⟨t, rfl, ht⟩ := hasCompatibleRoots_iff.mp hx
  exact hasCompatibleRoots_iff.mpr ⟨fun n ↦ f (t n), rfl, map_pow_of_succ_pow_eq f ht⟩

end Roots

/-- For compatible `p`-power roots `t (k + 1) ^ p = t k`, the root `t (j + k)` is a `p ^ k`-th
root of `t j`. -/
theorem pow_pow_of_succ_pow_eq {M : Type*} [Monoid M] {p : ℕ} {t : ℕ → M}
    (ht : ∀ k, t (k + 1) ^ p = t k) (j k : ℕ) : t (j + k) ^ p ^ k = t j := by
  induction k with
  | zero => simp
  | succ k ih => rw [← ih, ← add_assoc, ← ht (j + k), ← pow_mul, pow_succ']

/-- In a compatible root sequence, every later root divides every earlier root. -/
theorem dvd_of_compatible_roots {M : Type*} [Monoid M] {p : ℕ} {r : ℕ → M}
    (hr : ∀ n, r (n + 1) ^ p = r n) {m n : ℕ} (hmn : m ≤ n) : r n ∣ r m := by
  by_cases hp : p = 0
  · have hone (n : ℕ) : r n = 1 := by
      simpa only [hp, pow_zero] using (hr n).symm
    simp only [hone, dvd_refl]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [← pow_pow_of_succ_pow_eq hr m k]
  exact dvd_pow_self _ (pow_ne_zero k hp)

end TauCeti
