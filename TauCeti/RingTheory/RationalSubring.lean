/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.LinearCombination
public import TauCeti.Data.Nat.Cast.Prime
public import TauCeti.RingTheory.Ideal.ScalarTorsion
import TauCeti.Algebra.Regular.NatCast

/-!
# Rational elements of a commutative ring

Let `R` be a commutative ring and `S` the set of primes invertible in `R`. The subring
`ℤ[S⁻¹]` of `ℚ` consists of the rationals whose denominator is a product of primes in `S`, that
is, whose denominator is invertible in `R` (`TauCeti.unitDenSubring R`). It admits exactly one ring
homomorphism to `R` (`TauCeti.unitDenSubringHom R`), sending `q` to `q.num / q.den`, and an
element of `R` is *rational* when it lies in its image (`TauCeti.rationalSubring R`). Concretely,
`x` is rational when `n * x = m` for some integer `m` and some natural number `n` invertible in `R`.

Rational elements form a subring which is closed under taking inverses and preserved by ring
homomorphisms. In an additively torsion-free ring a nonzero rational element is a nonzerodivisor,
so rationality of a product with such a factor is equivalent to rationality of the other factor.
In the torsion-free quotient, an element is rational exactly when some nonzero integer multiple
of a representative lies in the image of the integer cast. In characteristic zero, `ℤ[S⁻¹]`
embeds into the ring.

In the theory of higher semiadditive categories, the cardinality of a `π`-finite space is an
element of the endomorphism ring `R` of the unit; the bootstrap criterion for higher
semiadditivity asks that certain such cardinalities become nonzero rational elements of the
torsion-free quotient `R ⧸ TauCeti.scalarTorsionIdeal ℤ R` (Carmeli, Schlank and Yanovski,
*Ambidexterity in chromatic homotopy theory*, Definitions 4.1.8 and 4.1.14 and Theorem 4.3.10).

## Main declarations

* `TauCeti.unitDenSubring R`: the subring `ℤ[S⁻¹]` of `ℚ`, with
  `TauCeti.mem_unitDenSubring_iff_forall_prime` describing it through the primes invertible in `R`.
* `TauCeti.unitDenSubringHom R`: the ring homomorphism `ℤ[S⁻¹] →+* R`, unique since there is at
  most one ring homomorphism from `ℤ[S⁻¹]` to any ring.
* `AddMonoidHom.map_eq_unitDenSubringHom_mul`: an additive map `ℤ[S⁻¹] →+ R` is multiplication
  by its value at `1`.
* `TauCeti.isUnit_unitDenSubringHom_iff`: if every prime other than `p` is invertible in a nonzero
  ring `R` but `p` is not, the image of `t ∈ ℤ[S⁻¹]` is a unit exactly when `t ≠ 0` and
  `v_p(t) = 0`; `TauCeti.isUnit_unitDenSubringHom_of_isUnit_natCast` treats invertible `p`.
* `TauCeti.rationalSubring R`: the rational elements of `R`, characterized by
  `TauCeti.mem_rationalSubring_iff`.
* `TauCeti.rationalSubring_le_iff` says that a subring contains all rational elements exactly
  when every integer invertible in `R` is invertible in the subring.
* `TauCeti.ringInverse_mem_rationalSubring`: the inverse of a rational unit is rational.
* `TauCeti.map_rationalSubring_le`: ring homomorphisms preserve rational elements.
* `TauCeti.mem_nonZeroDivisors_of_mem_rationalSubring`: nonzero rational elements of a
  torsion-free ring are nonzerodivisors.
* `TauCeti.mem_rationalSubring_iff_exists_isRegular_intCast_mul` characterizes rational elements
  by equations `b * x = a` with integers `a` and `b` and a regular image of `b` in `R`.
* `TauCeti.mem_rationalSubring_iff_exists_intCast_mul` allows any nonzero integer denominator
  when `R` is additively torsion-free.
* `TauCeti.mul_mem_rationalSubring_iff_of_isRegular` allows cancellation of a regular rational
  factor when testing rationality. In an additively torsion-free ring,
  `TauCeti.mul_mem_rationalSubring_iff` allows any nonzero rational factor.
* `TauCeti.mk_mem_rationalSubring_iff_exists_intCast_mul` characterizes rationality modulo torsion
  by an equation `b * x = a` in `R` with integers `a` and `b` and `b ≠ 0`.
* `TauCeti.unitDenSubringHom_injective`: in characteristic zero, `ℤ[S⁻¹]` embeds into `R`.
* `TauCeti.rationalSubring_eq_range_ratCastHom`: in a field of characteristic zero, the rational
  elements are the image of `ℚ`.
-/

public section

namespace TauCeti

section Semiring

variable (R : Type*) [Semiring R]

/-- The subring `ℤ[S⁻¹]` of `ℚ`, where `S` is the set of primes invertible in `R`: the rationals
whose denominator is invertible in `R` (see `TauCeti.mem_unitDenSubring_iff_forall_prime`). -/
def unitDenSubring : Subring ℚ where
  carrier := {q | IsUnit (q.den : R)}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {q r} hq hr :=
    IsUnit.natCast_of_dvd (by rw [Nat.cast_mul]; exact hq.mul hr) (Rat.add_den_dvd q r)
  mul_mem' {q r} hq hr :=
    IsUnit.natCast_of_dvd (by rw [Nat.cast_mul]; exact hq.mul hr) (Rat.mul_den_dvd q r)
  neg_mem' {q} hq := by simpa using hq

variable {R}

@[simp]
theorem mem_unitDenSubring_iff {q : ℚ} : q ∈ unitDenSubring R ↔ IsUnit (q.den : R) :=
  Iff.rfl

/-- A rational number lies in `ℤ[S⁻¹]` exactly when every prime dividing its denominator is
invertible in `R`. -/
theorem mem_unitDenSubring_iff_forall_prime {q : ℚ} :
    q ∈ unitDenSubring R ↔ ∀ p : ℕ, p.Prime → p ∣ q.den → IsUnit (p : R) :=
  isUnit_natCast_iff_forall_prime_dvd q.den_ne_zero

/-- A quotient of an integer by a natural number invertible in `R` lies in `ℤ[S⁻¹]`. -/
theorem intCast_div_natCast_mem_unitDenSubring {n : ℕ} (hn : IsUnit (n : R)) (m : ℤ) :
    (m / n : ℚ) ∈ unitDenSubring R := by
  refine hn.natCast_of_dvd (Int.natCast_dvd_natCast.mp ?_)
  simpa [Rat.divInt_eq_div] using Rat.den_dvd m n

/-- A ring homomorphism `R →+* A` can only enlarge the set of invertible primes, so
`ℤ[S⁻¹]` grows along it. -/
theorem unitDenSubring_le_of_ringHom {A : Type*} [Semiring A] (f : R →+* A) :
    unitDenSubring R ≤ unitDenSubring A := fun _ hq ↦ by
  simpa using (mem_unitDenSubring_iff.mp hq).map f

/-- If `p` is not invertible in `R`, then `p` does not divide the denominator of any `t ∈ ℤ[S⁻¹]`,
so the `p`-adic valuation of `t` is that of its numerator. -/
theorem padicValRat_eq_padicValInt_num_of_not_isUnit {p : ℕ} (hpR : ¬ IsUnit (p : R))
    (t : unitDenSubring R) : padicValRat p t = padicValInt p (t : ℚ).num := by
  have hpden : ¬ p ∣ (t : ℚ).den := fun h ↦
    hpR ((mem_unitDenSubring_iff.mp t.property).natCast_of_dvd h)
  rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd hpden, Nat.cast_zero, sub_zero]

/-- The denominator of `q ∈ ℤ[S⁻¹]` is a unit of `ℤ[S⁻¹]`, with inverse `1 / q.den`. -/
private theorem isUnit_den_unitDenSubring (q : unitDenSubring R) :
    IsUnit ((q : ℚ).den : unitDenSubring R) := by
  have hinv : ((q : ℚ).den : ℚ)⁻¹ ∈ unitDenSubring R :=
    mem_unitDenSubring_iff.mpr
      (by simpa [Rat.inv_natCast_den] using mem_unitDenSubring_iff.mp q.property)
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (by simp))

/-- There is at most one ring homomorphism from `ℤ[S⁻¹]` to any ring: every denominator is
invertible in `ℤ[S⁻¹]`. In particular `TauCeti.unitDenSubringHom R` is the only ring homomorphism
`ℤ[S⁻¹] →+* R`. -/
instance {A : Type*} [Ring A] : Subsingleton (unitDenSubring R →+* A) where
  allEq f g := by
    ext q
    -- `f` and `g` agree on `q.den * q = q.num`, and `q.den` is a unit, so they agree on `q`.
    have hnum : ((q : ℚ).den : unitDenSubring R) * q = (q : ℚ).num :=
      Subtype.ext (by simp [mul_comm, Rat.mul_den_eq_num])
    have hfg : f ((q : ℚ).den * q) = g ((q : ℚ).den * q) := by rw [hnum]; simp
    refine ((isUnit_den_unitDenSubring q).map f).mul_left_cancel ?_
    simpa using hfg

end Semiring

variable {R : Type*} [CommRing R]

/-- The underlying function of `TauCeti.unitDenSubringHom`: `q ↦ q.num / q.den`. -/
private noncomputable def unitDenSubringHomAux (q : unitDenSubring R) : R :=
  ↑(mem_unitDenSubring_iff.mp q.property).unit⁻¹ * (q : ℚ).num

private theorem den_mul_unitDenSubringHomAux (q : unitDenSubring R) :
    ((q : ℚ).den : R) * unitDenSubringHomAux q = (q : ℚ).num := by
  rw [unitDenSubringHomAux, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

/-- If `q * n = m` with `n` invertible in `R`, then the image of `q` is the unique `x` with
`n * x = m`. -/
private theorem unitDenSubringHomAux_eq {q : unitDenSubring R} {n : ℕ} (hn : IsUnit (n : R))
    {m : ℤ} (h : (q : ℚ) * n = m) {x : R} (hx : (n : R) * x = m) :
    unitDenSubringHomAux q = x := by
  -- Clearing denominators in `q * n = m` gives `q.num * n = m * q.den`.
  have hnum : ((q : ℚ).num : R) * n = m * (q : ℚ).den := by
    have := congrArg (· * ((q : ℚ).den : ℚ)) h
    simp only [mul_right_comm _ (n : ℚ), Rat.mul_den_eq_num] at this
    have hZ : (q : ℚ).num * n = m * (q : ℚ).den := by exact_mod_cast this
    exact_mod_cast congrArg (Int.cast : ℤ → R) hZ
  refine ((mem_unitDenSubring_iff.mp q.property).mul hn).mul_left_cancel ?_
  linear_combination (n : R) * den_mul_unitDenSubringHomAux q - ((q : ℚ).den : R) * hx + hnum

private theorem isUnit_natCast_den_mul_den (q r : unitDenSubring R) :
    IsUnit ((((q : ℚ).den * (r : ℚ).den : ℕ)) : R) := by
  rw [Nat.cast_mul]
  exact (mem_unitDenSubring_iff.mp q.property).mul (mem_unitDenSubring_iff.mp r.property)

variable (R) in
/-- The ring homomorphism `ℤ[S⁻¹] →+* R`, sending `q` to `q.num / q.den`. It is the only ring
homomorphism `ℤ[S⁻¹] →+* R`, as `Subsingleton (unitDenSubring R →+* R)`. -/
noncomputable def unitDenSubringHom : unitDenSubring R →+* R where
  toFun := unitDenSubringHomAux
  map_one' := unitDenSubringHomAux_eq (n := 1) (m := 1) (by simp) (by simp) (by simp)
  map_mul' q r := by
    have hq := Rat.mul_den_eq_num (q : ℚ)
    have hr := Rat.mul_den_eq_num (r : ℚ)
    refine unitDenSubringHomAux_eq (n := (q : ℚ).den * (r : ℚ).den)
      (m := (q : ℚ).num * (r : ℚ).num) (isUnit_natCast_den_mul_den q r)
      (by push_cast; linear_combination ((r : ℚ) * (r : ℚ).den) * hq + (q : ℚ).num * hr) ?_
    push_cast
    linear_combination
      (((r : ℚ).den : R) * unitDenSubringHomAux r) * den_mul_unitDenSubringHomAux q
        + ((q : ℚ).num : R) * den_mul_unitDenSubringHomAux r
  map_zero' := unitDenSubringHomAux_eq (n := 1) (m := 0) (by simp) (by simp) (by simp)
  map_add' q r := by
    have hq := Rat.mul_den_eq_num (q : ℚ)
    have hr := Rat.mul_den_eq_num (r : ℚ)
    refine unitDenSubringHomAux_eq (n := (q : ℚ).den * (r : ℚ).den)
      (m := (q : ℚ).num * (r : ℚ).den + (r : ℚ).num * (q : ℚ).den)
      (isUnit_natCast_den_mul_den q r)
      (by push_cast; linear_combination ((r : ℚ).den : ℚ) * hq + ((q : ℚ).den : ℚ) * hr) ?_
    push_cast
    linear_combination ((r : ℚ).den : R) * den_mul_unitDenSubringHomAux q
      + ((q : ℚ).den : R) * den_mul_unitDenSubringHomAux r

/-- The image `x` of `q ∈ ℤ[S⁻¹]` in `R` satisfies `q.den * x = q.num`; it is the only such
element, by `TauCeti.unitDenSubringHom_eq`. -/
theorem den_mul_unitDenSubringHom (q : unitDenSubring R) :
    ((q : ℚ).den : R) * unitDenSubringHom R q = (q : ℚ).num :=
  den_mul_unitDenSubringHomAux q

/-- If `q * n = m` in `ℚ` with `n` invertible in `R`, then the image of `q ∈ ℤ[S⁻¹]` in `R` is
the unique `x` with `n * x = m`. -/
theorem unitDenSubringHom_eq {q : unitDenSubring R} {n : ℕ} (hn : IsUnit (n : R)) {m : ℤ}
    (h : (q : ℚ) * n = m) {x : R} (hx : (n : R) * x = m) : unitDenSubringHom R q = x :=
  unitDenSubringHomAux_eq hn h hx

/-- The homomorphisms `ℤ[S⁻¹] →+* R` commute with ring homomorphisms `R →+* A`. -/
theorem comp_unitDenSubringHom {A : Type*} [CommRing A] (f : R →+* A) :
    f.comp (unitDenSubringHom R) =
      (unitDenSubringHom A).comp (Subring.inclusion (unitDenSubring_le_of_ringHom f)) :=
  Subsingleton.elim _ _

/-- An additive map from `ℤ[S⁻¹]` to `R` is multiplication by its value at `1`, since every
denominator is invertible in `R`. -/
theorem _root_.AddMonoidHom.map_eq_unitDenSubringHom_mul (f : unitDenSubring R →+ R)
    (q : unitDenSubring R) : f q = unitDenSubringHom R q * f 1 := by
  refine (mem_unitDenSubring_iff.mp q.property).mul_left_cancel ?_
  -- Apply `f` to `q.den • q = q.num • 1` and compare with `q.den * q = q.num` in `R`.
  have hnum : (q : ℚ).den • q = (q : ℚ).num • (1 : unitDenSubring R) :=
    Subtype.ext (by simp [mul_comm, Rat.mul_den_eq_num])
  have hf := congrArg f hnum
  rw [map_nsmul, map_zsmul, nsmul_eq_mul, zsmul_eq_mul] at hf
  rw [hf, ← mul_assoc, den_mul_unitDenSubringHom]

section PLocal

variable {p : ℕ} (hR : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R))
include hR

/-- In a nonzero `p`-local ring in which `p` is not invertible, the image of a rational `t` is a
unit exactly when `t ≠ 0` and `v_p(t) = 0` (Carmeli, Schlank and Yanovski, *Ambidexterity in
chromatic homotopy theory*, Remark 4.1.12). -/
theorem isUnit_unitDenSubringHom_iff [Nontrivial R] (hpR : ¬ IsUnit (p : R))
    (t : unitDenSubring R) :
    IsUnit (unitDenSubringHom R t) ↔ (t : ℚ) ≠ 0 ∧ padicValRat p t = 0 := by
  have hden := mem_unitDenSubring_iff.mp t.property
  have hval := padicValRat_eq_padicValInt_num_of_not_isUnit hpR t
  have hmul := den_mul_unitDenSubringHom t
  constructor
  · intro hu
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have : t = 0 := Subtype.ext h0
      rw [this, _root_.map_zero] at hu
      exact not_isUnit_zero hu
    · -- If `p` divided the numerator, `p` would divide the unit `den * t` in `R`.
      rw [hval, Nat.cast_eq_zero, padicValInt.eq_zero_iff]
      refine Or.inr <| Or.inr fun hpnum ↦ hpR ?_
      obtain ⟨c, hc⟩ := hpnum
      have : IsUnit (((t : ℚ).num : ℤ) : R) := hmul ▸ hden.mul hu
      rw [hc, Int.cast_mul, Int.cast_natCast] at this
      exact isUnit_of_mul_isUnit_left this
  · rintro ⟨ht0, hv⟩
    have hnum0 : (t : ℚ).num ≠ 0 := Rat.num_ne_zero.mpr ht0
    have hnum : IsUnit (((t : ℚ).num : ℤ) : R) := by
      refine isUnit_intCast_of_dvd_imp hR hnum0 fun h ↦ ?_
      rw [hval, Nat.cast_eq_zero, padicValInt.eq_zero_iff] at hv
      -- `p ≠ 1`, since `1` is a unit.
      have hp1 : p ≠ 1 := by
        rintro rfl
        exact hpR (by simp)
      exact ((hv.resolve_left hp1).resolve_left hnum0 h).elim
    rw [← hmul] at hnum
    exact isUnit_of_mul_isUnit_right hnum

/-- In a `p`-local ring in which `p` is invertible, every nonzero rational element is a unit. -/
theorem isUnit_unitDenSubringHom_of_isUnit_natCast (hpR : IsUnit (p : R))
    {t : unitDenSubring R} (ht : (t : ℚ) ≠ 0) : IsUnit (unitDenSubringHom R t) := by
  have hnum : IsUnit (((t : ℚ).num : ℤ) : R) :=
    isUnit_intCast_of_dvd_imp hR (Rat.num_ne_zero.mpr ht) fun _ ↦ hpR
  rw [← den_mul_unitDenSubringHom] at hnum
  exact isUnit_of_mul_isUnit_right hnum

end PLocal

variable (R) in
/-- The *rational elements* of a commutative ring `R`: the image of the subring `ℤ[S⁻¹]` of `ℚ`,
where `S` is the set of primes invertible in `R`. Concretely, `x` is rational when `n * x = m` for
some integer `m` and some natural number `n` invertible in `R` (`TauCeti.mem_rationalSubring_iff`).
-/
noncomputable def rationalSubring : Subring R :=
  (unitDenSubringHom R).range

theorem mem_rationalSubring_iff_exists_unitDenSubringHom {x : R} :
    x ∈ rationalSubring R ↔ ∃ q : unitDenSubring R, unitDenSubringHom R q = x :=
  RingHom.mem_range

/-- An element `x` of `R` is rational exactly when `n * x = m` for some integer `m` and some natural
number `n` invertible in `R`. -/
theorem mem_rationalSubring_iff {x : R} :
    x ∈ rationalSubring R ↔ ∃ n : ℕ, IsUnit (n : R) ∧ ∃ m : ℤ, (n : R) * x = m := by
  rw [mem_rationalSubring_iff_exists_unitDenSubringHom]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨(q : ℚ).den, q.property, (q : ℚ).num, den_mul_unitDenSubringHom q⟩
  · rintro ⟨n, hn, m, hx⟩
    nontriviality R
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hn.neZero_natCast).out
    exact ⟨⟨m / n, intCast_div_natCast_mem_unitDenSubring hn m⟩,
      unitDenSubringHom_eq hn (by simp [div_mul_cancel₀ _ hn0]) hx⟩

/-- An element `x` of `R` is rational exactly when `n * x = m` for integers `n` and `m` with `n`
invertible in `R`. -/
theorem mem_rationalSubring_iff_exists_intCast {x : R} :
    x ∈ rationalSubring R ↔ ∃ n : ℤ, IsUnit (n : R) ∧ ∃ m : ℤ, (n : R) * x = m := by
  rw [mem_rationalSubring_iff]
  refine ⟨fun ⟨n, hn, m, hx⟩ ↦ ⟨n, by exact_mod_cast hn, m, by exact_mod_cast hx⟩, ?_⟩
  rintro ⟨n, hn, m, hx⟩
  -- Replace `n` by its absolute value, changing the sign of `m` if `n` is negative.
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact ⟨k, by simpa using hn, m, by simpa using hx⟩
  · refine ⟨k, by simpa using hn, -m, ?_⟩
    push_cast at hx ⊢
    linear_combination -hx

/-- The inverse of a rational unit is rational. Since `Ring.inverse x = 0` when `x` is not a unit,
`Ring.inverse` preserves rational elements. -/
theorem ringInverse_mem_rationalSubring {x : R} (hx : x ∈ rationalSubring R) :
    Ring.inverse x ∈ rationalSubring R := by
  by_cases hu : IsUnit x
  · obtain ⟨n, hn, m, hnx⟩ := mem_rationalSubring_iff_exists_intCast.mp hx
    -- From `n * x = m` with `n` and `x` units, `m` is a unit and `m * x⁻¹ = n`.
    have hm : IsUnit (m : R) := hnx ▸ hn.mul hu
    refine mem_rationalSubring_iff_exists_intCast.mpr ⟨m, hm, n, ?_⟩
    rw [← hnx, mul_assoc, Ring.mul_inverse_cancel x hu, mul_one]
  · simp [Ring.inverse_non_unit x hu]

/-- A unit is rational exactly when its inverse is rational. -/
@[simp]
theorem units_inv_mem_rationalSubring_iff (u : Rˣ) :
    (↑u⁻¹ : R) ∈ rationalSubring R ↔ (u : R) ∈ rationalSubring R := by
  constructor <;> intro h <;> simpa only [Ring.inverse_unit, inv_inv] using
    ringInverse_mem_rationalSubring h

/-- The rational subring is contained in a subring precisely when every integer invertible
in the ambient ring is invertible in the subring. -/
theorem rationalSubring_le_iff (T : Subring R) :
    rationalSubring R ≤ T ↔ ∀ b : ℤ, IsUnit (b : R) → IsUnit (b : T) := by
  constructor
  · intro h b hb
    exact IsUnit.of_mul_eq_one
      ⟨_, h (ringInverse_mem_rationalSubring (intCast_mem _ b))⟩
      (Subtype.ext (Ring.mul_inverse_cancel _ hb))
  · intro h x hx
    obtain ⟨b, hb, a, hbx⟩ := mem_rationalSubring_iff_exists_intCast.mp hx
    obtain ⟨y, hy⟩ := (h b hb).dvd (a := (a : T))
    have hxy : x = (y : R) := hb.mul_left_cancel <| hbx.trans (by
      simpa using congrArg T.subtype hy)
    exact hxy ▸ y.property

/-- Ring homomorphisms carry rational elements to rational elements. -/
theorem map_rationalSubring_le {A : Type*} [CommRing A] (f : R →+* A) :
    (rationalSubring R).map f ≤ rationalSubring A := by
  rintro _ ⟨x, ⟨q, rfl⟩, rfl⟩
  exact ⟨Subring.inclusion (unitDenSubring_le_of_ringHom f) q,
    (RingHom.congr_fun (comp_unitDenSubringHom f) q).symm⟩

/-- In an additively torsion-free ring, a nonzero rational element is a nonzerodivisor. -/
theorem mem_nonZeroDivisors_of_mem_rationalSubring [IsAddTorsionFree R] {x : R}
    (hx : x ∈ rationalSubring R) (hx0 : x ≠ 0) : x ∈ nonZeroDivisors R := by
  obtain ⟨n, hn, m, hnx⟩ := mem_rationalSubring_iff.mp hx
  have hm : m ≠ 0 := by
    rintro rfl
    exact hx0 (hn.mul_right_eq_zero.mp (by simpa using hnx))
  refine mem_nonZeroDivisors_iff_left.mpr fun y hy ↦ ?_
  -- `m * y = n * x * y = 0`, and `m ≠ 0` is not a zero divisor on a torsion-free ring.
  have hmy : m • y = 0 := by
    rw [zsmul_eq_mul, ← hnx, mul_assoc, hy, mul_zero]
  exact (IsAddTorsionFree.zsmul_eq_zero_iff_right hm).mp hmy

variable {x y : R}

/-- An element is rational exactly when a regular integer multiple of it is an integer. -/
theorem mem_rationalSubring_iff_exists_isRegular_intCast_mul :
    x ∈ rationalSubring R ↔ ∃ a b : ℤ, IsRegular (b : R) ∧ (b : R) * x = a := by
  constructor
  · rintro hx
    obtain ⟨b, hb, a, h⟩ := mem_rationalSubring_iff_exists_intCast.mp hx
    exact ⟨a, b, hb.isRegular, h⟩
  · rintro ⟨a, b, hb, h⟩
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact (Subsingleton.elim x 0) ▸ (rationalSubring R).zero_mem
    have hb₀ : b ≠ 0 := fun e ↦ hb.ne_zero (by simp [e])
    obtain ⟨g, m, n, _, hmn, rfl, rfl⟩ :=
      Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right a hb₀)
    -- The gcd divides the regular denominator, so it can be cancelled from the equation.
    push_cast at hb h
    have hred : (n : R) * x = m := by
      apply hb.of_mul_right.left
      linear_combination h
    have hc := (Int.isCoprime_iff_gcd_eq_one.mpr hmn).symm.map (Int.castRingHom R)
    exact mem_rationalSubring_iff_exists_intCast.mpr ⟨n, hc.isUnit_of_dvd ⟨x, hred.symm⟩, m, hred⟩

/-- In an additively torsion-free ring an element is rational exactly when some nonzero
integer multiple of it lies in the image of the integer cast. -/
theorem mem_rationalSubring_iff_exists_intCast_mul [IsAddTorsionFree R] :
    x ∈ rationalSubring R ↔ ∃ a b : ℤ, b ≠ 0 ∧ (b : R) * x = a := by
  constructor
  · intro hx
    obtain ⟨q, rfl⟩ := mem_rationalSubring_iff_exists_unitDenSubringHom.mp hx
    exact ⟨(q : ℚ).num, (q : ℚ).den, Int.natCast_ne_zero.mpr (q : ℚ).den_ne_zero,
      by simpa only [Int.cast_natCast] using den_mul_unitDenSubringHom q⟩
  · rintro ⟨a, b, hb, h⟩
    -- Multiply both sides by the sign of b to use the regular natural denominator |b|.
    refine mem_rationalSubring_iff_exists_isRegular_intCast_mul.mpr ⟨b.sign * a, b.sign * b, ?_, ?_⟩
    · rw [Int.sign_mul_self, Int.cast_natCast]
      exact isRegular_natCast_of_ne_zero (Int.natAbs_ne_zero.mpr hb)
    · rw [Int.cast_mul, Int.cast_mul, mul_assoc, h]

/-- Multiplication by a regular rational element reflects rationality. -/
@[simp]
theorem mul_mem_rationalSubring_iff_of_isRegular (hx : x ∈ rationalSubring R)
    (hreg : IsRegular x) : x * y ∈ rationalSubring R ↔ y ∈ rationalSubring R := by
  refine ⟨fun h ↦ ?_, (rationalSubring R).mul_mem hx⟩
  obtain ⟨b, hb, a, hbx⟩ := mem_rationalSubring_iff_exists_intCast.mp hx
  obtain ⟨d, hd, c, hxy⟩ := mem_rationalSubring_iff_exists_intCast.mp h
  have ha : IsRegular (a : R) := hbx ▸ hb.isRegular.mul hreg
  refine mem_rationalSubring_iff_exists_isRegular_intCast_mul.mpr ⟨b * c, d * a, ?_, ?_⟩
  · rw [Int.cast_mul]
    exact hd.isRegular.mul ha
  · rw [Int.cast_mul, Int.cast_mul, ← hbx, ← hxy]
    ring

/-- Multiplication by a nonzero rational element of an additively torsion-free ring
reflects rationality. -/
@[simp]
theorem mul_mem_rationalSubring_iff [IsAddTorsionFree R]
    (hx : x ∈ rationalSubring R) (hx₀ : x ≠ 0) :
    x * y ∈ rationalSubring R ↔ y ∈ rationalSubring R :=
  mul_mem_rationalSubring_iff_of_isRegular hx
    (isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_mem_rationalSubring hx hx₀))

/-- An element becomes rational modulo additive torsion precisely when some nonzero integer
multiple of it is already an integer in the original ring. -/
theorem mk_mem_rationalSubring_iff_exists_intCast_mul :
    Ideal.Quotient.mk (scalarTorsionIdeal ℤ R) x ∈ rationalSubring _ ↔
      ∃ a b : ℤ, b ≠ 0 ∧ (b : R) * x = a := by
  rw [mem_rationalSubring_iff_exists_intCast_mul]
  constructor
  · rintro ⟨a, b, hb, h⟩
    have he : Ideal.Quotient.mk (scalarTorsionIdeal ℤ R) ((b : R) * x) =
        Ideal.Quotient.mk _ (a : R) := by simpa using h
    obtain ⟨c, hc⟩ := mem_scalarTorsionIdeal.mp (Ideal.Quotient.eq.mp he)
    refine ⟨(c : ℤ) * a, (c : ℤ) * b, mul_ne_zero (nonZeroDivisors.ne_zero c.property) hb, ?_⟩
    simpa only [Submonoid.smul_def, zsmul_eq_mul, mul_sub, sub_eq_zero, Int.cast_mul, mul_assoc]
      using hc
  · rintro ⟨a, b, hb, h⟩
    exact ⟨a, b, hb, by simpa using congrArg (Ideal.Quotient.mk (scalarTorsionIdeal ℤ R)) h⟩

/-- In a ring of characteristic zero the homomorphism `ℤ[S⁻¹] →+* R` is injective, so the rational
elements form a copy of `ℤ[S⁻¹]`. -/
theorem unitDenSubringHom_injective [CharZero R] :
    Function.Injective (unitDenSubringHom R) := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_
  have hnum : ((q : ℚ).num : R) = 0 := by rw [← den_mul_unitDenSubringHom, hq, mul_zero]
  ext
  simpa using hnum

/-- In a field of characteristic zero every natural number is invertible, and the rational elements
are the image of `ℚ`. -/
theorem rationalSubring_eq_range_ratCastHom (K : Type*) [Field K] [CharZero K] :
    rationalSubring K = (Rat.castHom K).range := by
  ext x
  rw [mem_rationalSubring_iff, RingHom.mem_range]
  constructor
  · rintro ⟨n, hn, m, hx⟩
    exact ⟨m / n, by simp [← hx, hn.ne_zero]⟩
  · rintro ⟨q, rfl⟩
    have hd : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    exact ⟨q.den, hd.isUnit, q.num, by simp [Rat.cast_def, mul_div_cancel₀ _ hd]⟩

end TauCeti
