/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# The Teichmüller splitting and units of Witt vectors

A Teichmüller representative `[a]` and a Verschiebung `V x` have disjoint supports, so `[a] + V x`
has Witt coordinates `a, x₀, x₁, …`, and every Witt vector is `[x₀] + V u`
(`WittVector.exists_eq_teichmuller_add_verschiebung`). Expanding a product of two such sums with
the projection formula gives the first Witt coordinate of a product,
`(x y)₁ = x₀ ^ p y₁ + y₀ ^ p x₁ + p x₁ y₁` (`WittVector.mul_coeff_one`), which in characteristic `p`
is `x₀ ^ p y₁ + y₀ ^ p x₁` (`WittVector.mul_coeff_one_charP`).

Over a ring of characteristic `p`, `x` is a unit exactly when its zeroth Witt coordinate `x₀` is a
unit of `R` (`WittVector.isUnit_iff_isUnit_coeff_zero`); the inverse is Mathlib's
`WittVector.mkUnit`. Mathlib states the criterion only over a field
(`WittVector.isUnit_of_coeff_zero_ne_zero`). In characteristic `p` the Verschiebung of `F u` is
`p u`, so a sum `[a] + p u` has Witt coordinates `a` in degree `0` and `u_n ^ p` in degree `n + 1`
(`WittVector.teichmuller_add_p_mul_coeff_succ`).

Consequently `p` lies in the Jacobson radical of `𝕎 R` (`WittVector.p_mem_jacobson`). Over a
perfect ring, where `p ^ n 𝕎 R` consists of the Witt vectors whose first `n` coordinates vanish,
`x` is `p ^ n` times a unit exactly when `x₀ = ⋯ = x_{n-1} = 0` and `xₙ` is a unit
(`WittVector.associated_p_pow_iff`), and over a perfect domain `p` is a prime element, since
`𝕎 R ⧸ (p) ≅ R` (`WittVector.prime_p`).

## Main results

* `WittVector.teichmuller_add_verschiebung_coeff_zero`,
  `WittVector.teichmuller_add_verschiebung_coeff_succ`: the Witt coordinates of `[a] + V x`.
* `WittVector.exists_eq_teichmuller_add_verschiebung`: every Witt vector is `[x₀] + V u`.
* `WittVector.sub_coeff_zero`: the zeroth Witt coordinate of `x - y` is `x₀ - y₀`.
* `WittVector.ghostComponent_one`: the first ghost component is `x₀ ^ p + p * x₁`.
* `WittVector.coeff_frobenius_zero`, `WittVector.mul_coeff_one`: the zeroth Witt coordinate of
  `F x` and the first Witt coordinate of `x y`.
* `WittVector.mul_coeff_one_charP`: in characteristic `p`, `(x y)₁ = x₀ ^ p y₁ + y₀ ^ p x₁`.
* `WittVector.teichmuller_add_p_mul_coeff_zero`, `WittVector.teichmuller_add_p_mul_coeff_succ`:
  the Witt coordinates of `[a] + p u` in characteristic `p`.
* `WittVector.isUnit_iff_isUnit_coeff_zero`: in characteristic `p`, `x` is a unit iff `x₀` is.
* `WittVector.isUnit_natCast_iff`: in characteristic `p`, a natural number `n` is a unit of `𝕎 R`
  iff `p ∤ n`.
* `RingHom.injective_comp_teichmuller`: for a field `k` of characteristic `p`, `x ↦ φ [x]` is
  injective for every ring homomorphism `φ` from `𝕎 k` to a nontrivial ring.
* `WittVector.p_mem_jacobson`: in characteristic `p`, `p` lies in the Jacobson radical of `𝕎 R`.
* `WittVector.p_mem_nonZeroDivisors_of_isReduced`: over a reduced ring of characteristic `p`, `p`
  is a nonzerodivisor of `𝕎 R`.
* `WittVector.associated_p_pow_iff`: over a perfect ring, `x` is `p ^ n` times a unit iff
  `x₀ = ⋯ = x_{n-1} = 0` and `xₙ` is a unit.
* `WittVector.prime_p`: over a perfect domain, `p` is a prime element of `𝕎 R`.

## References

* B. Bhatt, *Lecture notes for a class on perfectoid spaces*, Example 6.1.6.
-/

public section

namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]

local notation "𝕎" => WittVector p

/-- The zeroth Witt coordinate of `x - y` is `x₀ - y₀`. -/
theorem sub_coeff_zero (x y : 𝕎 R) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
  map_sub (constantCoeff (p := p) (R := R)) x y

/-- The zeroth Witt coordinate of `[a] + V x` is `a`. -/
@[simp]
theorem teichmuller_add_verschiebung_coeff_zero (a : R) (x : 𝕎 R) :
    (teichmuller p a + verschiebung x).coeff 0 = a := by
  rw [add_coeff_zero, teichmuller_coeff_zero, verschiebung_coeff_zero, add_zero]

/-- The `(n + 1)`-st Witt coordinate of `[a] + V x` is the `n`-th Witt coordinate of `x`: the
Teichmüller representative and the Verschiebung have disjoint supports. -/
@[simp]
theorem teichmuller_add_verschiebung_coeff_succ (a : R) (x : 𝕎 R) (n : ℕ) :
    (teichmuller p a + verschiebung x).coeff (n + 1) = x.coeff n := by
  rw [coeff_add_of_disjoint, teichmuller_coeff_pos p a _ n.succ_pos, verschiebung_coeff_succ,
    zero_add]
  rintro (_ | k)
  · exact .inr (verschiebung_coeff_zero x)
  · exact .inl (teichmuller_coeff_pos p a _ k.succ_pos)

/-- Every Witt vector is `[x₀] + V u`. -/
theorem exists_eq_teichmuller_add_verschiebung (x : 𝕎 R) :
    ∃ u : 𝕎 R, x = teichmuller p (x.coeff 0) + verschiebung u := by
  refine ⟨(x - teichmuller p (x.coeff 0)).shift 1, ?_⟩
  rw [← Function.iterate_one verschiebung, ← eq_iterate_verschiebung, add_sub_cancel]
  intro i hi
  rw [Nat.lt_one_iff.mp hi, sub_coeff_zero, teichmuller_coeff_zero, sub_self]

/-- The first ghost component of a Witt vector is `x₀ ^ p + p * x₁`. -/
theorem ghostComponent_one (x : 𝕎 R) :
    ghostComponent 1 x = x.coeff 0 ^ p + p * x.coeff 1 := by
  simp [ghostComponent_apply, add_comm]

/-- The zeroth Witt coordinate of `F x` is `x₀ ^ p + p x₁`, the first ghost component of `x`. -/
theorem coeff_frobenius_zero (x : 𝕎 R) :
    (frobenius x).coeff 0 = x.coeff 0 ^ p + p * x.coeff 1 := by
  rw [← ghostComponent_one, ← ghostComponent_frobenius]
  simp [ghostComponent_apply]

/-- The first Witt coordinate of a product: `(x y)₁ = x₀ ^ p y₁ + y₀ ^ p x₁ + p x₁ y₁`. -/
theorem mul_coeff_one (x y : 𝕎 R) :
    (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * x.coeff 1 * y.coeff 1 := by
  obtain ⟨a, ha⟩ := exists_eq_teichmuller_add_verschiebung x
  obtain ⟨b, hb⟩ := exists_eq_teichmuller_add_verschiebung y
  have h : x * y = teichmuller p (x.coeff 0 * y.coeff 0) +
      verschiebung (b * frobenius (teichmuller p (x.coeff 0)) +
        a * frobenius (teichmuller p (y.coeff 0)) + a * (b * (p : 𝕎 R))) := by
    rw [map_add, map_add, verschiebung_mul_frobenius, verschiebung_mul_frobenius,
      ← frobenius_verschiebung, verschiebung_mul_frobenius, map_mul]
    linear_combination y * ha + (teichmuller p (x.coeff 0) + verschiebung a) * hb
  have hx : x.coeff 1 = a.coeff 0 := by rw [ha, teichmuller_add_verschiebung_coeff_succ]
  have hy : y.coeff 1 = b.coeff 0 := by rw [hb, teichmuller_add_verschiebung_coeff_succ]
  rw [h, teichmuller_add_verschiebung_coeff_succ, hx, hy, ← constantCoeff_apply]
  simp only [map_add, map_mul, map_natCast, constantCoeff_apply, coeff_frobenius_zero,
    teichmuller_coeff_zero, teichmuller_coeff_pos p _ 1 one_pos, mul_zero, add_zero]
  ring

section CharP

variable [CharP R p]

/-- In characteristic `p`, the zeroth Witt coordinate of `[a] + p u` is `a`. -/
@[simp]
theorem teichmuller_add_p_mul_coeff_zero (a : R) (u : 𝕎 R) :
    (teichmuller p a + p * u).coeff 0 = a := by
  rw [mul_comm, ← verschiebung_frobenius, teichmuller_add_verschiebung_coeff_zero]

/-- In characteristic `p`, the `(n + 1)`-st Witt coordinate of `[a] + p u` is `u_n ^ p`. -/
@[simp]
theorem teichmuller_add_p_mul_coeff_succ (a : R) (u : 𝕎 R) (n : ℕ) :
    (teichmuller p a + p * u).coeff (n + 1) = u.coeff n ^ p := by
  rw [mul_comm, ← verschiebung_frobenius, teichmuller_add_verschiebung_coeff_succ,
    coeff_frobenius_charP]

/-- In characteristic `p`, the first Witt coordinate of a product is
`(x y)₁ = x₀ ^ p y₁ + y₀ ^ p x₁`. -/
theorem mul_coeff_one_charP (x y : 𝕎 R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  simp [mul_coeff_one]

/-- **Units of Witt vectors in characteristic `p`.** Over a ring `R` of characteristic `p`, a
Witt vector is a unit exactly when its zeroth Witt coordinate is a unit of `R`. -/
theorem isUnit_iff_isUnit_coeff_zero {x : 𝕎 R} : IsUnit x ↔ IsUnit (x.coeff 0) :=
  ⟨fun h ↦ by simpa using h.map (constantCoeff (p := p) (R := R)),
    fun ⟨_, ha⟩ ↦ (mkUnit ha.symm).isUnit⟩

/-- In characteristic `p`, a natural number is a unit of `𝕎 R` exactly when `p` does not divide
it. -/
theorem isUnit_natCast_iff {n : ℕ} : IsUnit (n : 𝕎 R) ↔ ¬p ∣ n := by
  rw [isUnit_iff_isUnit_coeff_zero, ← constantCoeff_apply, map_natCast,
    CharP.isUnit_natCast_iff hp.out]

/-- **Teichmüller representatives stay distinct under every ring homomorphism** from the Witt
vectors of a field of characteristic `p` to a nontrivial ring: for `x ≠ y` the difference
`[x] - [y]` has zeroth Witt coordinate `x - y ≠ 0`, so it is a unit. -/
theorem _root_.RingHom.injective_comp_teichmuller {k K : Type*} [Field k] [CharP k p] [Ring K]
    [Nontrivial K] (φ : 𝕎 k →+* K) : Function.Injective (φ ∘ teichmuller p) := fun x y h ↦ by
  by_contra hxy
  have hu : IsUnit (teichmuller p x - teichmuller p y) :=
    isUnit_iff_isUnit_coeff_zero.mpr (by simpa [sub_coeff_zero, sub_eq_zero] using hxy)
  -- `h` is this equation, stated with `Function.comp`
  have h' : φ (teichmuller p x) = φ (teichmuller p y) := h
  simpa [sub_eq_zero.mpr h'] using hu.map φ

/-- In characteristic `p`, `p` lies in the Jacobson radical of `𝕎 R`: every `p y + 1` has zeroth
Witt coordinate `1`. -/
theorem p_mem_jacobson : (p : 𝕎 R) ∈ Ring.jacobson (𝕎 R) :=
  Ring.mem_jacobson_iff.mpr fun y ↦ isUnit_iff_isUnit_coeff_zero.mpr <| by
    have h : constantCoeff (p := p) ((p : 𝕎 R) * y + 1) = 1 := by
      simp only [map_add, map_mul, map_natCast, map_one, CharP.cast_eq_zero, zero_mul, zero_add]
    rw [constantCoeff_apply] at h
    exact h ▸ isUnit_one

/-- Over a reduced ring of characteristic `p`, `p` is a nonzerodivisor of `𝕎 R`: `x * p` is
`V (F x)`, whose Witt coordinates are `0, x₀ ^ p, x₁ ^ p, …`, and a vanishing `p`-th power
vanishes. Over a perfect ring this is `WittVector.p_mem_nonZeroDivisors`, from Mathlib's
`WittVector.eq_zero_of_p_mul_eq_zero`. -/
theorem p_mem_nonZeroDivisors_of_isReduced [IsReduced R] : (p : 𝕎 R) ∈ nonZeroDivisors (𝕎 R) :=
  mem_nonZeroDivisors_iff_right.mpr fun x h ↦ by
    ext n
    -- the `(n + 1)`-st Witt coordinate of `x * p` is `xₙ ^ p`
    have hn := congrArg (coeff · (n + 1)) h
    simp only [mul_charP_coeff_succ, zero_coeff] at hn
    rw [zero_coeff]
    exact IsReduced.eq_zero _ ⟨p, hn⟩

/-- Over a perfect ring of characteristic `p`, a Witt vector is `p ^ n` times a unit exactly when
its first `n` Witt coordinates vanish and its `n`-th Witt coordinate is a unit. -/
theorem associated_p_pow_iff [PerfectRing R p] {x : 𝕎 R} {n : ℕ} :
    Associated ((p : 𝕎 R) ^ n) x ↔ (∀ m < n, x.coeff m = 0) ∧ IsUnit (x.coeff n) := by
  have hcoeff (y : 𝕎 R) : ((p : 𝕎 R) ^ n * y).coeff n = y.coeff 0 ^ p ^ n := by
    simpa [mul_comm] using mul_pow_charP_coeff_succ (p := p) y (m := 0) (n := n)
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [mul_comm, mul_pow_charP_coeff_zero _ hm]
    · rw [hcoeff]
      exact (isUnit_iff_isUnit_coeff_zero.mp u.isUnit).pow _
  · rintro ⟨h0, hn⟩
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp
      ((mem_span_p_pow_iff_le_coeff_eq_zero x n).mpr h0)
    rw [hcoeff, isUnit_pow_iff (pow_ne_zero _ hp.out.ne_zero), ← isUnit_iff_isUnit_coeff_zero]
      at hn
    exact associated_mul_unit_right ((p : 𝕎 R) ^ n) y hn

/-- Over a perfect domain of characteristic `p`, `p` is a prime element of `𝕎 R`: the quotient
`𝕎 R ⧸ (p)` is `R` (`WittVector.quotientPEquiv`). -/
theorem prime_p [IsDomain R] [PerfectRing R p] : Prime (p : 𝕎 R) := by
  rw [← Ideal.span_singleton_prime (p_ne_zero p R), ← Ideal.Quotient.isDomain_iff_prime]
  exact quotientPEquiv.toMulEquiv.isDomain

end CharP

end WittVector
