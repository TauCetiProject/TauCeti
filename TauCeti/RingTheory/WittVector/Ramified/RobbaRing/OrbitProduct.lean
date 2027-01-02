/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.Basic
public import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.PuncturedDisc.OrbitProduct

/-!
# Products over Frobenius orbits in the Robba ring

Let `ℛ` be the relative Robba ring of an `O`-algebra `A` with `π = 0` and a power-multiplicative
ring seminorm `f`, and let `φ` be its Frobenius. Let `y` be an integral Witt vector that is
congruent to `π ^ m` modulo `[t]`, for some `t` with `f(t) < 1`. The product `u = ∏ₙ φⁿ(π⁻ᵐ y)`
converges on all punctured discs (`TauCeti.RamifiedWittVector.orbitProduct`), and these functions
define one element of `ℛ`. It is a solution of the equation `π⁻ᵐ y φ(u) = u`.

The topology of `ℛ` plays no role here: the product is defined on punctured discs.

## Main definitions

* `TauCeti.RamifiedWittVector.robbaOrbitProduct`: the element `u` of `ℛ`.

## Main results

* `TauCeti.RamifiedWittVector.mul_frobeniusEquiv_robbaOrbitProduct`: `π⁻ᵐ y φ(u) = u`.
* `TauCeti.RamifiedWittVector.robbaOrbitProduct_mul`: the product is multiplicative in the pair
  `(m, y)`. If `u(m, y)` is the product for `m` and `y`, then
  `u(m + m', y y') = u(m, y) u(m', y')`.
* `TauCeti.RamifiedWittVector.robbaOrbitProduct_algebraMap_pow_mul`: `u` does not change if `y` is
  replaced by `π ^ k y` and `m` by `k + m`.
* `TauCeti.RamifiedWittVector.isUnit_robbaOrbitProduct`: the product is a unit if `y` is associated
  to `π ^ m`, and `TauCeti.RamifiedWittVector.isUnit_robbaOrbitProduct_zero`: the version for
  `∏ₙ φⁿ(y)` and a unit `y`.
* `TauCeti.RamifiedWittVector.robbaOrbitProduct_mem_nonZeroDivisors`: the product is a
  nonzerodivisor.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 8.8.19, for `m = 1`.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing Set

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1)
  {A' : Type*} [CommRing A'] [Algebra O A'] [Algebra A' A] [IsScalarTower O A' A]
  (hA' : ∀ a, f (algebraMap A' A a) ≤ 1)

local notation "W" => RamifiedWittVector π

/-- The relative Robba ring. -/
local notation "R" => ExtendedRobbaRing hpow hπ hc

/-- **The product over a Frobenius orbit in the Robba ring.** If `y ≡ π ^ m` modulo `[t]` for some
`t` with `f(t) < 1`, this is the element of `ℛ` defined by the functions `∏ₙ φⁿ(π⁻ᵐ y)` on all
punctured discs (`ExtendedRobbaRing.of_orbitProduct`). -/
noncomputable def robbaOrbitProduct (m : ℕ) (y : W A') : R :=
  ExtendedRobbaRing.of hpow hπ hc one_pos (orbitProduct hpow hπ hc 1 hA' m y)

/-- The element of `ℛ` is defined by the product on the punctured disc with exponents in `(0, 1]`.
If `y ≡ π ^ m` modulo `[t]` for some `t` with `f(t) < 1`, the other punctured discs give the same
element (`ExtendedRobbaRing.of_orbitProduct`). -/
theorem robbaOrbitProduct_def (m : ℕ) (y : W A') : robbaOrbitProduct hpow hπ hc hA' m y =
    ExtendedRobbaRing.of hpow hπ hc one_pos (orbitProduct hpow hπ hc 1 hA' m y) := (rfl)

variable {hpow hπ hc hA'} {m m' : ℕ} {t t' : A'} {y y' : RamifiedWittVector π A'}

/-- If `y ≡ π ^ m` modulo `[t]` and `f(t) < 1`, the products over the Frobenius orbit on all
punctured discs define the same element of `ℛ`. -/
theorem ExtendedRobbaRing.of_orbitProduct {r : ℝ} (hr : 0 < r) (ht : f (algebraMap A' A t) < 1)
    (hy : teichmuller (π := π) t ∣ y - algebraMap O (W A') π ^ m) :
    ExtendedRobbaRing.of hpow hπ hc hr (orbitProduct hpow hπ hc r hA' m y) =
      robbaOrbitProduct hpow hπ hc hA' m y := by
  rw [robbaOrbitProduct_def, ExtendedRobbaRing.of_eq_of_iff,
    puncturedDiscRestrict_orbitProduct ht hy, puncturedDiscRestrict_orbitProduct ht hy]

/-- **A common power of `π` cancels**: the product for `π ^ k y` and the exponent `k + m` is the
product for `y` and the exponent `m`. -/
@[simp]
theorem robbaOrbitProduct_algebraMap_pow_mul (k m : ℕ) (y : W A') :
    robbaOrbitProduct hpow hπ hc hA' (k + m) (algebraMap O (W A') π ^ k * y) =
      robbaOrbitProduct hpow hπ hc hA' m y := by
  rw [robbaOrbitProduct_def, robbaOrbitProduct_def, orbitProduct_algebraMap_pow_mul]

/-- The product for `π ^ k y` and the exponent `k` is the product for `y` and the exponent `0`. -/
@[simp]
theorem robbaOrbitProduct_algebraMap_pow_mul_self (k : ℕ) (y : W A') :
    robbaOrbitProduct hpow hπ hc hA' k (algebraMap O (W A') π ^ k * y) =
      robbaOrbitProduct hpow hπ hc hA' 0 y := by
  rw [robbaOrbitProduct_def, robbaOrbitProduct_def, orbitProduct_algebraMap_pow_mul_self]

/-- The product for `y = π ^ m` is `1`. -/
@[simp]
theorem robbaOrbitProduct_algebraMap_pow (m : ℕ) :
    robbaOrbitProduct hpow hπ hc hA' m (algebraMap O (W A') π ^ m) = 1 := by
  rw [robbaOrbitProduct_def, orbitProduct_algebraMap_pow, map_one]

/-- The product for `y = 1` and the exponent `0` is `1`. -/
@[simp]
theorem robbaOrbitProduct_zero_one : robbaOrbitProduct hpow hπ hc hA' 0 (1 : W A') = 1 := by
  rw [robbaOrbitProduct_def, orbitProduct_zero_one, map_one]

/-- The product for `y = π` and the exponent `1` is `1`. -/
@[simp]
theorem robbaOrbitProduct_one_algebraMap :
    robbaOrbitProduct hpow hπ hc hA' 1 (algebraMap O (W A') π) = 1 := by
  rw [robbaOrbitProduct_def, orbitProduct_one_algebraMap, map_one]

/-- **The Frobenius equation** `π⁻ᵐ y φ(u) = u` for the product `u` over the Frobenius orbit. -/
theorem mul_frobeniusEquiv_robbaOrbitProduct (ht : f (algebraMap A' A t) < 1)
    (hy : teichmuller (π := π) t ∣ y - algebraMap O (W A') π ^ m) :
    (((ExtendedRobbaRing.uniformizer hpow hπ hc)⁻¹ : Rˣ) : R) ^ m *
        toExtendedRobba hpow hπ hc hA' y *
          ExtendedRobbaRing.frobeniusEquiv hpow hπ hc (robbaOrbitProduct hpow hπ hc hA' m y) =
      robbaOrbitProduct hpow hπ hc hA' m y := by
  have h := congrArg (ExtendedRobbaRing.of hpow hπ hc one_pos)
    (mul_puncturedDiscFrobenius_orbitProduct (hA' := hA') ht hy)
  rwa [map_mul, map_mul, map_pow, ExtendedRobbaRing.of_puncturedDiscUniformizer_inv,
    ExtendedRobbaRing.of_toPuncturedDisc, ← ExtendedRobbaRing.frobeniusEquiv_of,
    ExtendedRobbaRing.of_orbitProduct _ ht hy, ExtendedRobbaRing.of_orbitProduct _ ht hy] at h

/-- **The product over the Frobenius orbit is multiplicative** in the pair `(m, y)`: the product for
`m + m'` and `y y'` is that for `m` and `y` times that for `m'` and `y'`. The congruences for the
two factors can have different moduli. -/
theorem robbaOrbitProduct_mul (ht : f (algebraMap A' A t) < 1)
    (hy : teichmuller (π := π) t ∣ y - algebraMap O (W A') π ^ m) (ht' : f (algebraMap A' A t') < 1)
    (hy' : teichmuller (π := π) t' ∣ y' - algebraMap O (W A') π ^ m') :
    robbaOrbitProduct hpow hπ hc hA' (m + m') (y * y') =
      robbaOrbitProduct hpow hπ hc hA' m y * robbaOrbitProduct hpow hπ hc hA' m' y' := by
  simp only [robbaOrbitProduct_def, orbitProduct_mul ht hy ht' hy', map_mul]

/-- The product over the Frobenius orbit is a unit of `ℛ` if `y` is associated to `π ^ m`. -/
theorem isUnit_robbaOrbitProduct (h : Associated (algebraMap O (W A') π ^ m) y) :
    IsUnit (robbaOrbitProduct hpow hπ hc hA' m y) := by
  rw [robbaOrbitProduct_def]
  exact (isUnit_orbitProduct h).map _

/-- The product `∏ₙ φⁿ(y)` for the exponent `0` is a unit of `ℛ` if `y` is a unit. -/
theorem isUnit_robbaOrbitProduct_zero (h : IsUnit y) :
    IsUnit (robbaOrbitProduct hpow hπ hc hA' 0 y) :=
  isUnit_robbaOrbitProduct <| by rwa [pow_zero, Associated.comm, associated_one_iff_isUnit]

/-- **The product over the Frobenius orbit is a nonzerodivisor** of `ℛ`. -/
theorem robbaOrbitProduct_mem_nonZeroDivisors (ht : f (algebraMap A' A t) < 1)
    (hy : teichmuller (π := π) t ∣ y - algebraMap O (W A') π ^ m) :
    robbaOrbitProduct hpow hπ hc hA' m y ∈ nonZeroDivisors R := by
  refine mem_nonZeroDivisors_iff_right.2 fun x hx ↦ ?_
  obtain ⟨r, hr, x, rfl⟩ := ExtendedRobbaRing.exists_of x
  rw [← ExtendedRobbaRing.of_orbitProduct hr ht hy, ← map_mul,
    map_eq_zero_iff _ (ExtendedRobbaRing.of_injective hr)] at hx
  rw [mem_nonZeroDivisors_iff_right.1 (orbitProduct_mem_nonZeroDivisors ht hy) x hx, map_zero]

section Map

variable {C : Type*} [CommRing C] [Algebra O C] {F' : Type*} [FunLike F' C ℝ]
  [RingSeminormClass F' C ℝ] {f' : F'} {hpow' : IsPowMul f'} {hπ' : algebraMap O C π = 0}
  {C' : Type*} [CommRing C'] [Algebra O C'] [Algebra C' C] [IsScalarTower O C' C]
  {hC' : ∀ a, f' (algebraMap C' C a) ≤ 1} {g : A →ₐ[O] C} (hg : ∀ a, f' (g a) ≤ f a)

/-- The product over the Frobenius orbit is natural in the coefficient algebra. -/
theorem ExtendedRobbaRing.map_robbaOrbitProduct (g₀ : A' →ₐ[O] C')
    (h : ∀ a, algebraMap C' C (g₀ a) = g (algebraMap A' A a)) (ht : f (algebraMap A' A t) < 1)
    (hy : teichmuller (π := π) t ∣ y - algebraMap O (W A') π ^ m) :
    ExtendedRobbaRing.map hpow hπ hc hpow' hπ' g hg (robbaOrbitProduct hpow hπ hc hA' m y) =
      robbaOrbitProduct hpow' hπ' hc hC' m (RamifiedWittVector.map g₀ y) := by
  rw [robbaOrbitProduct_def, ExtendedRobbaRing.map_of,
    puncturedDiscMap_orbitProduct hg g₀ h ht hy, robbaOrbitProduct_def]

end Map

end TauCeti.RamifiedWittVector
