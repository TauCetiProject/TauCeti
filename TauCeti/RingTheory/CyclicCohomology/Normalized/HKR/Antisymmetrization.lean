/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.One
public import TauCeti.RingTheory.Kaehler.AlternatingLift
import TauCeti.RingTheory.CyclicCohomology.Normalized.Leibniz

/-!
# The antisymmetrization map on Kähler forms

For a commutative `R`-algebra `A`, the antisymmetrized Hochschild classes
`ε(a₀; a₁, …, aₙ)`, the classes of `∑_σ sgn(σ) a₀ ⊗ a_σ(1) ⊗ ⋯ ⊗ a_σ(n)`, are alternating in
`a₁, …, aₙ`, linear in `a₀` for the zeroth-factor action, and satisfy the Leibniz rule in every
slot. So they descend to the exterior powers of the Kähler differentials: the antisymmetrization
map

`ε_n : ⋀[A]^n Ω[A⁄R] → HH_n(A/R)`, `a₀ da₁ ∧ ⋯ ∧ daₙ ↦ ε(a₀; a₁, …, aₙ)`,

is `A`-linear for the zeroth-factor module structure on Hochschild homology. Composed with the HKR
projection `π_n` it is multiplication by `n!`, so `ε_n` is injective when `n!` is a unit in `A`,
and in degree one it is the inverse of the HKR isomorphism `hkrOneEquiv`.

## Main results

* `TauCeti.normalizedHochschildChains.hkrAntisymmetrization`: the map `ε_n`.
* `TauCeti.normalizedHochschildChains.hkrAntisymmetrization_smul_ιMulti`: its value on
  `a₀ da₁ ∧ ⋯ ∧ daₙ`.
* `TauCeti.normalizedHochschildChains.hkrHomologyProjection_hkrAntisymmetrization`:
  `π_n ∘ ε_n = n!`.
* `TauCeti.normalizedHochschildChains.hkrAntisymmetrization_injective`: injectivity when `n!` is
  a unit.
* `TauCeti.normalizedHochschildChains.hkrOneEquiv_hkrAntisymmetrization`: the degree-one case.

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §9.2.
-/

public section

open Function
open scoped KaehlerDifferential

noncomputable section

namespace TauCeti.normalizedHochschildChains

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- The antisymmetrized classes with initial coefficient `1` satisfy the Leibniz rule in every
slot, for the zeroth-factor module structure on Hochschild homology. -/
theorem antisymmetrizedClass_one_update_mul (n : ℕ) (a : Fin n → A) (i : Fin n) (x y : A) :
    letI := zerothFactorHomologyModule R A n
    antisymmetrizedClass R A n 1 (update a i (x * y)) =
      x • antisymmetrizedClass R A n 1 (update a i y) +
        y • antisymmetrizedClass R A n 1 (update a i x) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [antisymmetrizedClass_update_mul, zerothFactorHomologyModule_smul,
      zerothFactorHomologyModule_smul, zerothFactorHomologyAction_antisymmetrizedClass,
      zerothFactorHomologyAction_antisymmetrizedClass, mul_one, mul_one, one_mul, one_mul]

/-- **The antisymmetrization map** `ε_n : ⋀[A]^n Ω[A⁄R] → HH_n(A/R)`, sending
`da₁ ∧ ⋯ ∧ daₙ` to the class of `∑_σ sgn(σ) 1 ⊗ a_σ(1) ⊗ ⋯ ⊗ a_σ(n)`. It is `A`-linear for the
zeroth-factor module structure on Hochschild homology. -/
def hkrAntisymmetrization (n : ℕ) :
    letI := zerothFactorHomologyModule R A n
    ⋀[A]^n (Ω[A⁄R]) →ₗ[A] (chainComplex R A).homology n :=
  letI := zerothFactorHomologyModule R A n
  haveI := zerothFactorHomologyTower R A n
  KaehlerDifferential.liftExteriorPower (antisymmetrizedClass R A n 1)
    (antisymmetrizedClass_one_update_mul R A n)

/-- `ε_n` sends `da₁ ∧ ⋯ ∧ daₙ` to the antisymmetrized class `ε(1; a₁, …, aₙ)`. -/
@[simp]
theorem hkrAntisymmetrization_ιMulti (n : ℕ) (a : Fin n → A) :
    hkrAntisymmetrization R A n
        (exteriorPower.ιMulti A n fun i ↦ KaehlerDifferential.D R A (a i)) =
      antisymmetrizedClass R A n 1 a :=
  letI := zerothFactorHomologyModule R A n
  haveI := zerothFactorHomologyTower R A n
  KaehlerDifferential.liftExteriorPower_ιMulti_D _ _ a

/-- `ε_n` is linear for the zeroth-factor action on Hochschild homology. -/
theorem hkrAntisymmetrization_smul (n : ℕ) (x : A) (ω : ⋀[A]^n (Ω[A⁄R])) :
    hkrAntisymmetrization R A n (x • ω) =
      zerothFactorHomologyAction R A n x (hkrAntisymmetrization R A n ω) :=
  letI := zerothFactorHomologyModule R A n
  (hkrAntisymmetrization R A n).map_smul x ω

/-- `ε_n` sends `a₀ da₁ ∧ ⋯ ∧ daₙ` to the antisymmetrized class `ε(a₀; a₁, …, aₙ)`. -/
theorem hkrAntisymmetrization_smul_ιMulti (n : ℕ) (a₀ : A) (a : Fin n → A) :
    hkrAntisymmetrization R A n
        (a₀ • exteriorPower.ιMulti A n fun i ↦ KaehlerDifferential.D R A (a i)) =
      antisymmetrizedClass R A n a₀ a := by
  rw [hkrAntisymmetrization_smul, hkrAntisymmetrization_ιMulti,
    zerothFactorHomologyAction_antisymmetrizedClass, mul_one]

/-- `ε_n` is additive. -/
theorem hkrAntisymmetrization_add (n : ℕ) (ω η : ⋀[A]^n (Ω[A⁄R])) :
    hkrAntisymmetrization R A n (ω + η) =
      hkrAntisymmetrization R A n ω + hkrAntisymmetrization R A n η :=
  letI := zerothFactorHomologyModule R A n
  (hkrAntisymmetrization R A n).map_add ω η

/-- A statement about all elements of `⋀[A]^n Ω[A⁄R]` that holds on `a₀ da₁ ∧ ⋯ ∧ daₙ` and is
closed under addition holds everywhere. -/
private theorem exteriorPower_induction {n : ℕ} {P : ⋀[A]^n (Ω[A⁄R]) → Prop}
    (zero : P 0) (add : ∀ ω η, P ω → P η → P (ω + η))
    (smul_ιMulti : ∀ (a₀ : A) (a : Fin n → A),
      P (a₀ • exteriorPower.ιMulti A n fun i ↦ KaehlerDifferential.D R A (a i)))
    (ω : ⋀[A]^n (Ω[A⁄R])) : P ω := by
  suffices h : ∀ x : A, P (x • ω) by simpa using h 1
  have hω : ω ∈ Submodule.span A (exteriorPower.ιMulti A n ''
      {a | Set.range a ⊆ Set.range (KaehlerDifferential.D R A)}) := by
    rw [exteriorPower.ιMulti_span_of_span A n (Ω[A⁄R])
      (KaehlerDifferential.span_range_derivation R A)]
    trivial
  induction hω using Submodule.span_induction with
  | mem η hη =>
    obtain ⟨v, hv, rfl⟩ := hη
    choose a ha using fun i ↦ hv (Set.mem_range_self i)
    intro x
    simpa only [ha] using smul_ιMulti x a
  | zero => simpa using zero
  | add η θ _ _ hη hθ => intro x; rw [smul_add]; exact add _ _ (hη x) (hθ x)
  | smul c η _ hη => intro x; rw [smul_smul]; exact hη _

/-- **`π_n ∘ ε_n = n!`**: the HKR projection of the antisymmetrization of a form `ω` is
`n! • ω`. -/
@[simp]
theorem hkrHomologyProjection_hkrAntisymmetrization (n : ℕ) (ω : ⋀[A]^n (Ω[A⁄R])) :
    hkrHomologyProjection R A n (hkrAntisymmetrization R A n ω) = n.factorial • ω := by
  induction ω using exteriorPower_induction R A with
  | zero =>
    rw [show hkrAntisymmetrization R A n 0 = 0 from
      letI := zerothFactorHomologyModule R A n; map_zero _, map_zero, smul_zero]
  | add ω η hω hη => rw [hkrAntisymmetrization_add, map_add, hω, hη, smul_add]
  | smul_ιMulti a₀ a =>
    rw [hkrAntisymmetrization_smul_ιMulti, hkrHomologyProjection_antisymmetrizedClass]

/-- When `n!` is a unit in `A`, the antisymmetrization map `ε_n` is injective, with retraction
`(n!)⁻¹ π_n`. -/
theorem hkrAntisymmetrization_injective {n : ℕ} (h : IsUnit (n.factorial : A)) :
    Injective (hkrAntisymmetrization R A n) := by
  intro ω η hωη
  have hπ := congrArg (hkrHomologyProjection R A n) hωη
  rw [hkrHomologyProjection_hkrAntisymmetrization, hkrHomologyProjection_hkrAntisymmetrization,
    ← Nat.cast_smul_eq_nsmul A, ← Nat.cast_smul_eq_nsmul A] at hπ
  exact h.smul_left_cancel.mp hπ

/-- **Degree one**: `ε_1` is the inverse of the HKR isomorphism `hkrOneEquiv`, read through
`⋀[A]^1 Ω[A⁄R] ≃ Ω[A⁄R]`. -/
theorem hkrOneEquiv_hkrAntisymmetrization (ω : ⋀[A]^1 (Ω[A⁄R])) :
    hkrOneEquiv R A (hkrAntisymmetrization R A 1 ω) = exteriorPower.oneEquiv A (Ω[A⁄R]) ω := by
  rw [hkrOneEquiv_apply, hkrHomologyProjection_hkrAntisymmetrization, Nat.factorial_one,
    one_smul]

/-- **Degree zero**: `ε_0` sends `a₀`, as a `0`-form, to the class of the zero-chain `a₀`. -/
theorem hkrAntisymmetrization_zero (a₀ : A) :
    hkrAntisymmetrization R A 0 (exteriorPower.zeroEquiv A (Ω[A⁄R]) |>.symm a₀) =
      antisymmetrizedClass R A 0 a₀ Fin.elim0 := by
  rw [← hkrAntisymmetrization_smul_ιMulti]
  congr 1

end TauCeti.normalizedHochschildChains
