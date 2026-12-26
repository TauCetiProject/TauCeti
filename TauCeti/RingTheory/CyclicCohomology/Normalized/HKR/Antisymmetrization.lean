/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.One
public import TauCeti.RingTheory.CyclicCohomology.Normalized.MixedComplex
public import TauCeti.RingTheory.Kaehler.AlternatingLift
import TauCeti.Algebra.Homology.ModuleCat.Basic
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
* `TauCeti.normalizedHochschildChains.hkrZeroEquiv`: the isomorphism `HH₀(A/R) ≃ A`.
* `TauCeti.normalizedHochschildChains.cyclicHomologyZeroEquiv`: the isomorphism `HC₀(A/R) ≃ A`.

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

/-- **`π_n ∘ ε_n = n!`**: the HKR projection of the antisymmetrization of a form `ω` is
`n! • ω`. -/
@[simp]
theorem hkrHomologyProjection_hkrAntisymmetrization (n : ℕ) (ω : ⋀[A]^n (Ω[A⁄R])) :
    hkrHomologyProjection R A n (hkrAntisymmetrization R A n ω) = n.factorial • ω := by
  -- `ε_n` is linear for the zeroth-factor module structure, which is not a global instance.
  let := zerothFactorHomologyModule R A n
  induction ω using TauCeti.DeRham.induction_elementary with
  | add ω η hω hη => rw [map_add, map_add, hω, hη, smul_add]
  | elem a₀ a =>
    rw [TauCeti.DeRham.elementary_def, hkrAntisymmetrization_smul_ιMulti,
      hkrHomologyProjection_antisymmetrizedClass]

/-- When `n!` is a unit in `A`, the antisymmetrization map `ε_n` is injective, since
`π_n ∘ ε_n = n!` (`hkrHomologyProjection_hkrAntisymmetrization`). -/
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
  refine congrArg _ ((LinearEquiv.symm_apply_eq _).2 ?_)
  rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]

/-- In degree zero the antisymmetrization map is also a left inverse of the HKR projection. -/
theorem hkrAntisymmetrization_hkrHomologyProjection_zero (x : (chainComplex R A).homology 0) :
    hkrAntisymmetrization R A 0 (hkrHomologyProjection R A 0 x) = x := by
  obtain ⟨z, rfl⟩ := (chainComplex R A).moduleCat_homologyπ_surjective 0 x
  -- the chain underlying `z` is the pure tensor of an element `a₀`
  obtain ⟨a₀, ha₀⟩ := (zeroEquiv R A).symm.surjective
    ((chainComplexXIso R A 0).hom ((chainComplex R A).iCycles 0 z))
  rw [zeroEquiv_symm_apply] at ha₀
  rw [hkrHomologyProjection_homologyπ, ← ha₀, hkrProjection_tensor,
    hkrAntisymmetrization_smul_ιMulti, antisymmetrizedClass_apply]
  congr 1
  refine cycles_ext R A ?_
  rw [iCycles_antisymmetrizedCycle, antisymmetrizedChain_zero, ← ha₀]
  congr 1
  exact funext <| Fin.cases rfl fun i ↦ i.elim0

/-- **Hochschild homology of a commutative algebra in degree zero**: the `R`-linear isomorphism
`HH₀(A/R) ≃ A` sending the class of the zero-chain `a₀` to `a₀`. -/
def hkrZeroEquiv : (chainComplex R A).homology 0 ≃ₗ[R] A :=
  .ofBijective ((exteriorPower.zeroEquiv A (Ω[A⁄R])).toLinearMap.restrictScalars R ∘ₗ
      hkrHomologyProjection R A 0)
    ⟨(exteriorPower.zeroEquiv A (Ω[A⁄R])).injective.comp
        (LeftInverse.injective (hkrAntisymmetrization_hkrHomologyProjection_zero R A)),
      (exteriorPower.zeroEquiv A (Ω[A⁄R])).surjective.comp fun ω ↦
        ⟨hkrAntisymmetrization R A 0 ω, by simp⟩⟩

/-- `hkrZeroEquiv` is the HKR projection in degree zero, under `Ω⁰ ≃ A`. -/
theorem hkrZeroEquiv_apply (h : (chainComplex R A).homology 0) :
    hkrZeroEquiv R A h = exteriorPower.zeroEquiv A (Ω[A⁄R]) (hkrHomologyProjection R A 0 h) :=
  (rfl)

/-- `hkrZeroEquiv` sends the class of the zero-chain `a₀` to `a₀`. -/
@[simp]
theorem hkrZeroEquiv_antisymmetrizedClass (a₀ : A) (a : Fin 0 → A) :
    hkrZeroEquiv R A (antisymmetrizedClass R A 0 a₀ a) = a₀ := by
  rw [Subsingleton.elim a Fin.elim0, ← hkrAntisymmetrization_zero, hkrZeroEquiv_apply,
    hkrHomologyProjection_hkrAntisymmetrization, Nat.factorial_zero, one_smul,
    LinearEquiv.apply_symm_apply]

/-- The inverse of `hkrZeroEquiv` sends `a₀` to the class of the zero-chain `a₀`. -/
theorem hkrZeroEquiv_symm_apply (a₀ : A) :
    (hkrZeroEquiv R A).symm a₀ = antisymmetrizedClass R A 0 a₀ Fin.elim0 := by
  rw [LinearEquiv.symm_apply_eq, hkrZeroEquiv_antisymmetrizedClass]

/-- **Cyclic homology of a commutative algebra in degree zero**: the `R`-linear isomorphism
`HC₀(A/R) ≃ A`, the composite of `HC₀(A/R) ≅ HH₀(A/R)` and `hkrZeroEquiv`. -/
def cyclicHomologyZeroEquiv : (mixedComplex R A).cyclic.homology 0 ≃ₗ[R] A :=
  (cyclicHomologyZeroIso R A).toLinearEquiv ≪≫ₗ hkrZeroEquiv R A

/-- `HC₀(A/R) ≃ A` sends the image in cyclic homology of a class of `HH₀(A/R)` to the
corresponding element of `A`. -/
@[simp]
theorem cyclicHomologyZeroEquiv_homologyMap_toCyclic
    (x : (mixedComplex R A).complex.homology 0) :
    cyclicHomologyZeroEquiv R A
        (HomologicalComplex.homologyMap (mixedComplex R A).toCyclic 0 x) =
      hkrZeroEquiv R A ((mixedComplexHomologyIso R A 0 rfl).hom x) := by
  simp [cyclicHomologyZeroEquiv]

end TauCeti.normalizedHochschildChains
