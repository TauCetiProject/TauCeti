/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Connes
public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Naturality
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The scaled HKR projection is a map of mixed complexes

Let `A` be a commutative `R`-algebra, where `R` is a `ℚ`-algebra. The scaled HKR projection

`μ_n = π_n / n! : C_n(A/R) → Ωⁿ_{A/R}`, `a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ ↦ (1 / n!) a₀ da₁ ∧ ⋯ ∧ daₙ`,

on normalized Hochschild chains is a map of mixed complexes `(C(A/R), b, B) → (Ω^•_{A/R}, 0, d)`:
it kills Hochschild boundaries, `μ_n ∘ b = 0`, and it intertwines Connes' operator with the de
Rham differential, `μ_{n+1} ∘ B = d ∘ μ_n`. The second identity is `π_{n+1} ∘ B = (n + 1) d ∘ π_n`
(`TauCeti.normalizedHochschildChains.hkrProjection_B`) divided by `(n + 1)!`.

On Hochschild homology the induced map is a retraction of the antisymmetrization map `ε_n`,
`μ_n ∘ ε_n = id`, since `π_n ∘ ε_n = n!`; it also intertwines Connes' operator on homology with
the de Rham differential. The antisymmetrization map itself is not a map of mixed complexes on
chains; on homology it satisfies `B ∘ ε_n = ε_{n+1} ∘ d`
(`TauCeti.normalizedHochschildChains.homologyB_hkrAntisymmetrization`).

## Main definitions

* `TauCeti.normalizedHochschildChains.hkrScaledProjection`: `μ_n = π_n / n!` on chains.
* `TauCeti.normalizedHochschildChains.hkrHomologyScaledProjection`: the induced map on homology.

## Main results

* `TauCeti.normalizedHochschildChains.hkrScaledProjection_comp_b`: `μ_n ∘ b = 0`.
* `TauCeti.normalizedHochschildChains.hkrScaledProjection_B`: `μ_{n+1} ∘ B = d ∘ μ_n`.
* `TauCeti.normalizedHochschildChains.hkrHomologyScaledProjection_hkrAntisymmetrization`:
  `μ_n ∘ ε_n = id` on homology.
* `TauCeti.normalizedHochschildChains.hkrHomologyScaledProjection_homologyB`:
  `μ_{n+1} ∘ B = d ∘ μ_n` on homology.
* `TauCeti.normalizedHochschildChains.hkrHomologyScaledProjection_bijective_iff`: `μ_n` is bijective
  on homology exactly when `ε_n` is.
* `TauCeti.normalizedHochschildChains.hkrScaledProjection_map`: naturality on chains.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984) 565–591, Proposition 2.2 and its proof, pp. 572–573.
-/

public section

open Function
open scoped KaehlerDifferential

noncomputable section

namespace TauCeti.normalizedHochschildChains

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Algebra ℚ R]

/-- **The scaled HKR projection** `μ_n = π_n / n!` on normalized Hochschild chains, sending
`a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ` to `(1 / n!) a₀ da₁ ∧ ⋯ ∧ daₙ`. -/
def hkrScaledProjection (n : ℕ) :
    normalizedHochschildChains R A n →ₗ[R] ⋀[A]^n (Ω[A⁄R]) :=
  algebraMap ℚ R (n.factorial : ℚ)⁻¹ • hkrProjection R A n

/-- `μ_n x` is `1 / n!` times the HKR projection `π_n x`. -/
theorem hkrScaledProjection_apply (n : ℕ) (x : normalizedHochschildChains R A n) :
    hkrScaledProjection R A n x = algebraMap ℚ R (n.factorial : ℚ)⁻¹ • hkrProjection R A n x := by
  rw [hkrScaledProjection, LinearMap.smul_apply]

/-- `n! • μ_n = π_n`. -/
theorem factorial_smul_hkrScaledProjection (n : ℕ) (x : normalizedHochschildChains R A n) :
    n.factorial • hkrScaledProjection R A n x = hkrProjection R A n x := by
  rw [hkrScaledProjection_apply,
    TauCeti.nsmul_algebraMap_inv_natCast_smul (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- `μ_0` is the HKR projection `π_0`, the identification of zero-chains with `A`. -/
@[simp]
theorem hkrScaledProjection_zero (x : normalizedHochschildChains R A 0) :
    hkrScaledProjection R A 0 x = hkrProjection R A 0 x := by
  rw [← factorial_smul_hkrScaledProjection, Nat.factorial_zero, one_smul]

/-- `μ_1` is the HKR projection `π_1`. -/
@[simp]
theorem hkrScaledProjection_one (x : normalizedHochschildChains R A 1) :
    hkrScaledProjection R A 1 x = hkrProjection R A 1 x := by
  rw [← factorial_smul_hkrScaledProjection, Nat.factorial_one, one_smul]

/-- `μ_n` sends `a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ` to `(1 / n!) a₀ da₁ ∧ ⋯ ∧ daₙ`. -/
@[simp]
theorem hkrScaledProjection_tensor (n : ℕ) (a : Fin (n + 1) → A) :
    hkrScaledProjection R A n (tensor R A n a) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ •
        a 0 • exteriorPower.ιMulti A n (fun i ↦ KaehlerDifferential.D R A (a i.succ)) := by
  rw [hkrScaledProjection_apply, hkrProjection_tensor]

/-- `μ_n` of an antisymmetrized chain is the corresponding form:
`μ_n (∑_σ sgn σ • a₀ ⊗ a_σ(1) ⊗ ⋯ ⊗ a_σ(n)) = a₀ da₁ ∧ ⋯ ∧ daₙ`. -/
@[simp]
theorem hkrScaledProjection_antisymmetrizedChain (n : ℕ) (a₀ : A) (a : Fin n → A) :
    hkrScaledProjection R A n (antisymmetrizedChain R A n a₀ a) =
      a₀ • exteriorPower.ιMulti A n (fun i ↦ KaehlerDifferential.D R A (a i)) := by
  rw [hkrScaledProjection_apply, hkrProjection_antisymmetrizedChain,
    TauCeti.algebraMap_inv_natCast_smul_nsmul (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- **`μ_n` kills Hochschild boundaries**: `μ_n ∘ b = 0`. -/
@[simp]
theorem hkrScaledProjection_comp_b (n : ℕ) : hkrScaledProjection R A n ∘ₗ b R A n = 0 := by
  rw [hkrScaledProjection, LinearMap.smul_comp, hkrProjection_comp_b, smul_zero]

/-- **`μ` intertwines Connes' operator with the de Rham differential**:
`μ_{n+1} ∘ B = d ∘ μ_n` on normalized chains. -/
@[simp]
theorem hkrScaledProjection_B (n : ℕ) (x : normalizedHochschildChains R A n) :
    hkrScaledProjection R A (n + 1) (B R A n x) =
      TauCeti.DeRham.d R A n (hkrScaledProjection R A n x) := by
  -- `1 / (n + 1)! = (1 / n!) (1 / (n + 1))`, and `1 / (n + 1)` cancels the factor `n + 1`.
  have h : ((n + 1).factorial : ℚ)⁻¹ = (n.factorial : ℚ)⁻¹ * ((n + 1 : ℕ) : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
  rw [hkrScaledProjection_apply, hkrProjection_B, h, map_mul, mul_smul,
    TauCeti.algebraMap_inv_natCast_smul_nsmul (Nat.cast_ne_zero.2 n.succ_ne_zero),
    hkrScaledProjection_apply, LinearMap.map_smul_of_tower]

/-- `μ_{n+1} ∘ B = d ∘ μ_n`, as an equality of linear maps. -/
theorem hkrScaledProjection_comp_B (n : ℕ) :
    hkrScaledProjection R A (n + 1) ∘ₗ B R A n =
      (TauCeti.DeRham.d R A n).restrictScalars R ∘ₗ hkrScaledProjection R A n :=
  LinearMap.ext (hkrScaledProjection_B R A n)

section Homology

/-- The scaled HKR projection `μ_n = π_n / n!` on normalized Hochschild homology. -/
def hkrHomologyScaledProjection (n : ℕ) :
    (chainComplex R A).homology n →ₗ[R] ⋀[A]^n (Ω[A⁄R]) :=
  algebraMap ℚ R (n.factorial : ℚ)⁻¹ • hkrHomologyProjection R A n

/-- On homology, `μ_n x` is `1 / n!` times the HKR projection `π_n x`. -/
theorem hkrHomologyScaledProjection_apply (n : ℕ) (x : (chainComplex R A).homology n) :
    hkrHomologyScaledProjection R A n x =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ • hkrHomologyProjection R A n x := by
  rw [hkrHomologyScaledProjection, LinearMap.smul_apply]

/-- `n! • μ_n = π_n` on homology. -/
theorem factorial_smul_hkrHomologyScaledProjection (n : ℕ)
    (x : (chainComplex R A).homology n) :
    n.factorial • hkrHomologyScaledProjection R A n x = hkrHomologyProjection R A n x := by
  rw [hkrHomologyScaledProjection_apply,
    TauCeti.nsmul_algebraMap_inv_natCast_smul (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- `μ_n` on the class of a cycle is `μ_n` of the cycle. -/
@[simp]
theorem hkrHomologyScaledProjection_homologyπ (n : ℕ) (z : (chainComplex R A).cycles n) :
    hkrHomologyScaledProjection R A n ((chainComplex R A).homologyπ n z) =
      hkrScaledProjection R A n
        ((chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z)) := by
  rw [hkrHomologyScaledProjection_apply, hkrHomologyProjection_homologyπ,
    hkrScaledProjection_apply]

/-- `μ_n` of an antisymmetrized class is the corresponding form:
`μ_n [∑_σ sgn σ • a₀ ⊗ a_σ(1) ⊗ ⋯ ⊗ a_σ(n)] = a₀ da₁ ∧ ⋯ ∧ daₙ`. -/
@[simp]
theorem hkrHomologyScaledProjection_antisymmetrizedClass (n : ℕ) (a₀ : A) (a : Fin n → A) :
    hkrHomologyScaledProjection R A n (antisymmetrizedClass R A n a₀ a) =
      a₀ • exteriorPower.ιMulti A n (fun i ↦ KaehlerDifferential.D R A (a i)) := by
  rw [hkrHomologyScaledProjection_apply, hkrHomologyProjection_antisymmetrizedClass,
    TauCeti.algebraMap_inv_natCast_smul_nsmul (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- **`μ_n` is a retraction of the antisymmetrization map**: `μ_n ∘ ε_n = id`. -/
@[simp]
theorem hkrHomologyScaledProjection_hkrAntisymmetrization (n : ℕ) (ω : ⋀[A]^n (Ω[A⁄R])) :
    hkrHomologyScaledProjection R A n (hkrAntisymmetrization R A n ω) = ω := by
  rw [hkrHomologyScaledProjection_apply, hkrHomologyProjection_hkrAntisymmetrization,
    TauCeti.algebraMap_inv_natCast_smul_nsmul (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- `μ_n` is a left inverse of the antisymmetrization map `ε_n`. -/
theorem leftInverse_hkrHomologyScaledProjection (n : ℕ) :
    LeftInverse (hkrHomologyScaledProjection R A n) (hkrAntisymmetrization R A n) :=
  hkrHomologyScaledProjection_hkrAntisymmetrization R A n

/-- `μ_n` is surjective on Hochschild homology. -/
theorem hkrHomologyScaledProjection_surjective (n : ℕ) :
    Surjective (hkrHomologyScaledProjection R A n) :=
  (leftInverse_hkrHomologyScaledProjection R A n).surjective

/-- `μ_n` is bijective on Hochschild homology exactly when the antisymmetrization map `ε_n` is,
since it is a retraction of `ε_n`. -/
theorem hkrHomologyScaledProjection_bijective_iff (n : ℕ) :
    Bijective (hkrHomologyScaledProjection R A n) ↔ Bijective (hkrAntisymmetrization R A n) := by
  have h : Bijective (hkrHomologyScaledProjection R A n ∘ hkrAntisymmetrization R A n) := by
    rw [(leftInverse_hkrHomologyScaledProjection R A n).comp_eq_id]
    exact bijective_id
  exact ⟨fun hμ ↦ (Bijective.of_comp_iff' hμ _).1 h, fun hε ↦ (Bijective.of_comp_iff _ hε).1 h⟩

/-- **`μ` intertwines Connes' operator with the de Rham differential on homology**:
`μ_{n+1} ∘ B = d ∘ μ_n` on normalized Hochschild homology. -/
@[simp]
theorem hkrHomologyScaledProjection_homologyB (n : ℕ) (x : (chainComplex R A).homology n) :
    hkrHomologyScaledProjection R A (n + 1) (homologyB R A n x) =
      TauCeti.DeRham.d R A n (hkrHomologyScaledProjection R A n x) := by
  obtain ⟨z, rfl⟩ := (chainComplex R A).moduleCat_homologyπ_surjective n x
  rw [homologyB_homologyπ, hkrHomologyScaledProjection_homologyπ,
    hkrHomologyScaledProjection_homologyπ, iCycles_cyclesB, hkrScaledProjection_B]

end Homology

variable {R} in
/-- **Naturality of the scaled HKR projection** on chains: `μ_n (f x) = f^* (μ_n x)`. -/
@[simp]
theorem hkrScaledProjection_map {A A' : Type*} [CommRing A] [CommRing A'] [Algebra R A]
    [Algebra R A'] (f : A →ₐ[R] A') (n : ℕ) (x : normalizedHochschildChains R A n) :
    hkrScaledProjection R A' n (map f n x) =
      TauCeti.DeRham.pullback f n (hkrScaledProjection R A n x) := by
  rw [hkrScaledProjection_apply, hkrProjection_map, hkrScaledProjection_apply,
    TauCeti.DeRham.pullback_base_smul]

end TauCeti.normalizedHochschildChains
