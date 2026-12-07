/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Dominant
public import TauCeti.RepresentationTheory.Smooth.Exponent
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.RepresentationTheory.Iwahori.Basic

/-!
# Transvection invariance and diagonal weights on permutation translates

Let `K` be a field with valuation subring `A`, `m` a finite linear order, and `I₁ ⊆ GL_m(K)` the
image of `TauCeti.iwahoriOne m A`. For an `R`-linear representation `ρ` of `GL_m(K)` on `V`, this
file proves transvection invariance on swapped permutation translates and diagonal-weight
compatibility on permutation translates `ρ (permutationGL σ⁻¹) x` used when exchanging adjacent
roots of pro-`p` Iwahori exponents:

* `Representation.apply_transvectionUnit_permutationGL_mul_swap_inv_eq`: if `x ∈ V^{I₁}` and
  `permutationGL (swap (σ i) (σ j))` scales `x`, then `ρ (permutationGL (σ * swap i j)⁻¹) x` is
  fixed by every transvection `x_{ab}(r)` (`r ∈ K`) with `A.valuation r < 1`, or with
  `A.valuation r ≤ 1` and `σ a < σ b` or `(σ * swap i j) a < (σ * swap i j) b`.
* `Representation.IsExponent.smul_map_permutationGL_inv_eq`: for an exponent `ℓ` at `I₁` with
  character `ξ` and a vector `x` on which `A.unitDiag (d ∘ ⇑σ⁻¹)` acts by `c`,
  `ξ (A.unitDiag d) • ℓ (ρ (permutationGL σ⁻¹) x) = c • ℓ (ρ (permutationGL σ⁻¹) x)`.
* `Representation.IsExponent.apply_unitDiag_eq_or_map_permutationGL_inv_eq_zero` and
  `Representation.IsExponent.apply_unitDiag_mulSingle_eq_or_map_permutationGL_inv_eq_zero`:
  assuming `[NoZeroSMulDivisors R W]`, either `ξ (A.unitDiag d) = c` (respectively
  `ξ (A.unitDiag (Pi.mulSingle b ε)) = c`) or `ℓ (ρ (permutationGL σ⁻¹) x) = 0`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/LocalGL/Iwahori/SortedExponents.lean`
  (`New.IsExponent.apply_mulSingle_eq_or_apply_permGL_inv_eq_zero`,
  `New.transvectionGL_apply_permGL_swap_inv_eq`), generalized to arbitrary commutative coefficient
  rings `R`, finite linear orders `m`, arbitrary valuation subrings `A`, and arbitrary `r : K`
  satisfying the valuation bound.
-/

public section

open Matrix TauCeti

namespace Representation

section TransvectionInvariance

variable {R K V : Type*} [CommRing R] [Field K] {A : ValuationSubring K}
  {m : Type*} [Fintype m] [LinearOrder m] [AddCommGroup V] [Module R V]
  {ρ : Representation R (GL m K) V}

/-- If `x ∈ V^{I₁}` and `permutationGL (swap (σ i) (σ j))` scales `x` by `c`, then
`ρ (permutationGL (σ * swap i j)⁻¹) x` is fixed by every transvection `x_{ab}(r)` (`r ∈ K`) with
`A.valuation r < 1`, or with `A.valuation r ≤ 1` and `σ a < σ b` or
`(σ * swap i j) a < (σ * swap i j) b`. -/
theorem apply_transvectionUnit_permutationGL_mul_swap_inv_eq {x : V}
    (hx : x ∈ invariants (ρ.comp ((iwahoriOne m A).map
      (GeneralLinearGroup.map (algebraMap A K))).subtype))
    {i j a b : m} (hab : a ≠ b) {σ : Equiv.Perm m} {c : R}
    (hc : ρ (permutationGL (Equiv.swap (σ i) (σ j))) x = c • x) {r : K}
    (hr : A.valuation r < 1 ∨
      (A.valuation r ≤ 1 ∧ (σ a < σ b ∨ (σ * Equiv.swap i j) a < (σ * Equiv.swap i j) b))) :
    ρ (transvectionUnit hab r) (ρ (permutationGL (σ * Equiv.swap i j)⁻¹) x) =
      ρ (permutationGL (σ * Equiv.swap i j)⁻¹) x := by
  rcases hr with hlt | ⟨hle, h₁ | h₂⟩
  · exact transvectionUnit_apply_permutationGL_inv_eq ρ hx hab (Or.inl hlt)
  · have hperm : (σ * Equiv.swap i j)⁻¹ = σ⁻¹ * Equiv.swap (σ i) (σ j) := by
      rw [Equiv.mul_swap_eq_swap_mul, _root_.mul_inv_rev, Equiv.swap_inv]
    rw [hperm, map_mul, map_mul, mul_apply_eq_comp, hc, map_smul, map_smul,
      transvectionUnit_apply_permutationGL_inv_eq ρ hx hab (Or.inr ⟨hle, h₁⟩)]
  · exact transvectionUnit_apply_permutationGL_inv_eq ρ hx hab (Or.inr ⟨hle, h₂⟩)

end TransvectionInvariance

section DiagonalWeight

variable {R K V W : Type*} [CommRing R] [Field K] {A : ValuationSubring K}
  {m : Type*} [Fintype m] [LinearOrder m]
  [TopologicalSpace (GL m K)] [SeparatelyContinuousMul (GL m K)]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  [CompactSpace ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))]
  {hI : HasUnitProOrder R ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))}
  {ξ : A.valuation.dominantDiagSubmonoid m →* R} {ℓ : V →ₗ[R] W} {x : V}

/-- If `A.unitDiag (d ∘ ⇑σ⁻¹)` acts on `x` by `c`, then
`ξ (A.unitDiag d) • ℓ (ρ (permutationGL σ⁻¹) x) = c • ℓ (ρ (permutationGL σ⁻¹) x)`. -/
theorem IsExponent.smul_map_permutationGL_inv_eq (hℓ : ρ.IsExponent _ hI _ ξ ℓ)
    {d : m → Aˣ} {σ : Equiv.Perm m} {c : R}
    (hx : ρ (A.unitDiag (d ∘ ⇑σ⁻¹) : GL m K) x = c • x) :
    ξ (A.unitDiag d) • ℓ (ρ (permutationGL σ⁻¹) x) = c • ℓ (ρ (permutationGL σ⁻¹) x) := by
  refine hℓ.smul_map_apply_eq_of_conj_mem (t := A.unitDiag d) (g := permutationGL σ⁻¹)
    (s := (A.unitDiag (d ∘ ⇑σ⁻¹) : GL m K)) (fun k hk ↦ by
      rw [ValuationSubring.unitDiag_coe]
      exact ((diagGL_mem_normalizer_map_iwahoriOne_iff (A := A)).mpr
        (fun _ _ ↦ by simp) k).mp hk) ?_ hx
  simpa [ValuationSubring.unitDiag_coe] using
    diagGL_mul_permutationGL (k := K) σ⁻¹ (fun i ↦ Units.map (algebraMap A K) (d i))

/-- Under `[NoZeroSMulDivisors R W]`, if `A.unitDiag (d ∘ ⇑σ⁻¹)` acts on `x` by `c`, then
either `ξ (A.unitDiag d) = c` or `ℓ (ρ (permutationGL σ⁻¹) x) = 0`. -/
theorem IsExponent.apply_unitDiag_eq_or_map_permutationGL_inv_eq_zero [NoZeroSMulDivisors R W]
    (hℓ : ρ.IsExponent _ hI _ ξ ℓ) {d : m → Aˣ} {σ : Equiv.Perm m} {c : R}
    (hx : ρ (A.unitDiag (d ∘ ⇑σ⁻¹) : GL m K) x = c • x) :
    ξ (A.unitDiag d) = c ∨ ℓ (ρ (permutationGL σ⁻¹) x) = 0 :=
  hℓ.apply_eq_or_map_apply_eq_zero_of_conj_mem (t := A.unitDiag d) (g := permutationGL σ⁻¹)
    (s := (A.unitDiag (d ∘ ⇑σ⁻¹) : GL m K)) (fun k hk ↦ by
      rw [ValuationSubring.unitDiag_coe]
      exact ((diagGL_mem_normalizer_map_iwahoriOne_iff (A := A)).mpr
        (fun _ _ ↦ by simp) k).mp hk)
    (by simpa [ValuationSubring.unitDiag_coe] using
      diagGL_mul_permutationGL (k := K) σ⁻¹ (fun i ↦ Units.map (algebraMap A K) (d i))) hx

/-- Single-coordinate specialization of
`Representation.IsExponent.apply_unitDiag_eq_or_map_permutationGL_inv_eq_zero`. -/
theorem IsExponent.apply_unitDiag_mulSingle_eq_or_map_permutationGL_inv_eq_zero
    [NoZeroSMulDivisors R W] (hℓ : ρ.IsExponent _ hI _ ξ ℓ)
    {b : m} {ε : Aˣ} {σ : Equiv.Perm m} {c : R}
    (hx : ρ (A.unitDiag (Pi.mulSingle (σ b) ε) : GL m K) x = c • x) :
    ξ (A.unitDiag (Pi.mulSingle b ε)) = c ∨ ℓ (ρ (permutationGL σ⁻¹) x) = 0 :=
  hℓ.apply_unitDiag_eq_or_map_permutationGL_inv_eq_zero (d := Pi.mulSingle b ε) (σ := σ)
    (by simpa [Pi.mulSingle_comp_equiv] using hx)

end DiagonalWeight

end Representation
