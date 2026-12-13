/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Dominant
public import TauCeti.RepresentationTheory.Smooth.Exponent
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

/-!
# Diagonal weights on permutation translates for pro-`p` Iwahori exponents

Let `K` be a field with valuation subring `A`, `m` a finite linear order, and `I₁ ⊆ GL_m(K)` the
image of `TauCeti.iwahoriOne m A`. For a smooth `R`-linear representation `ρ` of `GL_m(K)` on `V`
and an exponent `ℓ : V →ₗ[R] W` at `I₁` with character `ξ`, this file proves diagonal-weight
compatibility on permutation translates `ρ (permutationGL σ⁻¹) x` used when exchanging adjacent
roots of pro-`p` Iwahori exponents:

* `Representation.IsExponent.smul_map_apply_permutationGL_inv_eq`: if `A.unitDiag (d ∘ ⇑σ⁻¹)` acts
  on `x` by `c`, then
  `ξ (A.unitDiag d) • ℓ (ρ (permutationGL σ⁻¹) x) = c • ℓ (ρ (permutationGL σ⁻¹) x)`.
* `Representation.IsExponent.apply_unitDiag_eq_or_map_apply_permutationGL_inv_eq_zero` and
  `Representation.IsExponent.apply_unitDiag_mulSingle_eq_or_map_apply_permutationGL_inv_eq_zero`:
  assuming `[NoZeroSMulDivisors R W]`, either `ξ (A.unitDiag d) = c` (respectively
  `ξ (A.unitDiag (Pi.mulSingle b ε)) = c`) or `ℓ (ρ (permutationGL σ⁻¹) x) = 0`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/LocalGL/Iwahori/SortedExponents.lean`
  (`New.IsExponent.apply_mulSingle_eq_or_apply_permGL_inv_eq_zero`), generalized to arbitrary
  commutative coefficient rings `R`, finite linear orders `m`, and arbitrary valuation subrings `A`.
-/

public section

open Matrix TauCeti

namespace Representation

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
theorem IsExponent.smul_map_apply_permutationGL_inv_eq (hℓ : ρ.IsExponent _ hI _ ξ ℓ)
    {d : m → Aˣ} {σ : Equiv.Perm m} {c : R}
    (hx : ρ (A.unitDiag (d ∘ ⇑σ⁻¹) : GL m K) x = c • x) :
    ξ (A.unitDiag d) • ℓ (ρ (permutationGL σ⁻¹) x) = c • ℓ (ρ (permutationGL σ⁻¹) x) :=
  hℓ.smul_map_apply_eq_of_conj_mem (t := A.unitDiag d) (g := permutationGL σ⁻¹)
    (s := (A.unitDiag (d ∘ ⇑σ⁻¹) : GL m K))
    (fun k hk ↦
      (Subgroup.mem_normalizer_iff.mp (A.unitDiag_mem_normalizer_map_iwahoriOne d) k).mp hk)
    (A.unitDiag_mul_permutationGL d σ⁻¹) hx

/-- Under `[NoZeroSMulDivisors R W]`, if `A.unitDiag (d ∘ ⇑σ⁻¹)` acts on `x` by `c`, then
either `ξ (A.unitDiag d) = c` or `ℓ (ρ (permutationGL σ⁻¹) x) = 0`. -/
theorem IsExponent.apply_unitDiag_eq_or_map_apply_permutationGL_inv_eq_zero [NoZeroSMulDivisors R W]
    (hℓ : ρ.IsExponent _ hI _ ξ ℓ) {d : m → Aˣ} {σ : Equiv.Perm m} {c : R}
    (hx : ρ (A.unitDiag (d ∘ ⇑σ⁻¹) : GL m K) x = c • x) :
    ξ (A.unitDiag d) = c ∨ ℓ (ρ (permutationGL σ⁻¹) x) = 0 :=
  hℓ.apply_eq_or_map_apply_eq_zero_of_conj_mem (t := A.unitDiag d) (g := permutationGL σ⁻¹)
    (s := (A.unitDiag (d ∘ ⇑σ⁻¹) : GL m K))
    (fun k hk ↦
      (Subgroup.mem_normalizer_iff.mp (A.unitDiag_mem_normalizer_map_iwahoriOne d) k).mp hk)
    (A.unitDiag_mul_permutationGL d σ⁻¹) hx

/-- Single-coordinate specialization of
`Representation.IsExponent.apply_unitDiag_eq_or_map_apply_permutationGL_inv_eq_zero`. -/
theorem IsExponent.apply_unitDiag_mulSingle_eq_or_map_apply_permutationGL_inv_eq_zero
    [NoZeroSMulDivisors R W] (hℓ : ρ.IsExponent _ hI _ ξ ℓ)
    {b : m} {ε : Aˣ} {σ : Equiv.Perm m} {c : R}
    (hx : ρ (A.unitDiag (Pi.mulSingle (σ b) ε) : GL m K) x = c • x) :
    ξ (A.unitDiag (Pi.mulSingle b ε)) = c ∨ ℓ (ρ (permutationGL σ⁻¹) x) = 0 :=
  hℓ.apply_unitDiag_eq_or_map_apply_permutationGL_inv_eq_zero (d := Pi.mulSingle b ε) (σ := σ)
    (by simpa [Pi.mulSingle_comp_equiv] using hx)

end DiagonalWeight

end Representation
