/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusCharacter
public import TauCeti.RepresentationTheory.Smooth.Iwahori.MonomialTranslate

/-!
# Single-coordinate uniformizer shifts on parahoric-fixed vectors for Iwahori exponents

Let `K` be a valued field with valuation subring `𝒪` and maximal ideal `𝔪`, `m` a finite linear
order, and `I₁ ⊆ GL_m(K)` the image of `TauCeti.iwahoriOne m 𝒪`. Let `ϖ : Kˣ` satisfy
`𝒪.valuation (ϖ : K) ≤ 1` and `𝒪.valuation x ≤ 𝒪.valuation (ϖ : K)` for every `x : K` with
`𝒪.valuation x < 1` (e.g. a uniformizer in the discrete case).

For a smooth `R`-linear representation `ρ` of `GL_m(K)` and a pro-`p` Iwahori exponent
`ℓ : V →ₗ[R] W` whose character `ξ` on `T⁺` extends to `ξ' : (m → Kˣ) →* R`, applying
`Representation.IsExponent.map_apply_diagGL_mul_permutationGL` evaluates single-coordinate shifts
by `ϖ⁻¹` and `ϖ` on vectors fixed by congruence-`1` elements of `TauCeti.parahoricSubgroup τ 𝔪`:

* `Representation.IsExponent.map_apply_permutationGL_diagGL_mulSingle_inv`: if `τ m₀ ≤ τ a`
  whenever `σ m₀ < σ a` (e.g. `P'_{m₀}` where `τ m₀ = ⊥`), then `permutationGL σ` applied to
  `diagGL (Pi.mulSingle m₀ ϖ⁻¹) z` scales `ℓ (ρ (permutationGL σ) z)` by
  `ξ' (Pi.mulSingle (σ m₀) ϖ⁻¹)`.
* `Representation.IsExponent.map_apply_permutationGL_diagGL_mulSingle`: if `τ b ≤ τ r` whenever
  `σ b < σ r`, then `permutationGL σ` applied to `diagGL (Pi.mulSingle r ϖ) z` scales
  `ℓ (ρ (permutationGL σ) z)` by `ξ' (Pi.mulSingle (σ r) ϖ)`.
* `Representation.IsExponent.map_apply_diagGL_mulSingle`: the `σ = 1` case (e.g. `P_{r+1}` with
  `τ a = OrderDual.toDual (max a r)`).
* `Representation.IsExponent.map_apply_permutationGL_diagGL_mulSingle_inv_normalizedTorusChar` and
  `Representation.IsExponent.map_apply_diagGL_mulSingle_normalizedTorusChar`: explicit formulas
  when `ξ'` is `TauCeti.normalizedTorusChar δ θ`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* T. Haines, R. Kottwitz, and A. Prasad, *Iwahori–Hecke algebras*, J. Ramanujan Math. Soc. **25**
  (2010), 113–145.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
  Anthropic PBC): `New.IsExponent.apply_swap_diagGL_mulSingle` in
  `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` and the single-coordinate eigenvalue step of
  `New.IsExponent.apply_partialHecke` in `src/Lib/LocalGL/Iwahori/HeckeDegrees.lean`, generalized
  to any valued field, finite linear order `m`, commutative ring `R`, `R`-module `W`, arbitrary
  permutation `σ`, and arbitrary parahoric weight `τ` satisfying the single-index comparison.
-/

public section

open Matrix TauCeti
open scoped Finset

namespace Representation

variable {R K Γ₀ V W m α : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [Fintype m] [LinearOrder m] [LinearOrder α]
  {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder R
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))}
  {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
  {ℓ : V →ₗ[R] W} {τ : m → α} {z : V} {ϖ : Kˣ}
  (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K))) hI
    ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
  (hz : ∀ g ∈ (TauCeti.parahoricSubgroup τ (IsLocalRing.maximalIdeal
      (Valued.v (R := K)).valuationSubring)).map (GeneralLinearGroup.map (algebraMap _ K)),
    (∀ i : m, (Valued.v (R := K)).valuationSubring.valuation ((g : Matrix m m K) i i - 1) < 1) →
    ρ g z = z)
  (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) ≤ 1)
  (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
    (Valued.v (R := K)).valuationSubring.valuation x ≤
      (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))

include hℓ hz hϖ hϖ_max

section General

variable {ξ' : (m → Kˣ) →* R}
  (hξ : ∀ (t : m → Kˣ)
    (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
    ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ = ξ' t)

include hξ

/-- Evaluating a pro-`p` Iwahori exponent on `permutationGL σ * diagGL (Pi.mulSingle m₀ ϖ⁻¹)`
applied to `z` fixed by congruence-`1` elements of `parahoricSubgroup τ 𝔪`, when `𝒪.valuation ϖ ≤ 1`
is maximal among valuations `< 1` and `τ m₀ ≤ τ a` whenever `σ m₀ < σ a`. -/
theorem IsExponent.map_apply_permutationGL_diagGL_mulSingle_inv
    (σ : Equiv.Perm m) (m₀ : m) (hτ : ∀ a : m, σ m₀ < σ a → τ m₀ ≤ τ a) :
    ℓ (ρ (TauCeti.permutationGL σ) (ρ (TauCeti.diagGL (Pi.mulSingle m₀ ϖ⁻¹)) z)) =
      ξ' (Pi.mulSingle (σ m₀) ϖ⁻¹) • ℓ (ρ (TauCeti.permutationGL σ) z) := by
  have hprod : TauCeti.permutationGL (k := K) σ * TauCeti.diagGL (Pi.mulSingle m₀ ϖ⁻¹) =
      TauCeti.diagGL (Pi.mulSingle (σ m₀) ϖ⁻¹) * TauCeti.permutationGL (k := K) σ := by
    rw [TauCeti.permutationGL_mul_diagGL]; congr 2; funext a
    simp [Pi.mulSingle_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  rw [← mul_apply_eq_comp, ← map_mul, hprod]
  refine hℓ.map_apply_diagGL_mul_permutationGL hξ hz σ (Pi.mulSingle (σ m₀) ϖ⁻¹) fun a b hlt ↦ ?_
  by_cases hb : b = m₀
  · subst hb; refine Or.inr ⟨hτ a hlt, fun x hx ↦ ?_⟩
    simp only [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hlt.ne', Units.val_one, map_one,
      Units.val_inv_eq_inv_val, map_inv₀]
    rw [mul_inv_le_iff₀ (pos_iff_ne_zero.mpr (by simp)), one_mul]; exact hϖ_max x hx
  · left; rw [Pi.mulSingle_eq_of_ne (fun h ↦ hb (σ.injective h)), Units.val_one, map_one]
    by_cases ha : a = m₀
    · subst ha; rw [Pi.mulSingle_eq_same, Units.val_inv_eq_inv_val, map_inv₀]
      exact (one_le_inv₀ (pos_iff_ne_zero.mpr (by simp))).mpr hϖ
    · rw [Pi.mulSingle_eq_of_ne (fun h ↦ ha (σ.injective h)), Units.val_one, map_one]

/-- Evaluating a pro-`p` Iwahori exponent on `permutationGL σ * diagGL (Pi.mulSingle r ϖ)` applied
to `z` fixed by congruence-`1` elements of `parahoricSubgroup τ 𝔪`, when `𝒪.valuation ϖ ≤ 1` is
maximal among valuations `< 1` and `τ b ≤ τ r` whenever `σ b < σ r`. -/
theorem IsExponent.map_apply_permutationGL_diagGL_mulSingle
    (σ : Equiv.Perm m) (r : m) (hτ : ∀ b : m, σ b < σ r → τ b ≤ τ r) :
    ℓ (ρ (TauCeti.permutationGL σ) (ρ (TauCeti.diagGL (Pi.mulSingle r ϖ)) z)) =
      ξ' (Pi.mulSingle (σ r) ϖ) • ℓ (ρ (TauCeti.permutationGL σ) z) := by
  have hprod : TauCeti.permutationGL (k := K) σ * TauCeti.diagGL (Pi.mulSingle r ϖ) =
      TauCeti.diagGL (Pi.mulSingle (σ r) ϖ) * TauCeti.permutationGL (k := K) σ := by
    rw [TauCeti.permutationGL_mul_diagGL]; congr 2; funext a
    simp [Pi.mulSingle_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  rw [← mul_apply_eq_comp, ← map_mul, hprod]
  refine hℓ.map_apply_diagGL_mul_permutationGL hξ hz σ (Pi.mulSingle (σ r) ϖ) fun a b hlt ↦ ?_
  by_cases ha : a = r
  · subst ha; refine Or.inr ⟨hτ b hlt, fun x hx ↦ ?_⟩
    simpa [Pi.mulSingle_eq_of_ne hlt.ne, Pi.mulSingle_eq_same] using hϖ_max x hx
  · left; rw [Pi.mulSingle_eq_of_ne (fun h ↦ ha (σ.injective h)), Units.val_one, map_one]
    by_cases hb : b = r
    · subst hb; simpa [Pi.mulSingle_eq_same] using hϖ
    · rw [Pi.mulSingle_eq_of_ne (fun h ↦ hb (σ.injective h)), Units.val_one, map_one]

/-- Evaluating a pro-`p` Iwahori exponent on `diagGL (Pi.mulSingle r ϖ)` applied to `z` fixed by
congruence-`1` elements of `parahoricSubgroup τ 𝔪`, when `𝒪.valuation ϖ ≤ 1` is maximal among
valuations `< 1` and `τ b ≤ τ r` for all `b < r`. -/
theorem IsExponent.map_apply_diagGL_mulSingle (r : m) (hτ : ∀ b : m, b < r → τ b ≤ τ r) :
    ℓ (ρ (TauCeti.diagGL (Pi.mulSingle r ϖ)) z) = ξ' (Pi.mulSingle r ϖ) • ℓ z := by
  simpa using hℓ.map_apply_permutationGL_diagGL_mulSingle hz hϖ hϖ_max hξ 1 r hτ

end General

section NormalizedTorusChar

variable (δ : Kˣ →* Rˣ) (θ : m → Kˣ →* Rˣ)
  (hξ : ∀ (t : m → Kˣ)
    (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
    ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
      ((TauCeti.normalizedTorusChar δ θ t : Rˣ) : R))

include hξ

/-- Specialization of `IsExponent.map_apply_permutationGL_diagGL_mulSingle_inv` to a
modulus-normalized torus character `TauCeti.normalizedTorusChar δ θ`. -/
theorem IsExponent.map_apply_permutationGL_diagGL_mulSingle_inv_normalizedTorusChar
    (σ : Equiv.Perm m) (m₀ : m) (hτ : ∀ a : m, σ m₀ < σ a → τ m₀ ≤ τ a) :
    ℓ (ρ (TauCeti.permutationGL σ) (ρ (TauCeti.diagGL (Pi.mulSingle m₀ ϖ⁻¹)) z)) =
      ((θ (σ m₀) ϖ⁻¹ * δ ϖ⁻¹ ^ #(Finset.univ.filter (σ m₀ < ·)) : Rˣ) : R) •
        ℓ (ρ (TauCeti.permutationGL σ) z) := by
  rw [hℓ.map_apply_permutationGL_diagGL_mulSingle_inv hz hϖ hϖ_max
      (ξ' := (Units.coeHom R).comp (TauCeti.normalizedTorusChar δ θ)) hξ σ m₀ hτ,
    MonoidHom.comp_apply, Units.coeHom_apply, TauCeti.normalizedTorusChar_mulSingle]

/-- Specialization of `IsExponent.map_apply_diagGL_mulSingle` to a modulus-normalized torus
character `TauCeti.normalizedTorusChar δ θ`. -/
theorem IsExponent.map_apply_diagGL_mulSingle_normalizedTorusChar
    (r : m) (hτ : ∀ b : m, b < r → τ b ≤ τ r) :
    ℓ (ρ (TauCeti.diagGL (Pi.mulSingle r ϖ)) z) =
      ((θ r ϖ * δ ϖ ^ #(Finset.univ.filter (r < ·)) : Rˣ) : R) • ℓ z := by
  rw [hℓ.map_apply_diagGL_mulSingle hz hϖ hϖ_max
      (ξ' := (Units.coeHom R).comp (TauCeti.normalizedTorusChar δ θ)) hξ r hτ,
    MonoidHom.comp_apply, Units.coeHom_apply, TauCeti.normalizedTorusChar_mulSingle]

end NormalizedTorusChar

end Representation
