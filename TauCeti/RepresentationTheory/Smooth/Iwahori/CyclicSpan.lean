/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.Action
public import TauCeti.RepresentationTheory.Smooth.Iwahori.MonomialTranslate
public import TauCeti.RepresentationTheory.Subrepresentation

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Parahoric.Conj
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import TauCeti.RepresentationTheory.Smooth.Exponent.CyclicSpan

/-!
# Cyclic-span nonvanishing for pro-`p` Iwahori exponents of `GL_m(K)`

Let `K` be a valued field with valuation subring `𝒪` and `[MulArchimedean 𝒪.ValueGroupˣ]`, `m` a
finite linear order, and `I₁ ⊆ GL_m(K)` the image of `iwahoriOne m 𝒪`. For a smooth `R`-linear
representation `ρ` of `GL_m(K)` with `I₁` compact of invertible pro-order and an exponent
`ℓ : V →ₗ[R] W` at `I₁` for a character `ξ` of `T⁺` extending to `ξ' : (m → Kˣ) →* R`:

* `Representation.IsExponent.map_apply_permutationGL_eq_zero_of_map_eq_zero`: under
  `[NoZeroSMulDivisors R W]`, vanishing of `ℓ` on a permutation translate `ρ (permutationGL σ) x`
  of a unit-diagonal eigenvector `x` when `ℓ x = 0`.
* `Representation.IsExponent.eventually_map_apply_diagGL_pow_eq_zero`: for each
  `z ∈ ρ.cyclicSubrepresentation x`, `ℓ (ρ (diagGL (s ^ n)) z) = 0` for all sufficiently large `n`.
* `Representation.IsExponent.map_eq_zero_of_mem_cyclicSubrepresentation_iwahoriOne`: vanishing of
  `ℓ` on `ρ.cyclicSubrepresentation x` when `ℓ` vanishes on all permutation translates of `x`.
* `Representation.IsExponent.map_ne_zero_of_ne_zero_on_cyclicSubrepresentation_iwahoriOne`: under
  `[NoZeroSMulDivisors R W]`, an exponent nonzero on `ρ.cyclicSubrepresentation x` is already
  nonzero at `x`.

The last three results are obtained by instantiating the general cyclic-span theorems in
`TauCeti.RepresentationTheory.Smooth.Exponent.CyclicSpan` with
`TauCeti.exists_contracting_decomposition_iwahoriOne`.

## References

* W. Casselman, *Introduction to admissible representations of `p`-adic groups*, notes.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/LocalGL/Iwahori/SortedExponents.lean` (`eventually_apply_diagGL_pow_eq_zero` and
  `apply_ne_zero_of_ne_zero_on_cyclicSpan`), generalized to `[MulArchimedean 𝒪.ValueGroupˣ]`,
  finite linear orders `m`, commutative rings `R`, and `R`-modules `W`. -/

public section

open Filter Matrix TauCeti

namespace Representation

variable {R K Γ₀ V W m : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [Fintype m] [LinearOrder m] {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder R ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))}
  {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
  {ℓ : V →ₗ[R] W} {x : V} (hℓ : ρ.IsExponent _ hI _ ξ ℓ)

include hℓ

/-- Under `[NoZeroSMulDivisors R W]`, if `x` is an eigenvector for single-coordinate integral unit
diagonals with eigencharacter `ξ`, `σ` scales `x` whenever `σ` preserves `ξ` on those diagonals,
and `ℓ x = 0`, then `ℓ` vanishes on the permutation translate `ρ (permutationGL σ) x`. -/
theorem IsExponent.map_apply_permutationGL_eq_zero_of_map_eq_zero [NoZeroSMulDivisors R W]
    (hτ : ∀ (i : m) (ε : (Valued.v (R := K)).valuationSubringˣ),
      ρ ((Valued.v (R := K)).valuationSubring.unitDiag (Pi.mulSingle i ε) : GL m K) x =
        ξ ((Valued.v (R := K)).valuationSubring.unitDiag (Pi.mulSingle i ε)) • x)
    (σ : Equiv.Perm m)
    (hP : (∀ (i : m) (ε : (Valued.v (R := K)).valuationSubringˣ),
        ξ ((Valued.v (R := K)).valuationSubring.unitDiag (Pi.mulSingle i ε)) =
          ξ ((Valued.v (R := K)).valuationSubring.unitDiag (Pi.mulSingle (σ i) ε))) →
      ∃ c : R, ρ (TauCeti.permutationGL σ) x = c • x)
    (hlx : ℓ x = 0) : ℓ (ρ (TauCeti.permutationGL σ) x) = 0 := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  by_contra hne
  have hσ (i : m) (ε : 𝒪ˣ) :
      ξ (𝒪.unitDiag (Pi.mulSingle i ε)) = ξ (𝒪.unitDiag (Pi.mulSingle (σ i) ε)) := by
    have hcomm : (𝒪.unitDiag (Pi.mulSingle (σ i) ε) : GL m K) * permutationGL σ =
        permutationGL σ * (𝒪.unitDiag (Pi.mulSingle i ε) : GL m K) := by
      rw [ValuationSubring.unitDiag_coe, ValuationSubring.unitDiag_coe]
      convert (permutationGL_mul_diagGL_mulSingle σ i
        (Units.map (algebraMap 𝒪 K).toMonoidHom ε)).symm using 2 <;>
        exact congrArg diagGL (funext fun j ↦ by simp only [Pi.mulSingle_apply]; split_ifs <;> simp)
    exact (hℓ.apply_eq_or_map_apply_eq_zero_of_conj_mem (t := 𝒪.unitDiag (Pi.mulSingle (σ i) ε))
      (fun c hc ↦ by
        rw [ValuationSubring.unitDiag_coe]
        exact ((diagGL_mem_normalizer_map_iwahoriOne_iff (A := 𝒪)).mpr
          (fun _ _ ↦ by simp) c).mp hc)
      hcomm (hτ i ε)).resolve_right hne |>.symm
  obtain ⟨c, hc⟩ := hP hσ
  exact hne (by rw [hc, map_smul, hlx, smul_zero])

private theorem map_apply_dominant_mul_permutationGL_eq_zero
    {ξ' : (m → Kˣ) →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ = ξ' t)
    (hx : x ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    {t : GL m K} (ht : t ∈ (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m)
    {w : GL m K} (hw : w ∈ Set.range (fun σ : Equiv.Perm m ↦ (TauCeti.permutationGL σ : GL m K)))
    (hperm : ℓ (ρ w x) = 0) : ℓ (ρ (t * w) x) = 0 := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  obtain ⟨t', ht', rfl⟩ := (Valuation.mem_dominantDiagSubmonoid_iff _).mp ht
  obtain ⟨σ, rfl⟩ := hw
  have hx_par : ∀ c ∈ (parahoricSubgroup (fun i : m ↦ OrderDual.toDual i)
      (IsLocalRing.maximalIdeal 𝒪)).map (GeneralLinearGroup.map (algebraMap 𝒪 K)),
      (∀ i : m, 𝒪.valuation ((c : Matrix m m K) i i - 1) < 1) → ρ c x = x := fun c hc hcd ↦
    let ⟨h1, hlow, _⟩ := (mem_map_parahoricSubgroup_iff 𝒪).mp hc
    hx ⟨c, (mem_map_iwahoriOne_iff 𝒪).mpr ⟨h1, fun i j hji ↦ hlow i j hji, hcd⟩⟩
  rw [hℓ.map_apply_diagGL_mul_permutationGL hξ hx_par σ t' (fun _ _ hij ↦ Or.inl (ht' hij.le)),
    hperm, smul_zero]

section Archimedean

variable [MulArchimedean ((Valued.v (R := K)).valuationSubring.ValueGroupˣ)]
  {ξ' : (m → Kˣ) →* R} {s : m → Kˣ}
  (hξ : ∀ (t : m → Kˣ)
    (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
    ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ = ξ' t)
  (hx : x ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m
    (Valued.v (R := K)).valuationSubring).map (GeneralLinearGroup.map (algebraMap _ K))).subtype))
  (hs : StrictMono fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (s i : K))

include hξ hx hs

/-- If `x` is `I₁`-fixed, `s` is strictly dominant, and `ℓ` vanishes on all `ρ (permutationGL σ) x`,
then for each `z ∈ ρ.cyclicSubrepresentation x`, `ℓ (ρ (diagGL (s ^ n)) z) = 0` for all
sufficiently large `n`. -/
theorem IsExponent.eventually_map_apply_diagGL_pow_eq_zero
    (hperm : ∀ σ : Equiv.Perm m, ℓ (ρ (TauCeti.permutationGL σ) x) = 0)
    {z : V} (hz : z ∈ ρ.cyclicSubrepresentation x) :
    ∀ᶠ n : ℕ in atTop, ℓ (ρ (TauCeti.diagGL (s ^ n)) z) = 0 := by
  simpa only [map_pow] using
    eventually_map_apply_pow_eq_zero_of_mem_cyclicSubrepresentation
      (fun c hc ↦ hℓ.map_apply_of_mem hc) (fun k hk ↦ hx ⟨k, hk⟩)
      (exists_contracting_decomposition_iwahoriOne (Valued.v (R := K)).valuationSubring hs)
      (fun _ ht _ hw ↦ map_apply_dominant_mul_permutationGL_eq_zero hℓ hξ hx ht hw
        (by obtain ⟨σ, rfl⟩ := hw; exact hperm σ)) hz

/-- If `x` is `I₁`-fixed, `s` is strictly dominant, and `ℓ` vanishes on all `ρ (permutationGL σ) x`,
then `ℓ` vanishes on `ρ.cyclicSubrepresentation x`. -/
theorem IsExponent.map_eq_zero_of_mem_cyclicSubrepresentation_iwahoriOne
    (hperm : ∀ σ : Equiv.Perm m, ℓ (ρ (TauCeti.permutationGL σ) x) = 0)
    {z : V} (hz : z ∈ ρ.cyclicSubrepresentation x) : ℓ z = 0 := by
  let sT : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m :=
    ⟨diagGL s, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr hs.monotone⟩
  have hs_reg : IsSMulRegular W (ξ sT) := by
    rw [hξ s hs.monotone]
    exact ((Group.isUnit s).map ξ').isSMulRegular W
  exact hℓ.map_eq_zero_of_mem_cyclicSubrepresentation (fun k hk ↦ hx ⟨k, hk⟩) hs_reg
    (exists_contracting_decomposition_iwahoriOne (Valued.v (R := K)).valuationSubring hs)
    (fun _ ht _ hw ↦ map_apply_dominant_mul_permutationGL_eq_zero hℓ hξ hx ht hw
      (by obtain ⟨σ, rfl⟩ := hw; exact hperm σ)) hz

/-- **Cyclic-span nonvanishing for pro-`p` Iwahori exponents.** For an `I₁`-fixed unit-diagonal
eigenvector `x` scaled by `ξ`-preserving permutations, strictly dominant `s`, and
`[NoZeroSMulDivisors R W]`, an exponent nonzero on `ρ.cyclicSubrepresentation x` has `ℓ x ≠ 0`. -/
theorem IsExponent.map_ne_zero_of_ne_zero_on_cyclicSubrepresentation_iwahoriOne
    [NoZeroSMulDivisors R W]
    (hτ : ∀ (i : m) (ε : (Valued.v (R := K)).valuationSubringˣ),
      ρ ((Valued.v (R := K)).valuationSubring.unitDiag (Pi.mulSingle i ε) : GL m K) x =
        ξ ((Valued.v (R := K)).valuationSubring.unitDiag (Pi.mulSingle i ε)) • x)
    (hP : ∀ σ : Equiv.Perm m,
      (∀ (i : m) (ε : (Valued.v (R := K)).valuationSubringˣ),
        ξ ((Valued.v (R := K)).valuationSubring.unitDiag (Pi.mulSingle i ε)) =
          ξ ((Valued.v (R := K)).valuationSubring.unitDiag (Pi.mulSingle (σ i) ε))) →
      ∃ c : R, ρ (TauCeti.permutationGL σ) x = c • x)
    {w : V} (hw : w ∈ ρ.cyclicSubrepresentation x) (hw_ne : ℓ w ≠ 0) : ℓ x ≠ 0 :=
  fun hlx ↦ hw_ne (hℓ.map_eq_zero_of_mem_cyclicSubrepresentation_iwahoriOne hξ hx hs
    (fun σ ↦ hℓ.map_apply_permutationGL_eq_zero_of_map_eq_zero hτ σ (hP σ) hlx) hw)

end Archimedean

end Representation
