/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import TauCeti.RepresentationTheory.Smooth.Iwahori.ExponentAction
public import TauCeti.RepresentationTheory.Smooth.Iwahori.MonomialTranslate
public import TauCeti.RepresentationTheory.Subrepresentation

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Localization
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat

/-!
# Cyclic-span nonvanishing for pro-`p` Iwahori exponents of `GL_m(K)`

Let `K` be a valued field with valuation subring `𝒪` and `[MulArchimedean 𝒪.ValueGroupˣ]`, `m` a
finite linear order, and `I₁ ⊆ GL_m(K)` the image of `iwahoriOne m 𝒪`. For a smooth `R`-linear
representation `ρ` of `GL_m(K)` with `I₁` compact of invertible pro-order and an exponent
`ℓ : V →ₗ[R] W` at `I₁` for a character `ξ` of `T⁺` extending to `ξ' : (m → Kˣ) →* R`:

* `IsExponent.map_apply_permutationGL_eq_zero_of_map_eq_zero`: vanishing of `ℓ` on permutation
  translates of a unit-diagonal eigenvector `x` when `ℓ x = 0`.
* `IsExponent.eventually_map_apply_diagGL_pow_eq_zero`: eventual vanishing of
  `ℓ (ρ (diagGL (s ^ n)) z)` on `ρ.cyclicSubrepresentation x` for strictly dominant `s`.
* `IsExponent.map_eq_zero_of_mem_cyclicSubrepresentation`: vanishing of `ℓ` on
  `ρ.cyclicSubrepresentation x` when `ξ' s` acts regularly on `W`.
* `IsExponent.map_ne_zero_of_ne_zero_on_cyclicSubrepresentation`: under `[NoZeroSMulDivisors R W]`
  and `ξ' s ≠ 0`, an exponent nonzero on `ρ.cyclicSubrepresentation x` is already nonzero at `x`.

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

/-- If `x` is an eigenvector for single-coordinate integral unit diagonals with eigencharacter `ξ`,
every permutation preserving `ξ` on those diagonals scales `x`, and `ℓ x = 0`, then `ℓ` vanishes on
every permutation translate `ρ (permutationGL σ) x`. -/
theorem IsExponent.map_apply_permutationGL_eq_zero_of_map_eq_zero [NoZeroSMulDivisors R W]
    (hτ : ∀ (i : m) (ε : (Valued.v (R := K)).valuationSubringˣ),
      ρ ((Valued.v (R := K)).valuationSubring.unitDiag (Pi.mulSingle i ε) : GL m K) x =
        ξ ((Valued.v (R := K)).valuationSubring.unitDiag (Pi.mulSingle i ε)) • x)
    (hP : ∀ σ : Equiv.Perm m,
      (∀ (i : m) (ε : (Valued.v (R := K)).valuationSubringˣ),
        ξ ((Valued.v (R := K)).valuationSubring.unitDiag (Pi.mulSingle i ε)) =
          ξ ((Valued.v (R := K)).valuationSubring.unitDiag (Pi.mulSingle (σ i) ε))) →
      ∃ c : R, ρ (TauCeti.permutationGL σ) x = c • x)
    (hlx : ℓ x = 0) (σ : Equiv.Perm m) : ℓ (ρ (TauCeti.permutationGL σ) x) = 0 := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  by_contra hne
  have hσ (i : m) (ε : 𝒪ˣ) :
      ξ (𝒪.unitDiag (Pi.mulSingle i ε)) = ξ (𝒪.unitDiag (Pi.mulSingle (σ i) ε)) := by
    let d : m → 𝒪ˣ := Pi.mulSingle (σ i) ε
    have hcomm : (𝒪.unitDiag d : GL m K) * permutationGL σ =
        permutationGL σ * (𝒪.unitDiag (Pi.mulSingle i ε) : GL m K) := by
      have hd : d ∘ σ = Pi.mulSingle i ε := by ext j; simp [d, Pi.mulSingle_apply]
      rw [ValuationSubring.unitDiag_coe, ValuationSubring.unitDiag_coe, diagGL_mul_permutationGL,
        ← hd]; rfl
    have hmem : (𝒪.unitDiag d : GL m K) ∈ (iwahori m 𝒪).map
        (GeneralLinearGroup.map (algebraMap 𝒪 K)) :=
      ⟨diagGL d, diagGL_mem_upperTriangularCongruenceSubgroup d,
        by rw [ValuationSubring.unitDiag_coe, map_diagGL]⟩
    have hsub : (ξ (𝒪.unitDiag (Pi.mulSingle i ε)) - ξ (𝒪.unitDiag d)) •
        ℓ (ρ (permutationGL σ) x) = 0 := by
      rw [sub_smul, ← map_smul, ← map_smul, ← hτ i ε, ← mul_apply_eq_comp, ← map_mul, ← hcomm,
        map_mul, mul_apply_eq_comp,
        hℓ.map_apply_of_mem_map_iwahori hmem (d := d) (fun _ ↦ by simp), sub_self]
    exact sub_eq_zero.mp ((eq_zero_or_eq_zero_of_smul_eq_zero hsub).resolve_right hne)
  obtain ⟨c, hc⟩ := hP σ hσ
  exact hne (by rw [hc, map_smul, hlx, smul_zero])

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
then `ℓ (ρ (diagGL (s ^ n)) z) = 0` for all large `n` and all `z ∈ ρ.cyclicSubrepresentation x`. -/
theorem IsExponent.eventually_map_apply_diagGL_pow_eq_zero
    (hperm : ∀ σ : Equiv.Perm m, ℓ (ρ (TauCeti.permutationGL σ) x) = 0)
    {z : V} (hz : z ∈ ρ.cyclicSubrepresentation x) :
    ∀ᶠ n : ℕ in atTop, ℓ (ρ (TauCeti.diagGL (s ^ n)) z) = 0 := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  refine Submodule.span_induction (p := fun z _ ↦ ∀ᶠ n : ℕ in atTop, ℓ (ρ (diagGL (s ^ n)) z) = 0)
    ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by
      filter_upwards [h₁, h₂] with n hn₁ hn₂; rw [map_add, map_add, hn₁, hn₂, add_zero])
    (fun a _ _ h ↦ by filter_upwards [h] with n hn; rw [map_smul, map_smul, hn, smul_zero])
    (mem_cyclicSubrepresentation_iff.mp hz)
  rintro _ ⟨g, rfl⟩
  obtain ⟨u, hu, t, σ, k, hk, rfl⟩ := exists_eq_mul_diagGL_mul_permutationGL_mul 𝒪 g
  obtain ⟨hu_tri, hu_one⟩ := (Matrix.isUpperUnitriangular_iff _).mp
    (UpperUnitriangularGroup.mem_iff.mp hu)
  have hx_par : ∀ c ∈ (parahoricSubgroup (fun i : m ↦ OrderDual.toDual i)
      (IsLocalRing.maximalIdeal 𝒪)).map (GeneralLinearGroup.map (algebraMap 𝒪 K)),
      (∀ i : m, 𝒪.valuation ((c : Matrix m m K) i i - 1) < 1) → ρ c x = x := fun c hc hcd ↦
    let ⟨h1, hlow, _⟩ := (mem_map_parahoricSubgroup_iff 𝒪).mp hc
    hx ⟨c, (mem_map_iwahoriOne_iff 𝒪).mpr ⟨h1, fun i j hji ↦ hlow i j hji, hcd⟩⟩
  filter_upwards [𝒪.eventually_diagGL_pow_mul_mul_inv_mem_map_iwahoriOne hs hu_tri
    (fun i ↦ by rw [hu_one i, sub_self, map_zero]; exact zero_lt_one),
    𝒪.valuation.eventually_pow_mul_mem_dominantTorus hs t] with n hconj hdom
  have hfac : diagGL (s ^ n) * (u * diagGL t * permutationGL σ) =
      (diagGL (s ^ n) * u * (diagGL (s ^ n))⁻¹) * (diagGL (s ^ n * t) * permutationGL σ) := by
    rw [map_mul]; group
  have hkx : ρ k x = x := hx ⟨k, hk⟩
  rw [map_mul, mul_apply_eq_comp, hkx, ← mul_apply_eq_comp, ← map_mul, hfac, map_mul,
    mul_apply_eq_comp, hℓ.map_apply_of_mem hconj,
    hℓ.map_apply_diagGL_mul_permutationGL hξ hx_par σ (s ^ n * t)
      (fun _ _ hij ↦ Or.inl ((mem_dominantTorus_iff m 𝒪.valuation).mp hdom hij.le)),
    hperm σ, smul_zero]

/-- If `x` is `I₁`-fixed, `s` is strictly dominant with `ξ' s` regular on `W`, and `ℓ` vanishes on
all `ρ (permutationGL σ) x`, then `ℓ` vanishes on `ρ.cyclicSubrepresentation x`. -/
theorem IsExponent.map_eq_zero_of_mem_cyclicSubrepresentation (hreg : IsSMulRegular W (ξ' s))
    (hperm : ∀ σ : Equiv.Perm m, ℓ (ρ (TauCeti.permutationGL σ) x) = 0)
    {z : V} (hz : z ∈ ρ.cyclicSubrepresentation x) : ℓ z = 0 := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have hz_avg := smoothAverage_apply_mem (σ := ρ.comp ((iwahoriOne m 𝒪).map
    (GeneralLinearGroup.map (algebraMap 𝒪 K))).subtype) hI ((ρ.cyclicSubrepresentation x).res _) hz
  obtain ⟨n, hn⟩ := (hℓ.eventually_map_apply_diagGL_pow_eq_zero hξ hx hs hperm hz_avg).exists
  have hsn : Monotone fun i ↦ 𝒪.valuation ((s ^ n) i : K) := (mem_dominantTorus_iff m _).mp
    (pow_mem ((mem_dominantTorus_iff m 𝒪.valuation).mpr hs.monotone) n)
  have happ := hℓ.apply
    ⟨diagGL (s ^ n), (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr hsn⟩ z
  rw [hn, hξ (s ^ n) hsn, map_pow] at happ
  exact (hreg.pow n) (by simpa [smul_zero] using happ.symm)

/-- **Cyclic-span nonvanishing for pro-`p` Iwahori exponents.** For an `I₁`-fixed unit-diagonal
eigenvector `x` scaled by `ξ`-preserving permutations, strictly dominant `s` with `ξ' s ≠ 0`, and
`[NoZeroSMulDivisors R W]`, an exponent nonzero on `ρ.cyclicSubrepresentation x` has `ℓ x ≠ 0`. -/
theorem IsExponent.map_ne_zero_of_ne_zero_on_cyclicSubrepresentation [NoZeroSMulDivisors R W]
    (hτ : ∀ (i : m) (ε : (Valued.v (R := K)).valuationSubringˣ),
      ρ ((Valued.v (R := K)).valuationSubring.unitDiag (Pi.mulSingle i ε) : GL m K) x =
        ξ ((Valued.v (R := K)).valuationSubring.unitDiag (Pi.mulSingle i ε)) • x)
    (hP : ∀ σ : Equiv.Perm m,
      (∀ (i : m) (ε : (Valued.v (R := K)).valuationSubringˣ),
        ξ ((Valued.v (R := K)).valuationSubring.unitDiag (Pi.mulSingle i ε)) =
          ξ ((Valued.v (R := K)).valuationSubring.unitDiag (Pi.mulSingle (σ i) ε))) →
      ∃ c : R, ρ (TauCeti.permutationGL σ) x = c • x)
    (hξs : ξ' s ≠ 0) {w : V} (hw : w ∈ ρ.cyclicSubrepresentation x) (hw_ne : ℓ w ≠ 0) : ℓ x ≠ 0 :=
  fun hlx ↦ hw_ne (hℓ.map_eq_zero_of_mem_cyclicSubrepresentation hξ hx hs
    (fun _ _ hab ↦ sub_eq_zero.mp ((eq_zero_or_eq_zero_of_smul_eq_zero
      (by dsimp only at hab; rw [smul_sub, hab, sub_self])).resolve_left hξs))
    (hℓ.map_apply_permutationGL_eq_zero_of_map_eq_zero hτ hP hlx) hw)

end Archimedean

end Representation
