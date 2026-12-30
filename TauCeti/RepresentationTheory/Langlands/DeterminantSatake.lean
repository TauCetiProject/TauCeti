/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.DeterminantCharacter
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
public import TauCeti.RepresentationTheory.Langlands.HeckeSatake
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup

import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Satake parameters of the one-dimensional automorphic representations of `GL_n`

Let `μ` be a Hecke character of a number field `K`. The one-dimensional representation `μ ∘ det` of
`GL_n` over the adeles of `K` has a spherical character at the finite place `v` exactly when `μ` is
unramified at `v`. Its Satake parameters there are

  `μ(ϖ_v) q_v^{(n - 1) / 2 - j}`, `0 ≤ j < n`,

that is, `TauCeti.Langlands.heckeSatake v {(μ, n - 1)}`, the parameters of the block of dimension
`n` of `μ`. We read parameters off the Hecke polynomial: a spherical character `θ` has the
parameters `S` when the polynomial formed from the eigenvalues of the minuscule double cosets is
`∏_{z ∈ S} (X - q_v^{(n - 1) / 2} z)`.

For `n ≥ 2` these numbers are distinct: for `n = 2` their ratio is `q_v ≠ 1`. The homomorphism
`z ↦ diag(z, …, z)` from `GL_1` to `GL_n` sends the parameter of a Hecke character `χ` to
`χ(ϖ_v), …, χ(ϖ_v)`, which is therefore never the parameter of `μ ∘ det`. So no `μ ∘ det` is a weak
functorial lift of a Hecke character along that homomorphism.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.detRepresentation`: the representation `μ ∘ det` of
  `GL_n` over the finite adeles.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.exists_hasSphericalCharacter_det_iff`: `μ ∘ det` has a
  spherical character at `v` exactly when `μ` is unramified at `v`.
* `TauCeti.Langlands.glnHeckePolynomial_det_eq_prod_map_heckeSatake`: its Satake parameters, and
  `TauCeti.Langlands.glnHeckePolynomial_det_eq_prod_iff`: it has no others.
* `TauCeti.Langlands.heckeSatake_singleton_ne_nsmul`: at every place these differ from the scalar
  parameters of `χ`.
* `TauCeti.Langlands.not_eventually_glnHeckePolynomial_det_eq`: `μ ∘ det` does not have the scalar
  parameters of `χ` at almost all places.
-/

public section

open HeckeRing.GLn IsDedekindDomain Matrix NumberField Polynomial TauCeti TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields Subgroup.HeckeFunctionAlgebra Filter
open scoped NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The representation `μ ∘ det`** of `GL_ι` over the finite adeles of `K` on `ℂ`, for a Hecke
character `μ`: the restriction to the finite adeles of the one-dimensional representation `μ ∘ det`
of `GL_ι` over the adeles. -/
noncomputable abbrev detRepresentation (μ : HeckeCharacter K) (ι : Type*) [Fintype ι]
    [DecidableEq ι] : Representation ℂ (GL ι (FiniteAdeleRing (𝓞 K) K)) ℂ :=
  Representation.ofLinearCharacter
    ((μ.finitePart : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ).comp GeneralLinearGroup.det)

/-- The component of `μ ∘ det` at a finite place `v` is `μ_v ∘ det`, for the component `μ_v` of `μ`
at `v`. -/
theorem detRepresentation_comp_ofAdicCompletionGL (μ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) :
    (μ.detRepresentation ι).comp (FiniteAdeleRing.ofAdicCompletionGL K v) =
      Representation.ofLinearCharacter
        ((μ.finiteComponent v : (v.adicCompletion K)ˣ →* ℂˣ).comp GeneralLinearGroup.det) := by
  rw [Representation.ofLinearCharacter_comp]
  refine congrArg _ (MonoidHom.ext fun g ↦ ?_)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FiniteAdeleRing.det_ofAdicCompletionGL]
  exact finitePart_unitsOfAdicCompletion μ v _

/-- For nonempty `ι`, the character `μ_v ∘ det` is trivial on `GL_ι(𝒪_v)` exactly when `μ` is
unramified at `v`. -/
theorem integralGL_le_ker_finiteComponent_comp_det_iff [Nonempty ι] (μ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) :
    integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι ≤
        ((μ.finiteComponent v : (v.adicCompletion K)ˣ →* ℂˣ).comp GeneralLinearGroup.det).ker ↔
      μ.conductorExponent v = 0 := by
  rw [integralGL_le_ker_comp_det_iff, conductorExponent_eq_zero_iff,
    ← HeightOneSpectrum.units_adicCompletionIntegers_eq_unitFiltration_zero,
    ← Submonoid.range_units_map_subtype]
  -- the inclusion of `𝒪_v` into `K_v` is the `algebraMap`
  exact Iff.rfl

/-- **The spherical places of `μ ∘ det`.** For nonempty `ι` the representation `μ ∘ det` of
`GL_ι` has a spherical character at the finite place `v` exactly when `μ` is unramified at `v`. -/
theorem exists_hasSphericalCharacter_det_iff [Nonempty ι] (μ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) :
    (∃ θ, Representation.HasSphericalCharacter
        (integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι)
        ((μ.detRepresentation ι).comp (FiniteAdeleRing.ofAdicCompletionGL K v)) θ) ↔
      μ.conductorExponent v = 0 := by
  rw [detRepresentation_comp_ofAdicCompletionGL,
    Representation.exists_hasSphericalCharacter_ofLinearCharacter_iff,
    integralGL_le_ker_finiteComponent_comp_det_iff]

end TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.Langlands

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {μ : HeckeCharacter K}
  {v : HeightOneSpectrum (𝓞 K)}

/-- The square root of the residue cardinality at a finite place is greater than `1`. -/
private theorem one_lt_sqrt_absNorm (v : HeightOneSpectrum (𝓞 K)) :
    1 < Real.sqrt (Ideal.absNorm v.asIdeal) :=
  Real.lt_sqrt_of_sq_lt (by simpa using Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top)

/-- The normalized parameters `q^{n / 2 - j} μ(ϖ_v)` of the block `(μ, n)`, scaled by `q^{n / 2}`,
are `μ(ϖ_v) q^i` for `0 ≤ i ≤ n`. -/
theorem prod_map_heckeSatake_singleton (v : HeightOneSpectrum (𝓞 K)) (μ : HeckeCharacter K)
    (n : ℕ) :
    ((heckeSatake v {(μ, n)}).map fun z ↦
        X - C ((Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ n * z)).prod =
      ∏ i ∈ Finset.range (n + 1),
        (X - C ((μ (primeIdeleClass K v) : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ i)) := by
  have hq : (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ 2 = Ideal.absNorm v.asIdeal := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hq0 : (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (one_pos.trans (one_lt_sqrt_absNorm v)).ne'
  rw [heckeSatake_singleton, twistString_def, Multiset.map_map, Multiset.map_map,
    ← Finset.range_val, Finset.prod_map_val, ← Finset.prod_range_reflect (fun i ↦ X - C _)]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← hq, ← pow_mul, Function.comp_apply, Function.comp_apply, mul_left_comm,
    ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq0]
  congr 5
  omega

/-- **The Satake parameters of `μ ∘ det`.** Where `μ ∘ det` has a spherical character `θ` on
`GL_{n + 1}`, its parameters are those of the block `(μ, n)`, namely `μ(ϖ_v) q_v^{n / 2 - j}` for
`0 ≤ j ≤ n`. -/
theorem glnHeckePolynomial_det_eq_prod_map_heckeSatake
    {θ : (integralGL (v.adicCompletionIntegers K) (v.adicCompletion K)
      (Fin (n + 1))).HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ}
    (hθ : Representation.HasSphericalCharacter _
      ((μ.detRepresentation (Fin (n + 1))).comp (FiniteAdeleRing.ofAdicCompletionGL K v)) θ)
    {ϖ : v.adicCompletionIntegers K} {π : (v.adicCompletion K)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (v.adicCompletion K) ϖ = π) :
    glnHeckePolynomial (n + 1) (Ideal.absNorm v.asIdeal : ℂ)
        (fun j ↦ θ (indicatorDoubleCoset _ ℂ (minusculeDiag π (n + 1) j))) =
      ((heckeSatake v {(μ, n)}).map fun z ↦
        X - C ((Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ n * z)).prod := by
  have hv := (μ.exists_hasSphericalCharacter_det_iff v).1 ⟨θ, hθ⟩
  rw [HeckeCharacter.detRepresentation_comp_ofAdicCompletionGL] at hθ
  have hval : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1) := by
    rw [← hπ]
    exact isUniformizer_adicCompletion_iff.1 ((Valuation.irreducible_iff_isUniformizer _ ϖ).1 hϖ)
  have h := hθ.glnHeckePolynomial_det
    ((μ.integralGL_le_ker_finiteComponent_comp_det_iff v).2 hv) hϖ hπ
  rw [v.natCard_residueField_adicCompletionIntegers_eq_absNorm (K := K)] at h
  rw [h, prod_map_heckeSatake_singleton, ← HeckeCharacter.finiteComponent_eq_apply_primeIdeleClass
    hv hval, MonoidHom.coe_ofClass]

/-- A multiset `S` is the multiset of Satake parameters of `μ ∘ det` at `v` exactly when it is that
of the block `(μ, n)`. -/
theorem glnHeckePolynomial_det_eq_prod_iff
    {θ : (integralGL (v.adicCompletionIntegers K) (v.adicCompletion K)
      (Fin (n + 1))).HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ}
    (hθ : Representation.HasSphericalCharacter _
      ((μ.detRepresentation (Fin (n + 1))).comp (FiniteAdeleRing.ofAdicCompletionGL K v)) θ)
    {ϖ : v.adicCompletionIntegers K} {π : (v.adicCompletion K)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (v.adicCompletion K) ϖ = π) {S : Multiset ℂ} :
    glnHeckePolynomial (n + 1) (Ideal.absNorm v.asIdeal : ℂ)
        (fun j ↦ θ (indicatorDoubleCoset _ ℂ (minusculeDiag π (n + 1) j))) =
      (S.map fun z ↦ X - C ((Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ n * z)).prod ↔
      S = heckeSatake v {(μ, n)} := by
  rw [glnHeckePolynomial_det_eq_prod_map_heckeSatake hθ hϖ hπ]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hq : (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ n ≠ 0 :=
    pow_ne_zero n (Complex.ofReal_ne_zero.2 (one_pos.trans (one_lt_sqrt_absNorm v)).ne')
  have hroots (T : Multiset ℂ) : (T.map fun z ↦
      X - C ((Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ n * z)).prod.roots =
        T.map ((Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ n * ·) := by
    simpa only [Multiset.map_map, Function.comp_def] using
      roots_multiset_prod_X_sub_C (T.map ((Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ n * ·))
  exact (Multiset.map_injective (mul_right_injective₀ hq)
    ((hroots _).symm.trans ((congrArg roots h).trans (hroots _)))).symm

/-- **A block of dimension at least two is never scalar.** For `n ≥ 1` the parameters of the block
`(μ, n)` at any finite place `v` differ from `n + 1` copies of `χ(ϖ_v)`: they contain
`μ(ϖ_v) q_v^{n / 2}` and `μ(ϖ_v) q_v^{-n / 2}`. For `n = 0` they agree when `χ = μ`. -/
theorem heckeSatake_singleton_ne_nsmul (hn : n ≠ 0) (v : HeightOneSpectrum (𝓞 K))
    (μ χ : HeckeCharacter K) : heckeSatake v {(μ, n)} ≠ heckeSatake v ((n + 1) • {(χ, 0)}) := by
  intro h
  have hq := one_lt_sqrt_absNorm v
  -- every weight `k` of the block gives the same number `χ(ϖ)`
  have hmem (k : ℤ) (hk : k ∈ twistString n) : (μ (primeIdeleClass K v) : ℂ) *
      (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ k = χ (primeIdeleClass K v) := by
    have hz : _ ∈ heckeSatake v {(μ, n)} := mem_heckeSatake.2 ⟨μ, k, ⟨n, by simp, hk⟩, rfl⟩
    rw [h, heckeSatake_nsmul, heckeSatake_degree_one] at hz
    simpa using Multiset.mem_of_mem_nsmul hz
  have hpow := (μ (primeIdeleClass K v)).mul_right_inj.1
    ((hmem n (by simp)).trans (hmem (-n) (by simp; omega)).symm)
  have hnn : (n : ℤ) = -n :=
    (zpow_right_inj₀ (one_pos.trans hq) hq.ne').1 (by exact_mod_cast hpow)
  omega

/-- **No `μ ∘ det` is a weak lift of `χ` along the scalars.** For `n ≥ 1` and Hecke characters `μ`
and `χ`, it is not the case that at almost all finite places `v` the representation `μ ∘ det` of
`GL_{n + 1}` has a spherical character with Satake parameters `χ(ϖ_v), …, χ(ϖ_v)`. -/
theorem not_eventually_glnHeckePolynomial_det_eq (hn : n ≠ 0) (μ χ : HeckeCharacter K) :
    ¬ ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∃ θ, Representation.HasSphericalCharacter
      (integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) (Fin (n + 1)))
      ((μ.detRepresentation (Fin (n + 1))).comp (FiniteAdeleRing.ofAdicCompletionGL K v)) θ ∧
      ∀ (ϖ : v.adicCompletionIntegers K) (π : (v.adicCompletion K)ˣ), Irreducible ϖ →
        algebraMap _ (v.adicCompletion K) ϖ = π →
        glnHeckePolynomial (n + 1) (Ideal.absNorm v.asIdeal : ℂ)
            (fun j ↦ θ (indicatorDoubleCoset _ ℂ (minusculeDiag π (n + 1) j))) =
          ((heckeSatake v ((n + 1) • {(χ, 0)})).map fun z ↦
            X - C ((Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ n * z)).prod := by
  intro h
  obtain ⟨v, θ, hθ, h⟩ := h.exists
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
    (v.adicCompletionIntegers K) (v.adicCompletion K)
  exact heckeSatake_singleton_ne_nsmul hn v μ χ
    ((glnHeckePolynomial_det_eq_prod_iff hθ hϖ hπ).1 (h ϖ π hϖ hπ)).symm

end TauCeti.Langlands
