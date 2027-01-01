/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.DeterminantCharacter
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Langlands.HeckeSatake
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.FiniteAdeleRing

import TauCeti.Algebra.Polynomial.Roots
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.NumberTheory.NumberField.FinitePlace.AbsNorm
import TauCeti.RepresentationTheory.Langlands.SatakeParameter.LinearCharacter
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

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
`χ(ϖ_v), …, χ(ϖ_v)`, which is therefore never the parameter of `μ ∘ det`
(`TauCeti.Langlands.heckeSatake_singleton_ne_nsmul`). So no `μ ∘ det` is a weak functorial lift of a
Hecke character along that homomorphism.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.detRepresentation`: the representation `μ ∘ det` of
  `GL_n` over the finite adeles.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.exists_hasSphericalCharacter_detRepresentation_iff`:
  `μ ∘ det` has a spherical character at `v` exactly when `μ` is unramified at `v`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.exists_hasSatakeParameterAt_detRepresentation_iff`: the
  same for Satake parameters.
* `TauCeti.GlobalNumberFields.HeckeCharacter.hasSatakeParameterAt_detRepresentation_fin_one_iff`:
  the Satake parameters of `μ` as a representation of `GL_1`.
* `TauCeti.Langlands.glnHeckePolynomial_detRepresentation_eq_prod_map_heckeSatake`: its Satake
  parameters, and `TauCeti.Langlands.glnHeckePolynomial_detRepresentation_eq_prod_iff`: it has no
  others.
* `TauCeti.Langlands.hasSatakeParameterAt_detRepresentation_diagonal_iff`: the same statement for
  Satake parameters as conjugacy classes: `diag(z₀, …, zₙ₋₁)` is a Satake parameter of `μ ∘ det`
  exactly when `μ` is unramified at `v` and the `zⱼ` are the parameters of the block `(μ, n - 1)`.
* `TauCeti.Langlands.hasSatakeParameterAt_detRepresentation_fin_one_iff`: for `n = 1`, the Satake
  parameter of `μ` at an unramified place is its value at the prime idele class.
* `TauCeti.Langlands.hasSatakeParameterAt_detRepresentation_iff`: the same as a statement about
  conjugacy classes in `GL_n(ℂ)`.
* `TauCeti.Langlands.eventually_exists_hasSatakeParameterAt_detRepresentation`: `μ ∘ det` has Satake
  parameters at almost all places.
* `TauCeti.Langlands.glnHeckePolynomial_detRepresentation_ne_prod_nsmul`: for `n ≥ 2` it has the
  scalar parameters of `χ` at no finite place. In particular it does not have them at almost all
  places (`TauCeti.Langlands.not_eventually_glnHeckePolynomial_detRepresentation_eq`).
* `TauCeti.Langlands.not_hasSatakeParameterAt_detRepresentation_scalar`: for `n ≥ 2` no scalar
  matrix is its Satake parameter at a finite place.
* `Representation.HasSatakeParameterAt.conductorExponent_eq_zero_and_det_eq`: if a representation
  with central character `μ` has a Satake parameter `t` at `v`, then `μ` is unramified at `v` and
  `det t` is its value at the prime idele class at `v`.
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
noncomputable def detRepresentation (μ : HeckeCharacter K) (ι : Type*) [Fintype ι]
    [DecidableEq ι] : Representation ℂ (GL ι (FiniteAdeleRing (𝓞 K) K)) ℂ :=
  Representation.ofLinearCharacter
    ((μ.finitePart : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ).comp GeneralLinearGroup.det)

/-- `μ ∘ det` is the representation of the linear character `g ↦ μ (det g)`. -/
theorem detRepresentation_def (μ : HeckeCharacter K) :
    μ.detRepresentation ι = Representation.ofLinearCharacter
      ((μ.finitePart : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ).comp GeneralLinearGroup.det) :=
  (rfl)

/-- `μ ∘ det` acts by multiplication by `μ (det g)`. -/
@[simp]
theorem detRepresentation_apply (μ : HeckeCharacter K) (g : GL ι (FiniteAdeleRing (𝓞 K) K))
    (x : ℂ) : μ.detRepresentation ι g x = (μ.finitePart (GeneralLinearGroup.det g) : ℂ) * x := by
  simp [detRepresentation_def]

/-- The twist of `χ ∘ det` by a Hecke character `μ` is `(χ μ) ∘ det`. -/
@[simp]
theorem charTwist_detRepresentation (μ χ : HeckeCharacter K) :
    Representation.charTwist
        ((μ.finitePart : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ).comp GeneralLinearGroup.det)
        (χ.detRepresentation ι) =
      (χ * μ).detRepresentation ι := by
  ext
  simp [mul_comm]

/-- The component of `μ ∘ det` at a finite place `v` is `μ_v ∘ det`, for the component `μ_v` of `μ`
at `v`. -/
theorem detRepresentation_comp_ofAdicCompletionGL (μ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) :
    (μ.detRepresentation ι).comp (FiniteAdeleRing.ofAdicCompletionGL K v) =
      Representation.ofLinearCharacter
        ((μ.finiteComponent v : (v.adicCompletion K)ˣ →* ℂˣ).comp GeneralLinearGroup.det) := by
  rw [detRepresentation_def, Representation.ofLinearCharacter_comp]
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
    v.range_unitsMap_adicCompletionIntegers_eq_unitFiltration_zero]
  simp only [IsMemLE.le_iff_mem_imp_mem, MonoidHom.mem_ker, MonoidHom.coe_ofClass]

/-- **The spherical places of `μ ∘ det`.** For nonempty `ι` the representation `μ ∘ det` of
`GL_ι` has a spherical character at the finite place `v` exactly when `μ` is unramified at `v`. -/
theorem exists_hasSphericalCharacter_detRepresentation_iff [Nonempty ι] (μ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) :
    (∃ θ, Representation.HasSphericalCharacter
        (integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι)
        ((μ.detRepresentation ι).comp (FiniteAdeleRing.ofAdicCompletionGL K v)) θ) ↔
      μ.conductorExponent v = 0 := by
  rw [detRepresentation_comp_ofAdicCompletionGL,
    Representation.exists_hasSphericalCharacter_ofLinearCharacter_iff,
    integralGL_le_ker_finiteComponent_comp_det_iff]

/-- For `n ≠ 0`, the representation `μ ∘ det` of `GL_n` has a Satake parameter at the finite place
`v` exactly when `μ` is unramified at `v`. -/
theorem exists_hasSatakeParameterAt_detRepresentation_iff {n : ℕ} [NeZero n] (μ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) :
    (∃ t, (μ.detRepresentation (Fin n)).HasSatakeParameterAt v t) ↔ μ.conductorExponent v = 0 :=
  Representation.exists_hasSatakeParameterAt_iff.trans
    (μ.exists_hasSphericalCharacter_detRepresentation_iff v)

/-- **The Satake parameters of a Hecke character.** As a representation of `GL₁(𝔸ᶠ)`, the Hecke
character `χ` has the Satake parameter `t` at the finite place `v` exactly if it is unramified at
`v` and `t = χ_v(ϖ)`, for any uniformizer `ϖ` at `v`. -/
theorem hasSatakeParameterAt_detRepresentation_fin_one_iff {χ : HeckeCharacter K}
    {v : HeightOneSpectrum (𝓞 K)} {t : GL (Fin 1) ℂ} {ϖ : v.adicCompletionIntegers K}
    {π : (v.adicCompletion K)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ϖ = π) :
    (χ.detRepresentation (Fin 1)).HasSatakeParameterAt v t ↔
      χ.conductorExponent v = 0 ∧ GeneralLinearGroup.det t = χ.finiteComponent v π := by
  rw [detRepresentation_def,
    Representation.hasSatakeParameterAt_ofLinearCharacter_det_iff hϖ hπ,
    conductorExponent_eq_zero_iff, ← v.range_unitsMap_adicCompletionIntegers_eq_unitFiltration_zero]
  simp [finitePart_unitsOfAdicCompletion, -finitePart_apply, -finiteComponent_apply]

end TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.Langlands

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {μ : HeckeCharacter K}
  {v : HeightOneSpectrum (𝓞 K)}

/-- **The Satake parameters of `μ ∘ det`.** Where `μ ∘ det` has a spherical character `θ` on
`GL_{n + 1}`, its parameters are those of the block `(μ, n)`, namely `μ(ϖ_v) q_v^{n / 2 - j}` for
`0 ≤ j ≤ n`. -/
theorem glnHeckePolynomial_detRepresentation_eq_prod_map_heckeSatake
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
  have hv := (μ.exists_hasSphericalCharacter_detRepresentation_iff v).1 ⟨θ, hθ⟩
  rw [HeckeCharacter.detRepresentation_comp_ofAdicCompletionGL] at hθ
  have hval : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1) :=
    hπ ▸ v.valued_algebraMap_eq_exp_neg_one_of_irreducible hϖ
  have h := hθ.glnHeckePolynomial_det
    ((μ.integralGL_le_ker_finiteComponent_comp_det_iff v).2 hv) hϖ hπ
  rw [v.natCard_residueField_adicCompletionIntegers_eq_absNorm (K := K)] at h
  rw [h, prod_map_heckeSatake_singleton, ← HeckeCharacter.finiteComponent_eq_apply_primeIdeleClass
    hv hval, MonoidHom.coe_ofClass]

/-- A multiset `S` is the multiset of Satake parameters of `μ ∘ det` at `v` exactly when it is that
of the block `(μ, n)`. -/
theorem glnHeckePolynomial_detRepresentation_eq_prod_iff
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
  rw [glnHeckePolynomial_detRepresentation_eq_prod_map_heckeSatake hθ hϖ hπ]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hq : (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ n ≠ 0 :=
    pow_ne_zero n (Complex.ofReal_ne_zero.2 (one_pos.trans v.one_lt_sqrt_absNorm).ne')
  have hmap := map_eq_of_multiset_prod_X_sub_C_eq (RingHom.id ℂ)
    (s := (heckeSatake v {(μ, n)}).map ((Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ n * ·))
    (t := S.map ((Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ n * ·))
    (by simpa only [Multiset.map_map, Function.comp_def] using h)
  rw [RingHom.coe_id, Multiset.map_id, Multiset.map_id] at hmap
  exact (Multiset.map_injective (mul_right_injective₀ hq) hmap).symm

/-- **Diagonal Satake parameters of `μ ∘ det`.** The matrix `diag(z₀, …, zₙ)` is a Satake parameter
of the representation `μ ∘ det` of `GL_{n + 1}` at `v` exactly when `μ` is unramified at `v` and the
`zⱼ` are the parameters of the block `(μ, n)`, in any order. -/
theorem hasSatakeParameterAt_detRepresentation_diagonal_iff {z : Fin (n + 1) → ℂˣ} :
    (μ.detRepresentation (Fin (n + 1))).HasSatakeParameterAt v (GeneralLinearGroup.diagonal z) ↔
      μ.conductorExponent v = 0 ∧
        Finset.univ.val.map (fun j ↦ (z j : ℂ)) = heckeSatake v {(μ, n)} := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
    (v.adicCompletionIntegers K) (v.adicCompletion K)
  rw [Representation.hasSatakeParameterAt_iff,
    Representation.hasSatakeParameter_diagonal_iff_glnHeckePolynomial_eq_prod hϖ hπ]
  simp only [← μ.exists_hasSphericalCharacter_detRepresentation_iff (ι := Fin (n + 1)) v,
    ← exists_and_right]
  refine exists_congr fun θ ↦ and_congr_right fun hθ ↦ ?_
  rw [← glnHeckePolynomial_detRepresentation_eq_prod_iff hθ hϖ hπ]
  simp only [v.natCard_residueField_adicCompletionIntegers_eq_absNorm (K := K),
    Nat.add_sub_cancel, Multiset.map_map, Function.comp_apply, Finset.prod_map_val]

/-- **The Satake parameter of a Hecke character**: as a representation of `GL₁`, the Hecke character
`μ` has the Satake parameter `t` at `v` exactly if it is unramified at `v` and `t` is its value at
the prime idele class at `v`. -/
@[simp]
theorem hasSatakeParameterAt_detRepresentation_fin_one_iff {t : GL (Fin 1) ℂ} :
    (μ.detRepresentation (Fin 1)).HasSatakeParameterAt v t ↔
      μ.conductorExponent v = 0 ∧ GeneralLinearGroup.det t = μ (primeIdeleClass K v) := by
  have ht : t = GeneralLinearGroup.diagonal fun _ ↦ GeneralLinearGroup.det t :=
    (GeneralLinearGroup.eq_scalar_det t).trans (diagGL_const _).symm
  rw [ht, hasSatakeParameterAt_detRepresentation_diagonal_iff]
  simp [Units.ext_iff]

/-- At almost all places the value of a Hecke character at the prime idele class is its Satake
parameter as a representation of `GL₁`. -/
theorem eventually_hasSatakeParameterAt_detRepresentation_fin_one (μ : HeckeCharacter K) :
    ∀ᶠ v in cofinite, (μ.detRepresentation (Fin 1)).HasSatakeParameterAt v
      (GeneralLinearGroup.diagonal fun _ ↦ μ (primeIdeleClass K v)) :=
  μ.eventually_conductorExponent_eq_zero.mono fun v hv ↦
    hasSatakeParameterAt_detRepresentation_fin_one_iff.2 ⟨hv, Units.ext (by simp)⟩

/-- **The Satake parameter and a central Hecke character.** Let the scalar matrices act on the
representation `π` of `GL_n(𝔸ᶠ)` through the Hecke character `μ`. If `π` has the Satake parameter
`t` at `v`, then `μ` is unramified at `v`, and `det t` is its value at the prime idele class at
`v`. -/
theorem _root_.Representation.HasSatakeParameterAt.conductorExponent_eq_zero_and_det_eq {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 K) K)) V} {t : GL (Fin n) ℂ}
    (h : π.HasSatakeParameterAt v t)
    (hμ : ∀ z x, π (GeneralLinearGroup.scalar (Fin n) z) x = (μ.finitePart z : ℂ) • x) :
    μ.conductorExponent v = 0 ∧ GeneralLinearGroup.det t = μ (primeIdeleClass K v) := by
  obtain ⟨ϖ, π', hϖ, hπ'⟩ :=
    IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit (v.adicCompletionIntegers K)
      (v.adicCompletion K)
  -- As a representation of `GL₁`, the central character `μ` has the parameter `det t`.
  have h' : (μ.detRepresentation (Fin 1)).HasSatakeParameterAt v
      (GeneralLinearGroup.scalar (Fin 1) (GeneralLinearGroup.det t)) := by
    rw [HeckeCharacter.detRepresentation_def,
      Representation.hasSatakeParameterAt_ofLinearCharacter_det_iff hϖ hπ']
    simpa using h.apply_unitsMap_eq_one_and_det_eq (ω := (μ.finitePart : _ →* ℂˣ)) hμ hϖ hπ'
  simpa using hasSatakeParameterAt_detRepresentation_fin_one_iff.1 h'

/-- **`μ ∘ det` has Satake parameters at almost all places**: at every place where `μ` is
unramified. -/
theorem eventually_exists_hasSatakeParameterAt_detRepresentation (μ : HeckeCharacter K) (n : ℕ) :
    ∀ᶠ v in cofinite, ∃ t, (μ.detRepresentation (Fin n)).HasSatakeParameterAt v t := by
  cases n with
  | zero =>
    exact .of_forall fun _ ↦ ⟨1, Representation.hasSatakeParameterAt_fin_zero_iff.2 inferInstance⟩
  | succ n =>
    exact μ.eventually_conductorExponent_eq_zero.mono fun v hv ↦
      Representation.exists_hasSatakeParameterAt_iff.2 <|
        (μ.exists_hasSphericalCharacter_detRepresentation_iff v).2 hv

/-- **The parameters of `μ ∘ det` are not scalar.** For `n ≥ 1`, at no finite place `v` does the
representation `μ ∘ det` of `GL_{n + 1}` have a spherical character with Satake parameters
`χ(ϖ_v), …, χ(ϖ_v)`, for a Hecke character `χ`. -/
theorem glnHeckePolynomial_detRepresentation_ne_prod_nsmul (hn : n ≠ 0) (χ : HeckeCharacter K)
    {θ : (integralGL (v.adicCompletionIntegers K) (v.adicCompletion K)
      (Fin (n + 1))).HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ}
    (hθ : Representation.HasSphericalCharacter _
      ((μ.detRepresentation (Fin (n + 1))).comp (FiniteAdeleRing.ofAdicCompletionGL K v)) θ)
    {ϖ : v.adicCompletionIntegers K} {π : (v.adicCompletion K)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (v.adicCompletion K) ϖ = π) :
    glnHeckePolynomial (n + 1) (Ideal.absNorm v.asIdeal : ℂ)
        (fun j ↦ θ (indicatorDoubleCoset _ ℂ (minusculeDiag π (n + 1) j))) ≠
      ((heckeSatake v ((n + 1) • {(χ, 0)})).map fun z ↦
        X - C ((Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ n * z)).prod := fun h ↦
  heckeSatake_singleton_ne_nsmul hn v μ χ
    ((glnHeckePolynomial_detRepresentation_eq_prod_iff hθ hϖ hπ).1 h).symm

/-- **No `μ ∘ det` is a weak lift of `χ` along the scalars.** For `n ≥ 1` and Hecke characters `μ`
and `χ`, it is not the case that at almost all finite places `v` the representation `μ ∘ det` of
`GL_{n + 1}` has a spherical character with Satake parameters `χ(ϖ_v), …, χ(ϖ_v)`. -/
theorem not_eventually_glnHeckePolynomial_detRepresentation_eq (hn : n ≠ 0)
    (μ χ : HeckeCharacter K) :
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
  exact glnHeckePolynomial_detRepresentation_ne_prod_nsmul hn χ hθ hϖ hπ (h ϖ π hϖ hπ)

/-- **The Satake parameters of `μ ∘ det` as conjugacy classes.** The representation `μ ∘ det` of
`GL_{n + 1}` has the Satake parameter `t` at `v` exactly if `μ` is unramified at `v` and `t` is
semisimple with eigenvalues `heckeSatake v {(μ, n)}`, that is `μ(ϖ_v) q_v^{n / 2 - j}` for
`0 ≤ j ≤ n`. -/
theorem hasSatakeParameterAt_detRepresentation_iff {t : GL (Fin (n + 1)) ℂ} :
    (μ.detRepresentation (Fin (n + 1))).HasSatakeParameterAt v t ↔
      μ.conductorExponent v = 0 ∧ Module.End.IsSemisimple t.val.mulVecLin ∧
        t.val.charpoly.roots = heckeSatake v {(μ, n)} := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
    (v.adicCompletionIntegers K) (v.adicCompletion K)
  have hval : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1) :=
    hπ ▸ v.valued_algebraMap_eq_exp_neg_one_of_irreducible hϖ
  rw [Representation.hasSatakeParameterAt_iff,
    HeckeCharacter.detRepresentation_comp_ofAdicCompletionGL,
    Representation.hasSatakeParameter_ofLinearCharacter_comp_det_iff hϖ hπ,
    μ.integralGL_le_ker_finiteComponent_comp_det_iff]
  refine and_congr_right fun hv ↦ ?_
  rw [heckeSatake_singleton, v.natCard_residueField_adicCompletionIntegers_eq_absNorm (K := K),
    ← HeckeCharacter.finiteComponent_eq_apply_primeIdeleClass hv hval, MonoidHom.coe_ofClass]

/-- For `n ≥ 1` the representation `μ ∘ det` of `GL_{n + 1}(𝔸ᶠ)` has a scalar Satake parameter at no
place. -/
theorem not_hasSatakeParameterAt_detRepresentation_scalar (hn : n ≠ 0) (μ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) (c : ℂˣ) :
    ¬ (μ.detRepresentation (Fin (n + 1))).HasSatakeParameterAt v
      (GeneralLinearGroup.scalar (Fin (n + 1)) c) := by
  intro h
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
    (v.adicCompletionIntegers K) (v.adicCompletion K)
  obtain ⟨-, θ, hθ, hP⟩ := (Representation.hasSatakeParameter_iff hϖ hπ).1
    (Representation.hasSatakeParameterAt_iff.1 h)
  rw [v.natCard_residueField_adicCompletionIntegers_eq_absNorm, Nat.add_sub_cancel] at hP
  refine heckeSatake_singleton_ne_replicate hn v μ c
    ((glnHeckePolynomial_detRepresentation_eq_prod_iff hθ hϖ hπ).1 (hP.trans ?_)).symm
  have hsmul : (√(Ideal.absNorm v.asIdeal : ℝ) : ℂ) ^ n •
      (GeneralLinearGroup.scalar (Fin (n + 1)) c).val =
        diagonal fun _ ↦ (√(Ideal.absNorm v.asIdeal : ℝ) : ℂ) ^ n * c := by
    ext i j
    simp [diagonal_apply]
  rw [hsmul, charpoly_diagonal]
  simp [Multiset.map_replicate, Multiset.prod_replicate, pow_succ']

end TauCeti.Langlands
