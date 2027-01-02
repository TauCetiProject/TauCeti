/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.ModulusChar
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
public import TauCeti.RepresentationTheory.Coinduced.Admissible
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.FiniteAdeleRing
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Artin
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FinitePart
import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Coinduced
import TauCeti.RepresentationTheory.Smooth.Character
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Iwasawa
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# Normalized induction of Hecke characters from the Borel subgroup

Let `K` be a number field and let `χ₁, …, χₙ` be Hecke characters of `K`. Let `𝔸ᶠ` be the finite
adeles of `K` and let `B` be the subgroup of upper triangular matrices of `GL_n`. This file defines
the finite part of the representation of `GL_n` over the adeles that is parabolically induced from
the character `χ₁ ⊗ ⋯ ⊗ χₙ` of the diagonal torus. It is the representation of `GL_n(𝔸ᶠ)` by right
translation on the smooth functions `f` with

`f(b g) = δ(b) ^ (1/2) χ₁(b₁₁) ⋯ χₙ(bₙₙ) f(g)`, `b ∈ B(𝔸ᶠ)`,

where `δ(b) = ∏_{i < j} |bᵢᵢ| |bⱼⱼ|⁻¹` is the modulus character of `B(𝔸ᶠ)`. The factor
`δ ^ (1/2)` is the Borel modulus character of the character `|·| ^ (1/2)`
(`TauCeti.borelModulusChar`).

The representation is smooth and admissible, and the scalar matrices act on it through the product
of the `χᵢ`. For `n = 2`, at every finite place `v` where `χ₁` and `χ₂` are unramified, it has the
Satake parameter `diag(χ₁(ϖ_v), χ₂(ϖ_v))`. Nothing is said about its irreducibility or about the
archimedean places.

The construction is the one of `TauCeti.SmoothRep.twistedParabolicInd`, for the twist of the line of
`χ₁ ⊗ ⋯ ⊗ χₙ` by `δ ^ (1/2)`. It is written out for representations rather than for objects of the
smooth category, because Satake parameters and weak lifts are defined for representations.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.normalizedBorelCharacter`: the character
  `δ ^ (1/2) χ₁ ⊗ ⋯ ⊗ χₙ` of `B(𝔸ᶠ)`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.normalizedBorelInduction`: the induced representation.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.isSmoothCharacter_normalizedBorelCharacter`: the
  inducing character is smooth.
* `TauCeti.GlobalNumberFields.HeckeCharacter.normalizedBorelInductionSpace_apply_mul`: the
  transformation law of the functions in the induced representation.
* `TauCeti.GlobalNumberFields.HeckeCharacter.isSmooth_normalizedBorelInduction` and
  `TauCeti.GlobalNumberFields.HeckeCharacter.isAdmissible_normalizedBorelInduction`: the induced
  representation is smooth and admissible.
* `TauCeti.GlobalNumberFields.HeckeCharacter.normalizedBorelInduction_scalar_apply`: its central
  character.
* `HeckeCharacter.normalizedBorelCharacter_ofAdicCompletionUpperTriangular`: the component of the
  inducing character at a finite place.
* `TauCeti.GlobalNumberFields.HeckeCharacter.hasSatakeParameterAt_normalizedBorelInduction`,
  `HeckeCharacter.hasSatakeParameterAt_normalizedBorelInduction_primeIdeleClass`: its Satake
  parameters for `n = 2`, at a uniformizer and at the prime idele class.

## References

* D. Bump, *Automorphic Forms and Representations*, §§3.7, 4.5 and 4.6.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos. Pure
  Math. **33** (1979), Part 1, §4.
-/

public section

noncomputable section

open HeckeRing.GLn IsDedekindDomain Matrix NumberField Representation TauCeti

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The inducing character of a normalized principal series**: the character
`b ↦ δ(b) ^ (1/2) ∏ i, χ i (b i i)` of the upper triangular matrices over the finite adeles, for a
family `χ` of Hecke characters. -/
def normalizedBorelCharacter (χ : ι → HeckeCharacter K) :
    upperTriangularGroup ι (FiniteAdeleRing (𝓞 K) K) →* ℂˣ :=
  (borelModulusChar ((normPow K 2⁻¹).finitePart : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ) *
    ∏ i, ((χ i).finitePart : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ).comp (Pi.evalMonoidHom _ i)).comp
      UpperTriangularGroup.diag

/-- The inducing character in terms of the diagonal entries. -/
theorem normalizedBorelCharacter_apply (χ : ι → HeckeCharacter K)
    (b : upperTriangularGroup ι (FiniteAdeleRing (𝓞 K) K)) :
    normalizedBorelCharacter χ b =
      borelModulusChar ((normPow K 2⁻¹).finitePart : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ)
        (UpperTriangularGroup.diag b) *
        ∏ i, (χ i).finitePart (UpperTriangularGroup.diag b i) := by
  simp [normalizedBorelCharacter, -finitePart_apply]

/-- **The inducing character is smooth.** -/
theorem isSmoothCharacter_normalizedBorelCharacter (χ : ι → HeckeCharacter K) :
    IsSmoothCharacter (normalizedBorelCharacter χ) := by
  let e (ψ : HeckeCharacter K) (i : ι) : upperTriangularGroup ι (FiniteAdeleRing (𝓞 K) K) →* ℂˣ :=
    (ψ.finitePart : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ).comp
      ((Pi.evalMonoidHom _ i).comp UpperTriangularGroup.diag)
  have he (ψ : HeckeCharacter K) (i : ι) : e ψ i ∈ openKerHom _ ℂˣ :=
    mem_openKerHom.2 <| isSmoothCharacter_iff.1 <|
      (isSmoothCharacter_iff.2 ψ.isOpen_ker_finitePart).comp
        ((continuous_apply i).comp UpperTriangularGroup.continuous_diag)
  rw [isSmoothCharacter_iff, ← mem_openKerHom]
  convert mul_mem (prod_mem fun i (_ : i ∈ Finset.univ) ↦ zpow_mem (he (normPow K 2⁻¹) i)
    ((Finset.univ.filter fun k : ι ↦ i < k).card - (Finset.univ.filter fun k : ι ↦ k < i).card : ℤ))
    (prod_mem fun i (_ : i ∈ Finset.univ) ↦ he (χ i) i) using 1
  ext b : 1
  simp [normalizedBorelCharacter_apply, borelModulusChar_eq_prod_zpow, e, -finitePart_apply]

/-- At an upper triangular matrix with constant diagonal, such as a scalar matrix, the inducing
character is the product of the characters `χ i`: the modulus is trivial there. -/
theorem normalizedBorelCharacter_eq_prod_of_forall_diag_eq (χ : ι → HeckeCharacter K)
    {b : upperTriangularGroup ι (FiniteAdeleRing (𝓞 K) K)} {z : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hb : ∀ i, UpperTriangularGroup.diag b i = z) :
    normalizedBorelCharacter χ b = ∏ i, (χ i).finitePart z := by
  simp [normalizedBorelCharacter_apply, borelModulusChar_apply, hb, -finitePart_apply]

/-- **The space of the normalized induction** of a family `χ` of Hecke characters: the smooth
functions `f` on `GL_ι(𝔸ᶠ)` with `f(b g) = δ(b) ^ (1/2) (∏ i, χ i (b i i)) f(g)` for upper
triangular `b`. -/
abbrev normalizedBorelInductionSpace (χ : ι → HeckeCharacter K) :
    Submodule ℂ (coindV (upperTriangularGroup ι (FiniteAdeleRing (𝓞 K) K)).subtype
      (ofLinearCharacter (normalizedBorelCharacter χ))) :=
  ((ofLinearCharacter (normalizedBorelCharacter χ)).coind
    (upperTriangularGroup ι (FiniteAdeleRing (𝓞 K) K)).subtype).smoothVectors.toSubmodule

/-- **The transformation law** `f(b g) = δ(b) ^ (1/2) (∏ i, χ i (b i i)) f(g)` of the functions in
the space of the normalized induction, for upper triangular `b`. -/
theorem normalizedBorelInductionSpace_apply_mul {χ : ι → HeckeCharacter K}
    (f : normalizedBorelInductionSpace χ) (b : upperTriangularGroup ι (FiniteAdeleRing (𝓞 K) K))
    (g : GL ι (FiniteAdeleRing (𝓞 K) K)) :
    f.val.val (b * g) = (normalizedBorelCharacter χ b : ℂ) * f.val.val g := by
  simpa only [ofLinearCharacter_apply, Subgroup.subtype_apply] using f.val.property b g

/-- **Normalized induction from the Borel subgroup.** For a family `χ` of Hecke characters of `K`,
the representation of `GL_ι(𝔸ᶠ)` by right translation on the smooth functions `f` with
`f(b g) = δ(b) ^ (1/2) (∏ i, χ i (b i i)) f(g)` for upper triangular `b`. -/
def normalizedBorelInduction (χ : ι → HeckeCharacter K) :
    Representation ℂ (GL ι (FiniteAdeleRing (𝓞 K) K)) (normalizedBorelInductionSpace χ) :=
  ((ofLinearCharacter (normalizedBorelCharacter χ)).coind
    (upperTriangularGroup ι (FiniteAdeleRing (𝓞 K) K)).subtype).smoothVectors.toRepresentation

/-- The normalized induction is the smooth part of a coinduced representation. -/
theorem normalizedBorelInduction_def (χ : ι → HeckeCharacter K) :
    normalizedBorelInduction χ = ((ofLinearCharacter (normalizedBorelCharacter χ)).coind
      (upperTriangularGroup ι
        (FiniteAdeleRing (𝓞 K) K)).subtype).smoothVectors.toRepresentation :=
  (rfl)

/-- The group acts by right translation. -/
@[simp]
theorem normalizedBorelInduction_apply_val_val (χ : ι → HeckeCharacter K)
    (g x : GL ι (FiniteAdeleRing (𝓞 K) K)) (f) :
    (normalizedBorelInduction χ g f).val.val x = f.val.val (x * g) :=
  (rfl)

/-- The normalized induction is smooth. -/
instance isSmooth_normalizedBorelInduction (χ : ι → HeckeCharacter K) :
    (normalizedBorelInduction χ).IsSmooth := by
  rw [normalizedBorelInduction_def]
  infer_instance

/-- **The normalized induction is admissible**, since the flag variety `GL_ι(𝔸ᶠ) ⧸ B(𝔸ᶠ)` is
compact. -/
instance isAdmissible_normalizedBorelInduction (χ : ι → HeckeCharacter K) :
    IsAdmissible (V := normalizedBorelInductionSpace χ) (normalizedBorelInduction χ) := by
  have : CompactSpace (GL ι (FiniteAdeleRing (𝓞 K) K) ⧸
      (upperTriangularGroup ι (FiniteAdeleRing (𝓞 K) K)).subtype.range) := by
    rw [Subgroup.range_subtype]
    infer_instance
  rw [normalizedBorelInduction_def]
  infer_instance

/-- **The central character of the normalized induction** is the product of the inducing
characters. -/
theorem normalizedBorelInduction_scalar_apply (χ : ι → HeckeCharacter K)
    (z : (FiniteAdeleRing (𝓞 K) K)ˣ) (f) :
    normalizedBorelInduction χ (GeneralLinearGroup.scalar ι z) f =
      ((∏ i, (χ i).finitePart z : ℂˣ) : ℂ) • f := by
  refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
  let d : upperTriangularGroup ι (FiniteAdeleRing (𝓞 K) K) :=
    UpperTriangularGroup.diagonalHom fun _ ↦ z
  have hz : GeneralLinearGroup.scalar ι z = d := by
    rw [UpperTriangularGroup.coe_diagonalHom, diagGL_const]
  rw [normalizedBorelInduction_apply_val_val, ← GeneralLinearGroup.scalar_commute z x, hz,
    normalizedBorelInductionSpace_apply_mul,
    normalizedBorelCharacter_eq_prod_of_forall_diag_eq χ (z := z) (by simp [d])]
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]

section FinitePlace

variable {v : HeightOneSpectrum (𝓞 K)}

/-- The component of the inducing character at a finite place `v` is
`b ↦ δ_v(b) ^ (1/2) ∏ i, χ_{i, v} (b i i)`. -/
theorem normalizedBorelCharacter_ofAdicCompletionUpperTriangular (χ : ι → HeckeCharacter K)
    (b : upperTriangularGroup ι (v.adicCompletion K)) :
    normalizedBorelCharacter χ (FiniteAdeleRing.ofAdicCompletionUpperTriangular K v b) =
      borelModulusChar ((normPow K 2⁻¹).finiteComponent v : (v.adicCompletion K)ˣ →* ℂˣ)
        (UpperTriangularGroup.diag b) *
        ∏ i, (χ i).finiteComponent v (UpperTriangularGroup.diag b i) := by
  simp [normalizedBorelCharacter_apply, borelModulusChar_apply, finitePart_unitsOfAdicCompletion,
    -finitePart_apply]

/-- A Hecke character that is unramified at `v` is trivial on the diagonal entries of an upper
triangular matrix in `GL_ι(𝒪_v)`. -/
theorem finiteComponent_diag_eq_one_of_mem_integralGL {ψ : HeckeCharacter K}
    (hψ : ψ.conductorExponent v = 0) {b : upperTriangularGroup ι (v.adicCompletion K)}
    (hb : (b : GL ι (v.adicCompletion K)) ∈
      integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι) (i : ι) :
    ψ.finiteComponent v (UpperTriangularGroup.diag b i) = 1 :=
  (ψ.conductorExponent_eq_zero_iff v).1 hψ _ <|
    v.range_unitsMap_adicCompletionIntegers_eq_unitFiltration_zero (K := K) ▸
      diag_mem_range_unitsMap_of_mem_integralGL hb i

/-- If all characters are unramified at `v`, then the component of the inducing character at `v` is
trivial on the integral matrices. -/
theorem normalizedBorelCharacter_ofAdicCompletionUpperTriangular_eq_one_of_mem_integralGL
    {χ : ι → HeckeCharacter K} (hχ : ∀ i, (χ i).conductorExponent v = 0)
    {b : upperTriangularGroup ι (v.adicCompletion K)}
    (hb : (b : GL ι (v.adicCompletion K)) ∈
      integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι) :
    normalizedBorelCharacter χ (FiniteAdeleRing.ofAdicCompletionUpperTriangular K v b) = 1 := by
  rw [normalizedBorelCharacter_ofAdicCompletionUpperTriangular, borelModulusChar_apply]
  simp [finiteComponent_diag_eq_one_of_mem_integralGL (hχ _) hb, -finiteComponent_apply,
    finiteComponent_diag_eq_one_of_mem_integralGL (conductorExponent_normPow _ v) hb]

/-- **The Satake parameters of the normalized induction for `GL₂`.** At every finite place `v` where
the Hecke characters `χ 0` and `χ 1` are unramified, the normalized induction has the Satake
parameter `diag(χ₀(ϖ), χ₁(ϖ))`, for any uniformizer `ϖ` at `v`. -/
theorem hasSatakeParameterAt_normalizedBorelInduction {χ : Fin 2 → HeckeCharacter K}
    (hχ : ∀ i, (χ i).conductorExponent v = 0) {ϖ : v.adicCompletionIntegers K}
    {π : (v.adicCompletion K)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ϖ = π) :
    HasSatakeParameterAt (V := normalizedBorelInductionSpace χ) (normalizedBorelInduction χ) v
      (GeneralLinearGroup.diagonal fun i ↦ (χ i).finiteComponent v π) := by
  have hval : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1) :=
    hπ ▸ v.valued_algebraMap_eq_exp_neg_one_of_irreducible hϖ
  have : (ofLinearCharacter (normalizedBorelCharacter χ)).IsSmooth :=
    isSmooth_ofLinearCharacter_iff.2 (isSmoothCharacter_normalizedBorelCharacter χ)
  -- the square root of the modulus at a uniformizer
  have hν : ((normPow K 2⁻¹).finiteComponent v π : ℂ) =
      (√(Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) : ℂ)⁻¹ := by
    rw [coe_finiteComponent_normPow_of_valued_eq_exp_neg_one _ v hval,
      v.natCard_residueField_adicCompletionIntegers_eq_absNorm (K := K), Complex.cpow_neg,
      ← Complex.natCast_cpow_one_half, one_div]
  have h := hasSatakeParameter_coind_diagonal hϖ hπ
    (σ := (ofLinearCharacter (normalizedBorelCharacter χ)).comp
      (FiniteAdeleRing.ofAdicCompletionUpperTriangular K v))
    (z := fun i ↦ (χ i).finiteComponent v π) (fun b hb ↦ ?_) ?_ ?_
  · rw [normalizedBorelInduction_def]
    refine h.hasSatakeParameterAt_smoothVectors_coind
      (fun b hb ↦ (FiniteAdeleRing.ofAdicCompletionGL_mem_upperTriangularGroup_iff v).2 hb)
      (fun b hb ↦ ?_) fun b ↦ by
        rw [MonoidHom.comp_apply]
        exact congrArg _ (Subtype.ext (FiniteAdeleRing.coe_ofAdicCompletionUpperTriangular v b))
    rw [Subgroup.mem_comap, ← UpperTriangularGroup.coe_map _ ⟨b, hb⟩]
    exact Subtype.property _
  · ext
    simp [ofLinearCharacter_apply,
      normalizedBorelCharacter_ofAdicCompletionUpperTriangular_eq_one_of_mem_integralGL hχ hb]
  · rw [MonoidHom.comp_apply, ofLinearCharacter_apply,
      normalizedBorelCharacter_ofAdicCompletionUpperTriangular, borelModulusChar_eq_prod_zpow_fin,
      UpperTriangularGroup.diag_diagonalHom]
    simp [hν, -finiteComponent_apply]
  · rw [MonoidHom.comp_apply, ofLinearCharacter_apply,
      normalizedBorelCharacter_ofAdicCompletionUpperTriangular, borelModulusChar_eq_prod_zpow_fin,
      UpperTriangularGroup.diag_diagonalHom]
    simp [hν, -finiteComponent_apply]

end FinitePlace

/-- **The Satake parameters of the normalized induction for `GL₂` in terms of idele classes.** At
every finite place `v` where the Hecke characters `χ 0` and `χ 1` are unramified, the normalized
induction has the Satake parameter `diag(χ₀(c), χ₁(c))`, for the prime idele class `c` at `v`. -/
theorem hasSatakeParameterAt_normalizedBorelInduction_primeIdeleClass {K : Type} [Field K]
    [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {χ : Fin 2 → HeckeCharacter K}
    (hχ : ∀ i, (χ i).conductorExponent v = 0) :
    HasSatakeParameterAt (V := normalizedBorelInductionSpace χ) (normalizedBorelInduction χ) v
      (GeneralLinearGroup.diagonal fun i ↦ χ i (ClassFieldTheory.primeIdeleClass K v)) := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ :=
    IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit (v.adicCompletionIntegers K)
      (v.adicCompletion K)
  have hval : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1) :=
    hπ ▸ v.valued_algebraMap_eq_exp_neg_one_of_irreducible hϖ
  simpa only [finiteComponent_eq_apply_primeIdeleClass (hχ _) hval] using
    hasSatakeParameterAt_normalizedBorelInduction hχ hϖ hπ

end TauCeti.GlobalNumberFields.HeckeCharacter
