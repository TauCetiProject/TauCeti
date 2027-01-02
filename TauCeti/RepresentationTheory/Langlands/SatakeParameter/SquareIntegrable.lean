/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.FiniteAdeleRing
public import TauCeti.RepresentationTheory.Smooth.SquareIntegrable.Basic
import TauCeti.Analysis.Asymptotics.DifferenceEquation.Comparison
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Commutator
import TauCeti.NumberTheory.HeckeRing.GL2.SphericalFunction
import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Function.MatrixCoefficient
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.Ideal.Quotient.Regular

/-!
# Representations of `GL₂` with a Satake parameter are not square-integrable

Let `F` be a nonarchimedean local field with ring of integers `𝒪` and residue field of `q` elements,
and let `ρ` be a representation of `GL₂(F)` over a field `E`, with nonzero vectors fixed by `GL₂(𝒪)`
on which the spherical Hecke algebra acts through a character. Then `ρ` is not
`ι`-square-integrable modulo the centre for any embedding `ι : E →+* ℂ`, and neither is a twist of
`ρ` by a character. For `E = ℂ` and `ι = RingHom.id ℂ` this says that an unramified representation
of `GL₂(F)` is never essentially square-integrable. Neither irreducibility nor smoothness of `ρ` is
assumed.

For the group `Dˣ` of a quaternion division algebra `D` over a number field, the
infinite-dimensional automorphic representations correspond to cuspidal representations of `GL₂`
that are square-integrable modulo the centre at every finite place where `D` ramifies. The result
above says that such a representation of `GL₂` has no Satake parameter at these places. In
particular it is not a representation that is unramified there. This is one reason why the target of
a functorial transfer is assumed to be quasi-split.

## The proof

Absolute values of elements of `E` are taken after applying `ι`. Let `φ` be the spherical function,
`t = diag(ϖ, 1)` for a uniformizer `ϖ`, and `c` the value of the central character at `ϖ`, so that
`|c| = 1`. The elements `!![1, b; 0, 1] t ^ m`, for `m : ℕ` and `b` modulo `ϖ ^ m`, lie in distinct
cosets of `Z GL₂(𝒪)`, and `φ` has the value `φ(t ^ m)` there. So if `ρ` is `ι`-square-integrable
modulo `Z`, then `∑ q ^ m |φ(t ^ m)| ^ 2` converges. On the other hand
`q φ(t ^ (m + 2)) + c φ(t ^ m) = (q + 1) φ(t) φ(t ^ (m + 1))`. A solution of this recurrence that is
so small is geometric (`TauCeti.exists_forall_eq_mul_pow_of_isLittleO_pow`), so
`φ(t ^ m) = φ(t) ^ m`, and then the recurrence gives `φ(t) ^ 2 = c`. Hence `|φ(t ^ m)| = 1` for all
`m`, and the sum diverges. For a twist by `χ` the same argument applies to `χ φ`. This uses neither
the classification of the irreducible representations nor Macdonald's formula for `φ`.

## Main results

* `Representation.HasSphericalCharacter.not_isIotaSquareIntegrableMod_charTwist_fin_two`: no twist
  of a representation of `GL₂(F)` with a spherical character is `ι`-square-integrable modulo the
  centre.
* `Representation.HasSatakeParameter.not_isIotaSquareIntegrableMod_charTwist_fin_two`: the same for
  a complex representation with a Satake parameter.
* `Representation.HasSatakeParameterAt.not_isIotaSquareIntegrableMod_charTwist_fin_two`: the same
  for the restriction to `GL₂(F_v)` of a representation of `GL₂` over the finite adeles.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, LNM 114, Springer (1970), §§14
  and 16.
* I. G. Macdonald, *Spherical functions on a group of p-adic type*, Publ. Ramanujan Inst. 2 (1971),
  Chapter V.
* D. Bump, *Automorphic Forms and Representations*, §4.6.
-/

public section

open Asymptotics Filter HeckeRing.GLn IsDedekindDomain Matrix MeasureTheory TauCeti ValuativeRel

namespace Representation

section LocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F))]
  {μ : Measure (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F))} [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]

section Field

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V] {ι : E →+* ℂ}
  {ρ : Representation E (GL (Fin 2) F) V}
  {θ : (integralGL 𝒪[F] F (Fin 2)).HeckeFunctionAlgebra E →ₐ[E] E}

/-- If the twist of `ρ` by `χ` is `ι`-square-integrable modulo the centre, then the square of
`q ^ m ι (χ(t) ^ m φ(t ^ m))` is `o(q ^ m)`, where `t = diag(ϖ, 1)` and `q` is the order of the
residue field. -/
private theorem isLittleO_pow_mul_sphericalFunction_sq
    (h : ρ.HasSphericalCharacter (integralGL 𝒪[F] F (Fin 2)) θ) {χ : GL (Fin 2) F →* Eˣ}
    (hσ : IsIotaSquareIntegrableMod ι (charTwist χ ρ) (Subgroup.center (GL (Fin 2) F)) μ)
    {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {π : Fˣ} (hπ : algebraMap 𝒪[F] F ϖ = π) :
    (fun m ↦ ((Nat.card (𝒪[F] ⧸ Ideal.span {ϖ}) : ℂ) ^ m *
      ι (χ (GeneralLinearGroup.diagonal ![π, 1]) ^ m *
        θ.sphericalFunction (GeneralLinearGroup.diagonal ![π, 1] ^ m))) ^ 2) =o[atTop]
      fun m ↦ (Nat.card (𝒪[F] ⧸ Ideal.span {ϖ}) : ℝ) ^ m := by
  have := ι.charZero
  have := hσ.toIsSmooth
  -- `π` is an element of `F` other than `0` and `1`, so `χ` depends only on the determinant
  have hπ1 : (π : F) ≠ 1 := fun h1 ↦ hϖ.not_isUnit <|
    (FaithfulSMul.algebraMap_eq_one_iff 𝒪[F] F).1 (hπ.trans h1) ▸ isUnit_one
  set t : GL (Fin 2) F := GeneralLinearGroup.diagonal ![π, 1]
  -- the term for `m` is the sum of `|ι (χ φ)| ^ 2` over the elements `!![1, b; 0, 1] * t ^ m` for
  -- `b` modulo `ϖ ^ m`, which lie in distinct cosets
  let x : (Σ m : ℕ, 𝒪[F] ⧸ Ideal.span {ϖ ^ m}) → GL (Fin 2) F := fun p ↦
    transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (algebraMap 𝒪[F] F p.2.out) * t ^ p.1
  have hx (p) : χ (x p) * θ.sphericalFunction (x p) =
      (χ t : E) ^ p.1 * θ.sphericalFunction (t ^ p.1) := by
    have h1 : χ (x p) = χ t ^ p.1 := by
      rw [← map_pow]
      exact GeneralLinearGroup.map_eq_map_of_det_eq π.ne_zero hπ1 χ (by simp [x])
    have h2 : θ.sphericalFunction (x p) = θ.sphericalFunction (t ^ p.1) :=
      θ.biInvariant_sphericalFunction.mul_left _ (transvectionUnit_algebraMap_mem_integralGL _ _)
    rw [h1, h2, Units.val_pow_eq_pow_val]
  have hK := isOpen_integralGL_integer F (Fin 2)
  obtain ⟨l, hl, v, hlv, hg⟩ :=
    h.exists_matrixCoefficient_charTwist_eq hK (isCompact_integralGL_integer F (Fin 2))
      (hasUnitProOrder_of_algebra E) χ
  have hsum := hσ.summable_norm_matrixCoefficient_sq hl v hK (x := x) <| by
    rintro ⟨m, b⟩ ⟨n, c⟩ hbc
    obtain ⟨rfl, hbc⟩ : m = n ∧ c.out - b.out ∈ Ideal.span {ϖ ^ m} :=
      (transvectionUnit_mul_diagGL_pow_inv_mul_mem_center_sup_integralGL_iff hϖ.not_isUnit hπ).1 hbc
    rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out] at hbc
    rw [hbc]
  simp only [hg, hx, map_mul ι _ (l v), norm_mul _ (ι (l v)), mul_pow _ ‖ι (l v)‖] at hsum
  have hlim := ((summable_mul_right_iff (by simpa using hlv)).1 hsum).sigma.tendsto_atTop_zero
  simp only [tsum_const, Ideal.natCard_quotient_span_singleton_pow
    (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero), nsmul_eq_mul, Nat.cast_pow] at hlim
  refine .of_norm_left <| (isLittleO_iff_tendsto' (.of_forall fun m h0 ↦ ?_)).2
    (hlim.congr fun m ↦ ?_)
  · simp [pow_eq_zero_iff'.1 h0]
  · rw [norm_pow, norm_mul, norm_pow, Complex.norm_natCast, mul_pow, sq (_ ^ m)]
    field_simp

omit [MeasurableSpace (GL (Fin 2) F)]
  [BorelSpace (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F))] in
/-- If the twist of `ρ` by `χ` has a central character that is unitary at `ι`, then
`|ι (χ(t) ^ 2 φ(ϖ))| = 1`, where `t = diag(ϖ, 1)`, since `χ(t) ^ 2 φ(ϖ)` is the value of the central
character of the twist at the scalar matrix `ϖ`. -/
private theorem norm_sphericalFunction_scalar_eq_one
    (h : ρ.HasSphericalCharacter (integralGL 𝒪[F] F (Fin 2)) θ) {χ : GL (Fin 2) F →* Eˣ}
    (hσ : HasIotaUnitaryCentralCharacter ι (charTwist χ ρ) (Subgroup.center (GL (Fin 2) F)).subtype)
    {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {π : Fˣ} (hπ : algebraMap 𝒪[F] F ϖ = π) :
    ‖ι (χ (GeneralLinearGroup.diagonal ![π, 1]) ^ 2 *
      θ.sphericalFunction (GeneralLinearGroup.scalar (Fin 2) π))‖ = 1 := by
  -- `π` is an element of `F` other than `0` and `1`, so `χ` depends only on the determinant
  have hπ1 : (π : F) ≠ 1 := fun h1 ↦ hϖ.not_isUnit <|
    (FaithfulSMul.algebraMap_eq_one_iff 𝒪[F] F).1 (hπ.trans h1) ▸ isUnit_one
  have hχz : χ (GeneralLinearGroup.scalar (Fin 2) π) =
      χ (GeneralLinearGroup.diagonal ![π, 1]) ^ 2 := by
    rw [← map_pow]
    exact GeneralLinearGroup.map_eq_map_of_det_eq π.ne_zero hπ1 χ
      (by simp [GeneralLinearGroup.det_scalar])
  obtain ⟨ω, hω, hω1⟩ := (hasIotaUnitaryCentralCharacter_iff ι _ _).1 hσ
  have := h.nontrivial
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : weightSpace (ρ.comp (integralGL 𝒪[F] F _).subtype) 1)
  have hωv := hω ⟨_, scalar_mem_center π⟩ v
  rw [Subgroup.subtype_apply, charTwist_apply_apply,
    h.apply_eq_sphericalFunction_smul_of_mem_normalizer hv
      (Subgroup.center_le_normalizer _ (scalar_mem_center π)), smul_smul, hχz,
    Units.val_pow_eq_pow_val] at hωv
  rw [smul_left_injective E (fun h0 ↦ hv0 (Subtype.ext h0)) hωv, hω1]

/-- **Unramified representations of `GL₂` are not essentially square-integrable.** Let `F` be a
nonarchimedean local field and `ρ` a representation of `GL₂(F)` over a field `E`, with nonzero
vectors fixed by `GL₂(𝒪)` on which the spherical Hecke algebra acts through a character. Then no
twist of `ρ` by a character `χ` is `ι`-square-integrable modulo the centre, for every embedding
`ι : E →+* ℂ` and every left-invariant measure that is positive on nonempty open sets, for instance
a Haar measure. Neither `ρ` nor `χ` is assumed smooth. -/
theorem HasSphericalCharacter.not_isIotaSquareIntegrableMod_charTwist_fin_two
    (h : ρ.HasSphericalCharacter (integralGL 𝒪[F] F (Fin 2)) θ) (χ : GL (Fin 2) F →* Eˣ) :
    ¬ IsIotaSquareIntegrableMod ι (charTwist χ ρ) (Subgroup.center (GL (Fin 2) F)) μ := by
  intro hσ
  have := ι.charZero
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let π : Fˣ := Units.mk0 (algebraMap 𝒪[F] F ϖ) (by simpa using hϖ.ne_zero)
  have hπ : algebraMap 𝒪[F] F ϖ = π := rfl
  have : (Ideal.span {ϖ}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  have : Finite (𝒪[F] ⧸ Ideal.span {ϖ}) := hϖ.maximalIdeal_eq ▸ inferInstanceAs (Finite 𝓀[F])
  set t : GL (Fin 2) F := GeneralLinearGroup.diagonal ![π, 1] with ht
  have hc := norm_sphericalFunction_scalar_eq_one h hσ.hasIotaUnitaryCentralCharacter hϖ hπ
  set q := Nat.card (𝒪[F] ⧸ Ideal.span {ϖ})
  have hq : (1 : ℝ) ≤ q := mod_cast Nat.card_pos
  have hqC : (q : ℂ) ≠ 0 := mod_cast Nat.card_pos.ne'
  -- `w m = q ^ m χ(t) ^ m φ(t ^ m)` solves a recurrence with constant coefficients
  let w (m : ℕ) : ℂ := q ^ m * ι (χ t ^ m * θ.sphericalFunction (t ^ m))
  set c := ι (χ t ^ 2 * θ.sphericalFunction (GeneralLinearGroup.scalar (Fin 2) π))
  have hw (m : ℕ) : w (m + 2) + -((q + 1) / q * w 1) * w (m + 1) + q * c * w m = 0 := by
    have hrec := congrArg (fun a ↦ ι (χ t ^ (m + 2) * a)) <| θ.sphericalFunction_diagGL_pow_add_two
      (fun _ ↦ Nat.cast_ne_zero.2 Subgroup.IsFiniteRelIndex.relIndex_ne_zero) hπ m
    simp only [← ht, map_mul, map_add, map_pow, map_natCast, map_one, pow_one, w, c] at hrec ⊢
    field_simp
    linear_combination (q : ℂ) ^ (m + 1) * hrec
  have hw0 : w 0 = 1 := by simp [w]
  -- It is small, so `w m = r ^ m` with `|r| ^ 2 < q`. But `r ^ 2 = q ^ 2 c` and `|c| = 1`.
  obtain ⟨r, hr, hroot, hwr⟩ := exists_forall_eq_mul_pow_of_isLittleO_pow (w := w)
    (zero_lt_one.trans_le hq) (by simp [hc]) hw (fun h ↦ by simp [h] at hw0)
    (isLittleO_pow_mul_sphericalFunction_sq h hσ hϖ hπ)
  have hr2 : r ^ 2 = q ^ 2 * c := by
    rw [hwr 1, hw0] at hroot
    field_simp at hroot
    linear_combination -hroot
  rw [← norm_pow, hr2, norm_mul, hc, norm_pow, Complex.norm_natCast] at hr
  nlinarith

/-- A representation of `GL₂(F)` over a field `E` with a spherical character is not
`ι`-square-integrable modulo the centre, for every embedding `ι : E →+* ℂ`. -/
theorem HasSphericalCharacter.not_isIotaSquareIntegrableMod_fin_two
    (h : ρ.HasSphericalCharacter (integralGL 𝒪[F] F (Fin 2)) θ) :
    ¬ IsIotaSquareIntegrableMod ι ρ (Subgroup.center (GL (Fin 2) F)) μ := by
  simpa using h.not_isIotaSquareIntegrableMod_charTwist_fin_two (ι := ι) (μ := μ) 1

end Field

/-- **A representation of `GL₂(F)` with a Satake parameter is not essentially square-integrable**:
none of its twists by characters is `ι`-square-integrable modulo the centre, for every embedding
`ι : ℂ →+* ℂ`. The usual notion of square-integrability is the case `ι = RingHom.id ℂ`. -/
theorem HasSatakeParameter.not_isIotaSquareIntegrableMod_charTwist_fin_two {V : Type*}
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin 2) F) V} {s : GL (Fin 2) ℂ}
    (h : ρ.HasSatakeParameter 𝒪[F] s) (ι : ℂ →+* ℂ) (χ : GL (Fin 2) F →* ℂˣ) :
    ¬ IsIotaSquareIntegrableMod ι (charTwist χ ρ) (Subgroup.center (GL (Fin 2) F)) μ :=
  have ⟨_, hθ, _⟩ := h.exists_hasSphericalCharacter
  hθ.not_isIotaSquareIntegrableMod_charTwist_fin_two χ

end LocalField

/-- **A representation of `GL₂(𝔸ᶠ)` with a Satake parameter at `v` is not essentially
square-integrable at `v`**: no twist by a character of its restriction to `GL₂(F_v)` is
`ι`-square-integrable modulo the centre, for every embedding `ι : ℂ →+* ℂ`. The usual notion of
square-integrability is the case `ι = RingHom.id ℂ`. -/
theorem HasSatakeParameterAt.not_isIotaSquareIntegrableMod_charTwist_fin_two {O F V : Type*}
    [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F] [Algebra O F]
    [IsFractionRing O F] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) (FiniteAdeleRing O F)) V}
    {v : HeightOneSpectrum O} [MeasurableSpace (GL (Fin 2) (v.adicCompletion F))]
    [BorelSpace (GL (Fin 2) (v.adicCompletion F) ⧸
      Subgroup.center (GL (Fin 2) (v.adicCompletion F)))]
    {μ : Measure (GL (Fin 2) (v.adicCompletion F) ⧸
      Subgroup.center (GL (Fin 2) (v.adicCompletion F)))} [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {s : GL (Fin 2) ℂ} (h : ρ.HasSatakeParameterAt v s) (ι : ℂ →+* ℂ)
    (χ : GL (Fin 2) (v.adicCompletion F) →* ℂˣ) :
    ¬ IsIotaSquareIntegrableMod ι
      (charTwist χ (ρ.comp (FiniteAdeleRing.ofAdicCompletionGL F v)))
      (Subgroup.center (GL (Fin 2) (v.adicCompletion F))) μ := by
  obtain ⟨θ, hθ⟩ := exists_hasSatakeParameterAt_iff.1 ⟨s, h⟩
  -- The ring of integers `𝒪_v` is the ring `𝒪[F_v]` of the canonical valuation of `F_v`.
  have key (S : Subring (v.adicCompletion F)) (hS : 𝒪[v.adicCompletion F] = S)
      {θ : (integralGL S (v.adicCompletion F) (Fin 2)).HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ}
      (hθ : HasSphericalCharacter (integralGL S (v.adicCompletion F) (Fin 2))
        (ρ.comp (FiniteAdeleRing.ofAdicCompletionGL F v)) θ) :
      ¬ IsIotaSquareIntegrableMod ι
        (charTwist χ (ρ.comp (FiniteAdeleRing.ofAdicCompletionGL F v)))
        (Subgroup.center (GL (Fin 2) (v.adicCompletion F))) μ := by
    subst hS
    exact hθ.not_isIotaSquareIntegrableMod_charTwist_fin_two χ
  -- The algebra structures of a valuation subring and of its underlying subring agree by unfolding.
  exact key _ v.integer_eq_adicCompletionIntegers hθ

end Representation
