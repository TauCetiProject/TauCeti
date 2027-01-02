/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.FiniteAdeleRing
public import TauCeti.RepresentationTheory.Smooth.SquareIntegrable.Basic
import Mathlib.Analysis.Real.Sqrt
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
`q φ(t ^ (m + 2)) + c φ(t ^ m) = (q + 1) φ(t) φ(t ^ (m + 1))`, and no solution of this recurrence
with `φ(1) = 1` is so small. For a twist by `χ` the same argument applies to `χ φ`. This uses
neither the classification of the irreducible representations nor Macdonald's formula for `φ`.

## Main results

* `TauCeti.not_tendsto_pow_mul_norm_sq_of_recurrence`: no solution of the recurrence with first
  value `1` is so small, if `|q| ≥ 1` and `|c| ≥ 1`.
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

open Filter HeckeRing.GLn IsDedekindDomain Matrix MeasureTheory TauCeti ValuativeRel
open scoped Topology

namespace TauCeti

open Asymptotics in
/-- **A recurrence without small solutions.** Let `‖q‖ ≥ 1` and `‖c‖ ≥ 1`, and let `b` be a
sequence with `b 0 = 1` and `q * b (m + 2) + c * b m = (q + 1) * (b 1 * b (m + 1))`, the recurrence
of the values of a spherical function of `GL₂` at the powers of `diag(ϖ, 1)`
(`AlgHom.sphericalFunction_diagGL_pow_add_two`). Then `‖q‖ ^ m * ‖b m‖ ^ 2` does not tend to
zero. -/
theorem not_tendsto_pow_mul_norm_sq_of_recurrence {𝕜 : Type*} [NormedField 𝕜] {q c : 𝕜}
    {b : ℕ → 𝕜} (hq : 1 ≤ ‖q‖) (hc : 1 ≤ ‖c‖) (h0 : b 0 = 1)
    (hb : ∀ m, q * b (m + 2) + c * b m = (q + 1) * (b 1 * b (m + 1))) :
    ¬ Tendsto (fun m ↦ ‖q‖ ^ m * ‖b m‖ ^ 2) atTop (𝓝 0) := by
  intro hlim
  have hq0 : 0 < ‖q‖ := zero_lt_one.trans_le hq
  have hqC : q ≠ 0 := norm_pos_iff.1 hq0
  -- `w m = q ^ m * b m` solves `w (m + 2) - (q + 1) b₁ w (m + 1) + c q w m = 0`
  let w : ℕ → 𝕜 := fun m ↦ q ^ m * b m
  have hw (m : ℕ) : w (m + 2) + -((q + 1) * b 1) * w (m + 1) + c * q * w m = 0 := by
    simp only [w]
    linear_combination q ^ (m + 1) * hb m
  -- and it is `o(√‖q‖ ^ m)`
  have hwo : w =o[atTop] fun m ↦ √‖q‖ ^ m := by
    have h : (fun m ↦ w m ^ 2) =o[atTop] fun m ↦ (√‖q‖ ^ m) ^ 2 := by
      refine .of_norm_left <| (isLittleO_iff_tendsto' (.of_forall fun m h ↦
        absurd h (by positivity))).2 (hlim.congr fun m ↦ ?_)
      rw [← pow_mul, mul_comm m, pow_mul, Real.sq_sqrt hq0.le, eq_div_iff (by positivity)]
      simp only [w, norm_pow, norm_mul]
      ring
    exact h.of_pow two_ne_zero
  have hshift {v : ℕ → 𝕜} (hv : v =o[atTop] fun m ↦ √‖q‖ ^ m) :
      (fun m ↦ v (m + 1)) =o[atTop] fun m ↦ √‖q‖ ^ m :=
    (hv.comp_tendsto (tendsto_add_atTop_nat 1)).trans_isBigO
      ((isBigO_const_mul_self √‖q‖ _ _).congr_left fun m ↦ by simp [pow_succ, mul_comm])
  -- so its Casoratian with its shift vanishes
  have hC := casoratian_eq_zero_of_isLittleO_pow (n₁ := 0) (f := fun _ ↦ -((q + 1) * b 1))
    (g := fun _ ↦ c * q) (w := w) (v := fun m ↦ w (m + 1)) hq0
    (fun _ _ ↦ by simpa using le_mul_of_one_le_left hq0.le hc) (fun m _ ↦ hw m)
    (fun m _ ↦ hw (m + 1))
    (((hwo.mul (hshift (hshift hwo))).sub ((hshift hwo).mul (hshift hwo))).congr_right fun m ↦ by
      rw [← mul_pow, Real.mul_self_sqrt hq0.le]) le_rfl
  -- which says that `b 1 ^ 2 = c`, and then `b m = b 1 ^ m` has absolute value at least `1`
  have hb1 : b 1 ^ 2 = c := by
    have h := hb 0
    simp only [w, h0] at hC h
    refine mul_left_cancel₀ hqC ?_
    linear_combination hC - q * h
  have hpow (m : ℕ) : b m = b 1 ^ m := by
    induction m using Nat.twoStepInduction with
    | zero => simpa using h0
    | one => simp
    | more m ih ih' =>
      refine mul_left_cancel₀ hqC ?_
      linear_combination hb m + (q + 1) * b 1 * ih' - c * ih + b 1 ^ m * hb1
  have hnorm : 1 ≤ ‖b 1‖ := by
    rwa [← one_le_sq_iff₀ (norm_nonneg _), ← norm_pow, hb1]
  refine (zero_lt_one.trans_le (ge_of_tendsto' hlim fun m ↦ ?_)).false
  rw [hpow m, norm_pow]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) (one_le_pow₀ (one_le_pow₀ hnorm))

end TauCeti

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

/-- If the twist of `ρ` by `χ` is `ι`-square-integrable modulo the centre, then
`q ^ m |ι (χ(t) ^ m φ(t ^ m))| ^ 2` tends to zero, where `t = diag(ϖ, 1)` and `q` is the order of
the residue field. -/
private theorem tendsto_pow_mul_norm_sphericalFunction_sq
    (h : ρ.HasSphericalCharacter (integralGL 𝒪[F] F (Fin 2)) θ) {χ : GL (Fin 2) F →* Eˣ}
    (hσ : IsIotaSquareIntegrableMod ι (charTwist χ ρ) (Subgroup.center (GL (Fin 2) F)) μ)
    {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {π : Fˣ} (hπ : algebraMap 𝒪[F] F ϖ = π) :
    Tendsto (fun m ↦ (Nat.card (𝒪[F] ⧸ Ideal.span {ϖ}) : ℝ) ^ m *
      ‖ι (χ (GeneralLinearGroup.diagonal ![π, 1]) ^ m *
        θ.sphericalFunction (GeneralLinearGroup.diagonal ![π, 1] ^ m))‖ ^ 2) atTop (𝓝 0) := by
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
  simpa only [tsum_const, Ideal.natCard_quotient_span_singleton_pow
    (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero), nsmul_eq_mul, Nat.cast_pow] using hlim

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
  -- `π` is an element of `F` other than `0` and `1`, so `χ` depends only on the determinant
  have hπ1 : (π : F) ≠ 1 := fun h1 ↦ hϖ.not_isUnit <|
    (FaithfulSMul.algebraMap_eq_one_iff 𝒪[F] F).1 (hπ.trans h1) ▸ isUnit_one
  have hχz : χ (GeneralLinearGroup.scalar (Fin 2) π) = χ t ^ 2 := by
    rw [← map_pow]
    exact GeneralLinearGroup.map_eq_map_of_det_eq π.ne_zero hπ1 χ
      (by simp [t, GeneralLinearGroup.det_scalar])
  -- the value of `χ φ` at the scalar matrix `π` is that of the central character of the twist
  have hc : ‖ι (χ t ^ 2 * θ.sphericalFunction (GeneralLinearGroup.scalar (Fin 2) π))‖ = 1 := by
    obtain ⟨ω, hω, hω1⟩ :=
      (hasIotaUnitaryCentralCharacter_iff ι _ _).1 hσ.hasIotaUnitaryCentralCharacter
    have := h.nontrivial
    obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : weightSpace (ρ.comp (integralGL 𝒪[F] F _).subtype) 1)
    have hωv := hω ⟨_, scalar_mem_center π⟩ v
    rw [Subgroup.subtype_apply, charTwist_apply_apply,
      h.apply_eq_sphericalFunction_smul_of_mem_normalizer hv
        (Subgroup.center_le_normalizer _ (scalar_mem_center π)), smul_smul, hχz,
      Units.val_pow_eq_pow_val] at hωv
    rw [smul_left_injective E (fun h0 ↦ hv0 (Subtype.ext h0)) hωv, hω1]
  have hlim := tendsto_pow_mul_norm_sphericalFunction_sq h hσ hϖ hπ
  rw [← Complex.norm_natCast] at hlim
  have hq : 1 ≤ ‖(Nat.card (𝒪[F] ⧸ Ideal.span {ϖ}) : ℂ)‖ := by
    rw [Complex.norm_natCast]
    exact_mod_cast Nat.card_pos
  refine not_tendsto_pow_mul_norm_sq_of_recurrence hq hc.ge (by simp) (fun m ↦ ?_) hlim
  have hrec := congrArg (fun a ↦ ι (χ t ^ (m + 2) * a)) <| θ.sphericalFunction_diagGL_pow_add_two
    (fun _ ↦ Nat.cast_ne_zero.2 Subgroup.IsFiniteRelIndex.relIndex_ne_zero) hπ m
  simp only [← ht, map_mul, map_add, map_pow, map_natCast, map_one, pow_one] at hrec ⊢
  linear_combination hrec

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
