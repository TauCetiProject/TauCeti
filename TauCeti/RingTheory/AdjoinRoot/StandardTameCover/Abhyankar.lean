/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.KummerSplit
public import TauCeti.RingTheory.RamificationInertia.TamelyRamifiedAlong

import TauCeti.AlgebraicGeometry.FiniteEtale.RegularDivisor
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Henselian
import TauCeti.RingTheory.DiscreteValuationRing.Kummer.Characterization
import TauCeti.RingTheory.DiscreteValuationRing.MinimalPrime
import TauCeti.RingTheory.Etale.IntegralClosure
import TauCeti.RingTheory.Henselian.Strict
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.IntegralClosure.ReducedArtinian
import TauCeti.RingTheory.Localization.AtPrime.FractionRing
import TauCeti.RingTheory.Localization.Integral
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.RamificationInertia.ResidueFieldIntegralClosure
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.OfQuotient
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.Smooth.IntegralClosure

/-!
# Abhyankar's lemma over a strictly henselian base

Let `A` be a strictly henselian Noetherian local ring and `f ∈ 𝔪_A` a nonzerodivisor with
`A ⧸ (f)` regular. Then `A` is a regular local domain, `(f)` is prime, and the local ring `A_(f)`
is a discrete valuation ring with uniformizer `f`. Let `A_f` be a localization of `A` away from `f`,
`S_f` a finite étale `A_f`-algebra, and `C` the integral closure of `A` in `S_f`. This file proves
the local case of Abhyankar's lemma for a regular divisor (Stacks, Lemma 58.31.5 (0EYG)): if `C` is
tamely ramified along `f` (`TauCeti.Algebra.IsTamelyRamifiedAlong`), then `C` is `A`-isomorphic to
a finite product of standard tamely ramified covers `A[x]/(x^{eᵢ} − f)` with `eᵢ ≥ 1` invertible
in `A` (`TauCeti.IsFiniteProductOfStandardTameCovers A C f`).

## Mathematical overview

Write `K` for the fraction field of `A`, `L` for a field factor of the generic fibre
`K ⊗[A_f] S_f`, `A' = A[x]/(x^e − f)` for a root cover and `K'` for its fraction field.

1. **Tameness on the generic fibre.** The ring `C` is integrally closed in the reduced Artinian ring
   `K ⊗[A_f] S_f`, hence normal, so tameness of `C` along `f` says that each `L` is tamely ramified
   with respect to `A_(f)` (`TauCeti.Algebra.isTamelyRamifiedWRT_iff_forall_liesOver`). Let `e` be
   the product of the common tame exponents of the factors `L`
   (`TauCeti.Algebra.IsTamelyRamifiedWRT.exists_isUnit_forall_ramificationIdx_dvd`); it is
   invertible in the residue field of `A_(f)`, that is, `¬ f ∣ e`.
2. **The Kummer base.** The root cover `A'` is a regular local ring with `A' ⧸ (x) ≃ A ⧸ (f)`, and
   the integral closure `A₁` of `A_(f)` in `K'` is its local ring at the prime `(x)`.
3. **Abhyankar's lemma for discrete valuation rings.** Every field factor `E` of `K' ⊗[K] L` is
   unramified with respect to `A₁` (Stacks 0BRM,
   `TauCeti.Algebra.IsTamelyRamifiedWRT.isUnramifiedWRT_of_surjective_of_pow_eq_of_irreducible`).
4. **Purity.** So the integral closure `B` of `A'` in `E` is unramified along `x`. It is étale over
   `A'` away from `x`, being a direct factor of the integral closure of `A'_x` in the generic fibre
   of the finite étale `A'_x`-algebra `A'_x ⊗[A_f] S_f`. Extension of finite étale covers across the
   regular divisor `x` (Stacks 0EYE, `TauCeti.Algebra.etale_of_isUnramifiedAlong`) makes `B` étale
   over `A'`.
5. **Splitting.** The root cover `A'` is again strictly henselian, so the finite étale domain `B`
   is `A'` itself and `E = K'`. Hence every `L` embeds into `K'` over `K`, and
   `TauCeti.isFiniteProductOfStandardTameCovers_of_forall_algHom` identifies `C`.

## Main results

* `TauCeti.isFiniteProductOfStandardTameCovers_of_isTamelyRamifiedAlong`: over a strictly henselian
  Noetherian local ring with a regular divisor `f`, the normalization of a finite étale cover of the
  complement of `V(f)` that is tamely ramified along `f` is a finite product of standard tamely
  ramified covers.

## References

* [Stacks Project, Lemma 58.31.5](https://stacks.math.columbia.edu/tag/0EYG).
* [Stacks Project, Lemma 58.31.3](https://stacks.math.columbia.edu/tag/0EYE).
* [Stacks Project, Lemma 15.116.4](https://stacks.math.columbia.edu/tag/0BRM).
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XIII, §5.
-/

public section

open IsLocalRing Polynomial TensorProduct

universe u

namespace TauCeti

section KummerBase

variable {A : Type*} [CommRing A] {f : A} {e : ℕ} [(Ideal.span {f}).IsPrime]
  {Aₚ : Type*} [CommRing Aₚ] [Algebra A Aₚ] [IsLocalization.AtPrime Aₚ (Ideal.span {f})]
  {K' : Type*} [Field K'] [Algebra A K'] [Algebra Aₚ K'] [IsScalarTower A Aₚ K']
  [Algebra (standardTameCover A f e) K'] [IsScalarTower A (standardTameCover A f e) K']
  [IsFractionRing (standardTameCover A f e) K'] [IsIntegrallyClosed (standardTameCover A f e)]
  {A₁ : Type*} [CommRing A₁] [IsLocalRing A₁] [Algebra Aₚ A₁] [Algebra A₁ K']
  [IsScalarTower Aₚ A₁ K'] [IsIntegralClosure A₁ Aₚ K'] [Algebra (standardTameCover A f e) A₁]
  [IsScalarTower (standardTameCover A f e) A₁ K']

include Aₚ K' in
/-- **The Kummer base as a local ring of the root cover.** Let `A_(f)` be the localization of `A`
at the prime `(f)`, and let `A₁` be the integral closure of `A_(f)` in a fraction field `K'` of an
integrally closed root cover `A' = A[x]/(x^e − f)`. If `A₁` is local, it is the localization of `A'`
at the prime `(x)`. -/
private theorem isLocalization_atPrime_span_root (he : e ≠ 0)
    [(Ideal.span {AdjoinRoot.root (X ^ e - C f)}).IsPrime] :
    IsLocalization.AtPrime A₁ (Ideal.span {AdjoinRoot.root (X ^ e - C f)}) := by
  have : IsLocalRing Aₚ := IsLocalization.AtPrime.isLocalRing Aₚ (Ideal.span {f})
  have : Algebra.IsIntegral Aₚ A₁ := IsIntegralClosure.isIntegral_algebra Aₚ K'
  have hinj : Function.Injective (algebraMap (standardTameCover A f e) A₁) := by
    refine Function.Injective.of_comp (f := algebraMap A₁ K') ?_
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
    exact IsFractionRing.injective _ K'
  -- An element of `A` maps into the maximal ideal of `A₁` exactly when it lies in `(f)`.
  have hmax (a : A) : algebraMap _ A₁ (algebraMap A (standardTameCover A f e) a) ∈
      maximalIdeal A₁ ↔ a ∈ Ideal.span {f} := by
    have hcomm : algebraMap _ A₁ (algebraMap A (standardTameCover A f e) a) =
        algebraMap Aₚ A₁ (algebraMap A Aₚ a) :=
      IsIntegralClosure.algebraMap_injective A₁ Aₚ K' <| by
        simp only [← IsScalarTower.algebraMap_apply]
    have hunder : (maximalIdeal A₁).under Aₚ = maximalIdeal Aₚ :=
      IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under Aₚ _)
    rw [hcomm, ← Ideal.mem_comap, ← Ideal.under_def, hunder, ← Ideal.mem_comap, ← Ideal.under_def,
      IsLocalization.AtPrime.under_maximalIdeal Aₚ (Ideal.span {f})]
  refine (isLocalization_iff _ A₁).mpr ⟨fun ⟨s, hs⟩ ↦ ?_, fun z ↦ ?_, fun h ↦ ⟨1, by rw [hinj h]⟩⟩
  · -- If `s ∉ (x)` mapped into the maximal ideal, so would its constant term modulo `x`.
    by_contra hsm
    replace hsm := (IsLocalRing.mem_maximalIdeal _).mpr hsm
    obtain ⟨a, ha⟩ := standardTameCover_exists_sub_algebraMap_mem_span_root he s
    have hxm : algebraMap _ A₁ (AdjoinRoot.root (X ^ e - C f)) ∈ maximalIdeal A₁ := by
      refine (maximalIdeal.isMaximal A₁).isPrime.mem_of_pow_mem e ?_
      rw [← map_pow, AdjoinRoot.root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq, hmax]
      exact Ideal.mem_span_singleton_self f
    have hspan : Ideal.span {AdjoinRoot.root (X ^ e - C f)} ≤
        (maximalIdeal A₁).comap (algebraMap (standardTameCover A f e) A₁) :=
      (Ideal.span_singleton_le_iff_mem _).mpr hxm
    have haM : algebraMap _ A₁ (algebraMap A (standardTameCover A f e) a) ∈ maximalIdeal A₁ := by
      simpa using (maximalIdeal A₁).sub_mem hsm (hspan ha)
    refine hs ?_
    simpa using Ideal.add_mem _ ha
      ((standardTameCover_algebraMap_mem_span_root_iff he a).mpr ((hmax a).mp haM))
  · -- Clear the denominators of an integral equation of `z` over `A_(f)`.
    obtain ⟨⟨m, hm⟩, hint⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Ideal.span {f}).primeCompl (algebraMap A₁ K' z)
      ((IsIntegralClosure.isIntegral Aₚ K' z).map (IsScalarTower.toAlgHom Aₚ A₁ K'))
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (hint.tower_top (A := standardTameCover A f e))
    refine ⟨(b, ⟨algebraMap A _ m,
      fun h ↦ hm ((standardTameCover_algebraMap_mem_span_root_iff he m).mp h)⟩), ?_⟩
    apply IsIntegralClosure.algebraMap_injective A₁ Aₚ K'
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    -- Reduce the projection `(b, s).1` on the right.
    change _ = algebraMap A₁ K' (algebraMap _ A₁ b)
    rw [← IsScalarTower.algebraMap_apply, hb, Submonoid.smul_def, Algebra.smul_def, mul_comm]

end KummerBase

section Purity

variable {A : Type u} [CommRing A] [IsNoetherianRing A] {f : A}
  [IsRegularRing (A ⧸ Ideal.span {f})] [(Ideal.span {f}).IsPrime] {e : ℕ}
  {K' : Type*} [Field K'] [Algebra A K'] [Algebra (Localization.AtPrime (Ideal.span {f})) K']
  [IsScalarTower A (Localization.AtPrime (Ideal.span {f})) K']
  [Algebra (standardTameCover A f e) K'] [IsScalarTower A (standardTameCover A f e) K']
  [IsFractionRing (standardTameCover A f e) K']
  {E : Type u} [Field E] [Algebra K' E] [FiniteDimensional K' E]
  [Algebra (standardTameCover A f e) E] [IsScalarTower (standardTameCover A f e) K' E]

/-- Over the regular local root cover `A' = A[x]/(x^e − f)`, the integral closure of `A'` in a
finite extension `E` of its fraction field `K'` is unramified along `x` as soon as `E` is
unramified with respect to the Kummer discrete valuation ring `A₁`, the integral closure of
`A_(f)` in `K'`. -/
private theorem isUnramifiedAlong_integralClosure [IsLocalRing A] (hf : f ∈ maximalIdeal A)
    (hf₀ : f ∈ nonZeroDivisors A) (he : e ≠ 0)
    [IsDiscreteValuationRing (integralClosure (Localization.AtPrime (Ideal.span {f})) K')]
    (hunr :
      Algebra.IsUnramifiedWRT (integralClosure (Localization.AtPrime (Ideal.span {f})) K') E) :
    Algebra.IsUnramifiedAlong (standardTameCover A f e)
      (integralClosure (standardTameCover A f e) E)
      (AdjoinRoot.root (X ^ e - C f)) := by
  let Aₚ := Localization.AtPrime (Ideal.span {f})
  let A' := standardTameCover A f e
  let x : A' := AdjoinRoot.root (X ^ e - C f)
  let B := integralClosure A' E
  let A₁ := integralClosure Aₚ K'
  have := standardTameCover_isIntegrallyClosed hf hf₀ he
  have := standardTameCover_isRegularLocalRing hf hf₀ he
  have : NeZero e := ⟨he⟩
  have : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp <|
    (standardTameCoverQuotientSpanRootAlgEquiv f he).toMulEquiv.isDomain _
  have : IsFractionRing B E := IsIntegralClosure.isFractionRing_of_finite_extension A' K' E B
  -- `A'` maps into `A₁`, being integral over `A`.
  let _ : Algebra A' A₁ := ((algebraMap A' K').codRestrict A₁ fun a ↦
    (mem_integralClosure_iff _ _).mpr <| ((Algebra.IsIntegral.isIntegral (R := A) a).map
      (IsScalarTower.toAlgHom A A' K')).tower_top).toAlgebra
  have : IsScalarTower A' A₁ K' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A' A₁ E := .to₁₂₄ A' A₁ K' E
  have := isLocalization_atPrime_span_root (f := f) (Aₚ := Aₚ) (K' := K') (A₁ := A₁) he
  have hQ (Q : Ideal B) [Q.IsPrime] (_ : Q.under A' = Ideal.span {x})
      (_ : RingHom.ker (algebraMap B E) ≤ Q) :
      IsIntegrallyClosed (Localization.AtPrime Q) ∧
        RingHom.ker (algebraMap B (Localization.AtPrime Q)) = RingHom.ker (algebraMap B E) := by
    have := integralClosure.isIntegrallyClosedOfFiniteExtension (R := A') K' (L := E)
    refine ⟨inferInstance, ?_⟩
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsLocalization.injective (M := Q.primeCompl) _
      Q.primeCompl_le_nonZeroDivisors), (RingHom.injective_iff_ker_eq_bot _).mp
      (IsFractionRing.injective B E)]
  refine Algebra.isUnramifiedAlong_def.mpr fun Q _ _ hP ↦ ?_
  refine (Algebra.isUnramifiedWRT_iff_forall_liesOver
    (IsFractionRing.closure_range_algebraMap B E) hQ).mp hunr Q ?_ ?_
  · rwa [Ideal.minimalPrimes_eq_subsingleton_self, Set.mem_singleton_iff] at hP
  · rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective B E)]
    exact bot_le

variable [Algebra.IsSeparable K' E]

/-- **Purity over the root cover.** In the situation of `isUnramifiedAlong_integralClosure`, if
moreover `E` is separable over `K'` and the integral closure of `A'` in `E` is formally étale over
`A'` away from `x`, then it is étale over `A'` (Stacks 0EYE). -/
private theorem etale_integralClosure [IsLocalRing A] (hf : f ∈ maximalIdeal A)
    (hf₀ : f ∈ nonZeroDivisors A)
    (he : e ≠ 0)
    [IsDiscreteValuationRing (integralClosure (Localization.AtPrime (Ideal.span {f})) K')]
    (hunr : Algebra.IsUnramifiedWRT (integralClosure (Localization.AtPrime (Ideal.span {f})) K') E)
    [Algebra.FormallyEtale (standardTameCover A f e)
      (Localization.Away (algebraMap (standardTameCover A f e)
        (integralClosure (standardTameCover A f e) E) (AdjoinRoot.root (X ^ e - C f))))] :
    Algebra.Etale (standardTameCover A f e) (integralClosure (standardTameCover A f e) E) := by
  let A' := standardTameCover A f e
  let B := integralClosure A' E
  have := standardTameCover_isIntegrallyClosed hf hf₀ he
  have := standardTameCover_isRegularLocalRing hf hf₀ he
  have : IsRegularRing (A' ⧸ Ideal.span {AdjoinRoot.root (X ^ e - C f)}) :=
    .of_ringEquiv (standardTameCoverQuotientSpanRootAlgEquiv f he).symm.toRingEquiv
  have : Module.Finite A' B := IsIntegralClosure.finite A' K' E B
  have := integralClosure.isIntegrallyClosedOfFiniteExtension (R := A') K' (L := E)
  have hx := (standardTameCover_root_mem_nonZeroDivisors_iff he).mpr hf₀
  have hinj : Function.Injective (algebraMap A' B) := by
    refine Function.Injective.of_comp (f := algebraMap B E) ?_
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq A' K' E]
    exact (algebraMap K' E).injective.comp (IsFractionRing.injective A' K')
  exact Algebra.etale_of_isUnramifiedAlong hx
    (mem_nonZeroDivisors_of_ne_zero <| (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hx))
    (fun Q _ _ ↦ forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed B Q)
    (isUnramifiedAlong_integralClosure hf hf₀ he hunr)

omit [(Ideal.span {f}).IsPrime] [Algebra A K'] [Algebra (Localization.AtPrime (Ideal.span {f})) K']
  [IsScalarTower A (Localization.AtPrime (Ideal.span {f})) K']
  [IsScalarTower A (standardTameCover A f e) K'] in
/-- **Splitting over the strictly henselian root cover.** If `A` is strictly henselian and the
integral closure of `A' = A[x]/(x^e − f)` in a finite separable extension `E` of `K'` is étale
over `A'`, then `E = K'`. -/
private theorem surjective_algebraMap_of_etale_integralClosure [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] (hf : f ∈ maximalIdeal A) (hf₀ : f ∈ nonZeroDivisors A)
    (he : e ≠ 0)
    [Algebra.Etale (standardTameCover A f e) (integralClosure (standardTameCover A f e) E)] :
    Function.Surjective (algebraMap K' E) := by
  let A' := standardTameCover A f e
  let B := integralClosure A' E
  have := standardTameCover_isIntegrallyClosed hf hf₀ he
  have := standardTameCover_isRegularLocalRing hf hf₀ he
  have := standardTameCover_henselianLocalRing (e := e) hf he
  have := standardTameCover_isSepClosed_residueField (e := e) hf
  have : Module.Finite A' B := IsIntegralClosure.finite A' K' E B
  have : IsFractionRing B E := IsIntegralClosure.isFractionRing_of_finite_extension A' K' E B
  have : Algebra.IsFiniteSplit A' B := .of_isFiniteEtaleSplit B
  obtain ⟨n, ⟨σ⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun A' B
  have : IsDomain (Fin n → A') := σ.symm.toMulEquiv.isDomain
  -- The domain `B ≃ A'ⁿ` forces `n = 1`, so `A' → B` is surjective.
  have hB : Function.Surjective (algebraMap A' B) := by
    rcases n with _ | _ | n
    · exact absurd (inferInstance : Nontrivial (Fin 0 → A')) (not_nontrivial _)
    · intro b
      refine ⟨σ b 0, σ.injective ?_⟩
      rw [AlgEquiv.commutes]
      funext i
      rw [Fin.fin_one_eq_zero i, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    · have h01 : (Pi.single 0 1 : Fin (n + 2) → A') * Pi.single 1 1 = 0 := by
        funext i
        simp only [Pi.mul_apply, Pi.single_apply, Pi.zero_apply]
        split_ifs with h0 h1 <;> simp_all
      rcases mul_eq_zero.mp h01 with h | h <;> simp at h
  intro z
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := B) z
  obtain ⟨a', rfl⟩ := hB a
  obtain ⟨b', rfl⟩ := hB b
  exact ⟨algebraMap A' K' a' / algebraMap A' K' b', by
    simp only [map_div₀, ← IsScalarTower.algebraMap_apply]⟩

end Purity

section GenericFibre

variable {A : Type*} [CommRing A] {f : A}
  {Af Sf : Type*} [CommRing Af] [Algebra A Af] [IsLocalization.Away f Af] [CommRing Sf]
  [Algebra A Sf] [Algebra Af Sf] [IsScalarTower A Af Sf] [Algebra.Etale Af Sf]
  [Module.Finite Af Sf]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K] [Algebra Af K] [IsScalarTower A Af K]
  {C : Type*} [CommRing C] [Algebra A C] [Algebra C Sf] [IsScalarTower A C Sf]
  [IsIntegralClosure C A Sf]

variable [IsDomain A] [(Ideal.span {f}).IsPrime] {L : Type*} [Field L] [Algebra K L]
  (χ : K ⊗[Af] Sf →ₐ[K] L)

omit [Algebra.Etale Af Sf] [(Ideal.span {f}).IsPrime] in
/-- A field factor `L` of the generic fibre `K ⊗[A_f] S_f` is generated, as a field, by the image of
the integral closure `C` of `A` in `S_f`. -/
private theorem closure_range_eq_top_of_surjective (hf₀ : f ∈ nonZeroDivisors A)
    (hχ : Function.Surjective χ) :
    letI : Algebra C L :=
      ((χ.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom).comp
        (algebraMap C Sf)).toAlgebra
    Subfield.closure (Set.range (algebraMap C L)) = ⊤ := by
  let ρ : Sf →+* L := χ.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  let _ : Algebra C L := (ρ.comp (algebraMap C Sf)).toAlgebra
  let F := Subfield.closure (Set.range (algebraMap C L))
  have hρ (a : A) : ρ (algebraMap A Sf a) = algebraMap K L (algebraMap A K a) := by
    -- `ρ` is the composite `χ ∘ includeRight` by definition.
    change χ (Algebra.TensorProduct.includeRight _) = _
    rw [IsScalarTower.algebraMap_apply A Af Sf,
      (Algebra.TensorProduct.includeRight (R := Af) (A := K) (B := Sf)).commutes,
      IsScalarTower.algebraMap_apply Af K (K ⊗[Af] Sf), χ.commutes,
      ← IsScalarTower.algebraMap_apply A Af K]
  have hA (a : A) : algebraMap K L (algebraMap A K a) ∈ F := Subfield.subset_closure
    ⟨algebraMap A C a, by
      -- The structure map `C → L` is `ρ ∘ algebraMap C Sf` by definition.
      change ρ (algebraMap C Sf (algebraMap A C a)) = _
      rw [← IsScalarTower.algebraMap_apply, hρ]⟩
  have hK (k : K) : algebraMap K L k ∈ F := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) k
    rw [map_div₀]
    exact div_mem (hA a) (hA b)
  have : Algebra.IsIntegral A C := IsIntegralClosure.isIntegral_algebra A Sf
  have : IsLocalization (Algebra.algebraMapSubmonoid C (.powers f)) Sf :=
    IsIntegralClosure.isLocalization_of_isIntegral Af
  have hS (s : Sf) : ρ s ∈ F := by
    obtain ⟨⟨c, _, ⟨y, hy, rfl⟩⟩, hct⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid C (.powers f)) s
    have hy0 : algebraMap K L (algebraMap A K y) ≠ 0 := by
      rw [map_ne_zero_iff _ (algebraMap K L).injective,
        map_ne_zero_iff _ (IsFractionRing.injective A K)]
      exact nonZeroDivisors.ne_zero (Submonoid.powers_le.mpr hf₀ hy)
    have hct' := congrArg ρ hct
    rw [map_mul, ← IsScalarTower.algebraMap_apply, hρ] at hct'
    rw [eq_div_of_mul_eq hy0 hct']
    exact div_mem (Subfield.subset_closure ⟨c, rfl⟩) (hA y)
  have hF (w : K ⊗[Af] Sf) : χ w ∈ F := by
    induction w using TensorProduct.inductionOn with
    | tmul k s =>
      have : k ⊗ₜ[Af] s = algebraMap K (K ⊗[Af] Sf) k * Algebra.TensorProduct.includeRight s := by
        simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
      rw [this, map_mul, AlgHom.commutes]
      exact mul_mem (hK k) (hS s)
    | add w₁ w₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  exact eq_top_iff.mpr fun z _ ↦ (hχ z).elim fun w hw ↦ hw ▸ hF w

/-- **Tameness along `f` on the generic fibre.** Let `A` be a Noetherian integrally closed domain in
which `(f)` is prime, `S_f` a finite étale `A_f`-algebra, and `C` the integral closure of `A` in
`S_f`. If `C` is tamely ramified along `f`, every field factor `L` of the generic fibre
`K ⊗[A_f] S_f` is tamely ramified with respect to the discrete valuation ring `A_(f)`. -/
private theorem isTamelyRamifiedWRT_of_isTamelyRamifiedAlong [IsNoetherianRing A]
    [IsIntegrallyClosed A] (hf₀ : f ∈ nonZeroDivisors A) (h : Algebra.IsTamelyRamifiedAlong A C f)
    (hχ : Function.Surjective χ) [Algebra (Localization.AtPrime (Ideal.span {f})) L]
    [IsScalarTower (Localization.AtPrime (Ideal.span {f})) K L] :
    Algebra.IsTamelyRamifiedWRT (Localization.AtPrime (Ideal.span {f})) L := by
  let T := K ⊗[Af] Sf
  let ρ : Sf →+* L := χ.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  let _ : Algebra C L := (ρ.comp (algebraMap C Sf)).toAlgebra
  let _ : Algebra C T :=
    (Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap C Sf)).toAlgebra
  let _ : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := .of_algebraMap_eq' rfl
  have : IsScalarTower A (Localization.AtPrime (Ideal.span {f})) L := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply (Localization.AtPrime (Ideal.span {f})) K L,
      ← IsScalarTower.algebraMap_apply A (Localization.AtPrime (Ideal.span {f})) K]
    -- The structure map `A → L` was defined as `A → K → L`.
    rfl
  have hCL (a : A) : algebraMap C L (algebraMap A C a) = algebraMap K L (algebraMap A K a) := by
    -- The structure map `C → L` is `χ ∘ includeRight ∘ algebraMap C Sf` by definition.
    change χ (Algebra.TensorProduct.includeRight (algebraMap C Sf (algebraMap A C a))) = _
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A Af Sf,
      (Algebra.TensorProduct.includeRight (R := Af) (A := K) (B := Sf)).commutes,
      IsScalarTower.algebraMap_apply Af K T, χ.commutes, ← IsScalarTower.algebraMap_apply A Af K]
  have : IsScalarTower A C L := .of_algebraMap_eq fun a ↦ (hCL a).symm
  have : Algebra.IsIntegral A C := IsIntegralClosure.isIntegral_algebra A Sf
  -- `A_f` is integrally closed in `K`, so `C` is normal.
  have hsub : Submonoid.powers f ≤ nonZeroDivisors A := Submonoid.powers_le.mpr hf₀
  have : IsDomain Af := IsLocalization.isDomain_of_le_nonZeroDivisors Af hsub
  have : IsIntegrallyClosed Af := isIntegrallyClosed_of_isLocalization Af (.powers f) hsub
  have : IsFractionRing Af K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers f) Af K
  have : IsIntegrallyClosedIn Af K := (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp ‹_›
  have : IsIntegrallyClosedIn C T :=
    IsIntegralClosure.isIntegrallyClosedIn_tensorProduct A Af K Sf C
  have : IsArtinianRing T := IsArtinianRing.of_finite K T
  have : IsReduced T := Algebra.FormallyUnramified.isReduced_of_field K T
  have hP : Ideal.span {f} ∈ (Ideal.span {f}).minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_subsingleton_self]; rfl
  have hQ (Q : Ideal C) [Q.IsPrime] (hQP : Q.under A = Ideal.span {f})
      (hkQ : RingHom.ker (algebraMap C L) ≤ Q) :
      IsIntegrallyClosed (Localization.AtPrime Q) ∧
        RingHom.ker (algebraMap C (Localization.AtPrime Q)) = RingHom.ker (algebraMap C L) := by
    have := IsIntegrallyClosedIn.isDomain_localization_atPrime T Q
    have : (RingHom.ker (algebraMap C L)).IsPrime := RingHom.ker_isPrime _
    refine ⟨IsIntegrallyClosedIn.isIntegrallyClosed_localization_atPrime T Q,
      (eq_ker_algebraMap_of_isIntegral_of_mem_minimalPrimes _ hf₀ (by rw [hQP]; exact hP) hkQ
        ?_).symm⟩
    rw [RingHom.mem_ker, hCL, map_eq_zero_iff _ (algebraMap K L).injective,
      map_eq_zero_iff _ (IsFractionRing.injective A K)]
    exact nonZeroDivisors.ne_zero hf₀
  rw [Algebra.isTamelyRamifiedWRT_iff_forall_liesOver
    (closure_range_eq_top_of_surjective χ hf₀ hχ) hQ]
  intro Q _ hQP _
  have : Q.LiesOver (Ideal.span {f}) := ⟨hQP.symm⟩
  refine Algebra.isTamelyRamifiedAlong_def.mp h Q ?_ (hQP ▸ hP)
  simpa [Ideal.map_span] using Ideal.mem_minimalPrimes_map_of_liesOver hP Q

end GenericFibre

section FieldFactor

variable {A : Type u} [CommRing A] [IsNoetherianRing A] {f : A}
  [IsRegularRing (A ⧸ Ideal.span {f})]
  {Af Sf : Type u} [CommRing Af] [Algebra A Af] [IsLocalization.Away f Af] [CommRing Sf]
  [Algebra Af Sf] [Algebra.Etale Af Sf] [Module.Finite Af Sf]
  {K : Type u} [Field K] [Algebra A K] [IsFractionRing A K] [Algebra Af K] [IsScalarTower A Af K]
  {e : ℕ} {K' : Type u} [Field K'] [Algebra A K'] [Algebra K K'] [IsScalarTower A K K']
  [Algebra (standardTameCover A f e) K'] [IsScalarTower A (standardTameCover A f e) K']
  [IsFractionRing (standardTameCover A f e) K']
  {L : Type u} [Field L] [Algebra K L]

omit [IsFractionRing A K] in
/-- Let `L` be a field factor of the generic fibre `K ⊗[A_f] S_f`, and `E` a field factor of
`K' ⊗[K] L`. Then the integral closure of `A' = A[x]/(x^e − f)` in `E` is formally étale over `A'`
away from `x`. -/
private theorem formallyEtale_away_of_surjective [IsLocalRing A] (hf : f ∈ maximalIdeal A)
    (hf₀ : f ∈ nonZeroDivisors A) (he : e ≠ 0) (χ : K ⊗[Af] Sf →ₐ[K] L)
    (hχ : Function.Surjective χ) {E : Type u} [Field E] [Algebra K' E]
    [Algebra (standardTameCover A f e) E] [IsScalarTower (standardTameCover A f e) K' E]
    (φ : K' ⊗[K] L →ₐ[K'] E) (hφ : Function.Surjective φ) :
    Algebra.FormallyEtale (standardTameCover A f e)
      (Localization.Away (algebraMap (standardTameCover A f e)
        (integralClosure (standardTameCover A f e) E) (AdjoinRoot.root (X ^ e - C f)))) := by
  let A' := standardTameCover A f e
  let x : A' := AdjoinRoot.root (X ^ e - C f)
  let A'x := Localization.Away x
  have := standardTameCover_isIntegrallyClosed hf hf₀ he
  have := standardTameCover_isRegularLocalRing hf hf₀ he
  have hx := (standardTameCover_root_mem_nonZeroDivisors_iff he).mpr hf₀
  -- `A_f → A'_x`, since `f = x ^ e` becomes a unit in `A'_x`.
  have hfu : IsUnit (algebraMap A A'x f) := by
    rw [IsScalarTower.algebraMap_apply A A' A'x, AdjoinRoot.algebraMap_eq,
      ← AdjoinRoot.root_X_pow_sub_C_pow e f, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit x).pow e
  let _ : Algebra Af A'x := (IsLocalization.Away.lift f hfu).toAlgebra
  have : IsScalarTower A Af A'x :=
    .of_algebraMap_eq fun a ↦ (IsLocalization.Away.lift_eq f hfu a).symm
  let _ : Algebra A'x K' := IsLocalization.localizationAlgebraOfSubmonoidLe _ _ (.powers x)
    (nonZeroDivisors A') (Submonoid.powers_le.mpr hx)
  have : IsScalarTower A' A'x K' := IsLocalization.localization_isScalarTower_of_submonoid_le _ _
    (.powers x) (nonZeroDivisors A') (Submonoid.powers_le.mpr hx)
  let _ : Algebra Af K' := ((algebraMap K K').comp (algebraMap Af K)).toAlgebra
  have : IsScalarTower Af K K' := .of_algebraMap_eq' rfl
  have : IsScalarTower Af A'x K' := by
    refine .of_algebraMap_eq' <| IsLocalization.ringHom_ext (.powers f) <| RingHom.ext fun a ↦ ?_
    -- Unfold the composite structure map `A_f → K → K'` defined above.
    change algebraMap K K' (algebraMap Af K (algebraMap A Af a)) =
      algebraMap A'x K' (algebraMap Af A'x (algebraMap A Af a))
    rw [← IsScalarTower.algebraMap_apply A Af K, ← IsScalarTower.algebraMap_apply A K K',
      ← IsScalarTower.algebraMap_apply A Af A'x, IsScalarTower.algebraMap_apply A A' A'x,
      ← IsScalarTower.algebraMap_apply A' A'x K', ← IsScalarTower.algebraMap_apply A A' K']
  -- `K' ⊗[A'_x] (A'_x ⊗[A_f] S_f) ≃ K' ⊗[K] (K ⊗[A_f] S_f) → K' ⊗[K] L → E`.
  let χ' : K' ⊗[A'x] (A'x ⊗[Af] Sf) →ₐ[K'] E :=
    (φ.comp (Algebra.TensorProduct.map (AlgHom.id K' K') χ)).comp
      ((Algebra.TensorProduct.cancelBaseChange Af A'x K' K' Sf).trans
        (Algebra.TensorProduct.cancelBaseChange Af K K' K' Sf).symm).toAlgHom
  have hχ' : Function.Surjective χ' :=
    (hφ.comp (Algebra.TensorProduct.map_surjective (AlgHom.id K' K') χ (fun y ↦ ⟨y, rfl⟩) hχ)).comp
      (AlgEquiv.surjective _)
  exact χ'.formallyEtale_localizationAway_integralClosure_of_surjective hχ'
    (nonZeroDivisors.ne_zero hx)

/-- **A tamely ramified field factor embeds into the root cover (Stacks 0EYG).** Let `A` be a
strictly henselian Noetherian local ring, `f ∈ 𝔪_A` a nonzerodivisor with `A ⧸ (f)` regular, and
`L` a field factor of the generic fibre of a finite étale `A_f`-algebra `S_f`. If `L` is tamely
ramified with respect to the discrete valuation ring `A_(f)`, with every ramification index
dividing `e`, then `L` embeds over `K` into the fraction field `K'` of `A' = A[x]/(x^e − f)`. -/
private theorem nonempty_algHom_of_isTamelyRamifiedWRT [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] [IsDomain A] (hf : f ∈ maximalIdeal A)
    (hf₀ : f ∈ nonZeroDivisors A)
    (he : e ≠ 0) [(Ideal.span {f}).IsPrime] (χ : K ⊗[Af] Sf →ₐ[K] L)
    (hχ : Function.Surjective χ) [Algebra (Localization.AtPrime (Ideal.span {f})) L]
    [IsScalarTower (Localization.AtPrime (Ideal.span {f})) K L]
    (htame : Algebra.IsTamelyRamifiedWRT (Localization.AtPrime (Ideal.span {f})) L)
    (hdvd : ∀ (P : Ideal (integralClosure (Localization.AtPrime (Ideal.span {f})) L))
      [P.IsMaximal] [P.LiesOver (maximalIdeal (Localization.AtPrime (Ideal.span {f})))],
      P.ramificationIdx (Localization.AtPrime (Ideal.span {f})) ∣ e) :
    Nonempty (L →ₐ[K] K') := by
  let Aₚ := Localization.AtPrime (Ideal.span {f})
  let A' := standardTameCover A f e
  have hP : Ideal.span {f} ∈ (Ideal.span {f}).minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_subsingleton_self]; rfl
  have : IsDiscreteValuationRing Aₚ := isDiscreteValuationRing_of_mem_minimalPrimes Aₚ hf₀ hP
  have hπ := irreducible_algebraMap_of_mem_minimalPrimes Aₚ hf₀ hP
  have : FiniteDimensional K L := Module.Finite.of_surjective χ.toLinearMap hχ
  have : Algebra.FormallyUnramified K L := .of_surjective χ hχ
  have : Algebra.IsSeparable K L := Algebra.FormallyUnramified.isSeparable K L
  -- A field factor `E` of `K' ⊗[K] L`.
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (K' ⊗[K] L)
  let E := (K' ⊗[K] L) ⧸ M
  let _ : Field E := Ideal.Quotient.field M
  let _ : Algebra Aₚ K' := ((algebraMap K K').comp (algebraMap Aₚ K)).toAlgebra
  have : IsScalarTower Aₚ K K' := .of_algebraMap_eq' rfl
  have : IsScalarTower A Aₚ K' := .of_algebraMap_eq fun a ↦ by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply A Aₚ K,
      ← IsScalarTower.algebraMap_apply A K K']
  have hα : (algebraMap A' K' (AdjoinRoot.root (X ^ e - C f))) ^ e =
      algebraMap Aₚ K' (algebraMap A Aₚ f) := by
    rw [standardTameCover_algebraMap_root_pow, ← IsScalarTower.algebraMap_apply]
  have hgen : IntermediateField.adjoin K {algebraMap A' K' (AdjoinRoot.root (X ^ e - C f))} = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra_adjoin_eq_top (R := A) (S := A') (K := K) (L := K')
      AdjoinRoot.adjoinRoot_eq_top
  -- Abhyankar's lemma for discrete valuation rings makes `E` unramified over the Kummer base.
  obtain ⟨hDVR, hunr, hfin, hsep⟩ := htame.isUnramifiedWRT_of_surjective_of_pow_eq_of_irreducible
    hπ hdvd hα hgen (Ideal.Quotient.mkₐ K' M) Ideal.Quotient.mk_surjective
  have := formallyEtale_away_of_surjective hf hf₀ he χ hχ (E := E) (Ideal.Quotient.mkₐ K' M)
    Ideal.Quotient.mk_surjective
  have := etale_integralClosure (K' := K') (E := E) hf hf₀ he hunr
  let ψ : K' ≃ₐ[K'] E := AlgEquiv.ofBijective (Algebra.ofId K' E) ⟨(algebraMap K' E).injective,
    surjective_algebraMap_of_etale_integralClosure (K' := K') (E := E) hf hf₀ he⟩
  exact ⟨(ψ.symm.restrictScalars K).toAlgHom.comp
    (((Ideal.Quotient.mkₐ K' M).restrictScalars K).comp Algebra.TensorProduct.includeRight)⟩

end FieldFactor

section StrictlyHenselian

/-- **Abhyankar's lemma over a strictly henselian base (Stacks 0EYG).** Let `A` be a strictly
henselian Noetherian local ring, `f ∈ 𝔪_A` a nonzerodivisor with `A ⧸ (f)` regular, `A_f` a
localization of `A` away from `f`, `S_f` a finite étale `A_f`-algebra, and `C` the integral closure
of `A` in `S_f`. If `C` is tamely ramified along `f`, then `C` is a finite product of standard
tamely ramified covers `A[x]/(x^{eᵢ} − f)` with `eᵢ ≥ 1` invertible in `A`. -/
@[stacks 0EYG "strictly henselian case"]
theorem isFiniteProductOfStandardTameCovers_of_isTamelyRamifiedAlong {A : Type u} [CommRing A]
    [IsNoetherianRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)] {f : A}
    (hf : f ∈ maximalIdeal A) (hf₀ : f ∈ nonZeroDivisors A) [IsRegularRing (A ⧸ Ideal.span {f})]
    (Af Sf : Type u) [CommRing Af] [Algebra A Af] [IsLocalization.Away f Af] [CommRing Sf]
    [Algebra A Sf] [Algebra Af Sf] [IsScalarTower A Af Sf] [Algebra.Etale Af Sf]
    [Module.Finite Af Sf] {C : Type*} [CommRing C] [Algebra A C] [Algebra C Sf]
    [IsScalarTower A C Sf] [IsIntegralClosure C A Sf] (h : Algebra.IsTamelyRamifiedAlong A C f) :
    IsFiniteProductOfStandardTameCovers A C f := by
  have : _root_.IsRegularLocalRing A :=
    TauCeti.IsRegularLocalRing.of_isRegularRing_quotient_nonZeroDivisor A hf hf₀
  have : (Ideal.span {f}).IsPrime :=
    (Ideal.span_singleton_prime (nonZeroDivisors.ne_zero hf₀)).mpr
      (prime_of_isRegularRing_quotient hf (nonZeroDivisors.ne_zero hf₀))
  let Aₚ := Localization.AtPrime (Ideal.span {f})
  have hP : Ideal.span {f} ∈ (Ideal.span {f}).minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_subsingleton_self]; rfl
  have : IsDiscreteValuationRing Aₚ := isDiscreteValuationRing_of_mem_minimalPrimes Aₚ hf₀ hP
  let K := FractionRing A
  let _ : Algebra Af K := IsLocalization.localizationAlgebraOfSubmonoidLe _ _ (.powers f)
    (nonZeroDivisors A) (Submonoid.powers_le.mpr hf₀)
  have : IsScalarTower A Af K := IsLocalization.localization_isScalarTower_of_submonoid_le _ _
    (.powers f) (nonZeroDivisors A) (Submonoid.powers_le.mpr hf₀)
  -- Each field factor of the generic fibre is tamely ramified over `A_(f)`.
  let L (m : MaximalSpectrum (K ⊗[Af] Sf)) := (K ⊗[Af] Sf) ⧸ m.asIdeal
  let _ (m : MaximalSpectrum (K ⊗[Af] Sf)) : Field (L m) := Ideal.Quotient.field m.asIdeal
  have htame (m : MaximalSpectrum (K ⊗[Af] Sf)) : Algebra.IsTamelyRamifiedWRT Aₚ (L m) :=
    isTamelyRamifiedWRT_of_isTamelyRamifiedAlong (Ideal.Quotient.mkₐ K m.asIdeal) hf₀ h
      Ideal.Quotient.mk_surjective
  have (m : MaximalSpectrum (K ⊗[Af] Sf)) : FiniteDimensional K (L m) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K m.asIdeal).toLinearMap
      Ideal.Quotient.mk_surjective
  choose e' he'u he'dvd using fun m ↦ (htame m).exists_isUnit_forall_ramificationIdx_dvd K
  -- The product `e` of the tame exponents is invertible in `κ((f))`.
  have : IsArtinianRing (K ⊗[Af] Sf) := IsArtinianRing.of_finite K _
  have := Fintype.ofFinite (MaximalSpectrum (K ⊗[Af] Sf))
  let e := ∏ m, e' m
  have heu : IsUnit ((e : ℕ) : Aₚ ⧸ maximalIdeal Aₚ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun m _ ↦ he'u m
  have he : e ≠ 0 := fun h0 ↦ by simp [h0] at heu
  have hfe : ¬ f ∣ (e : A) := fun hdvd ↦ by
    have hmem : algebraMap A Aₚ (e : A) ∈ maximalIdeal Aₚ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff Aₚ (Ideal.span {f}) _).mpr
        (Ideal.mem_span_singleton.mpr hdvd)
    have h0 : ((e : ℕ) : Aₚ ⧸ maximalIdeal Aₚ) = 0 := by
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact not_isUnit_zero (h0 ▸ heu)
  -- The fraction field `K'` of the root cover `A[x]/(x^e − f)`.
  let A' := standardTameCover A f e
  have := (monic_X_pow_sub_C f he).free_adjoinRoot
  have := standardTameCover_isRegularLocalRing hf hf₀ he
  let K' := FractionRing A'
  have : FaithfulSMul A K' := FaithfulSMul.trans A A' K'
  let _ : Algebra K K' := FractionRing.liftAlgebra A K'
  exact isFiniteProductOfStandardTameCovers_of_forall_algHom hf₀ Af Sf hfe (K := K) (K' := K')
    fun m ↦ nonempty_algHom_of_isTamelyRamifiedWRT hf hf₀ he (Ideal.Quotient.mkₐ K m.asIdeal)
      Ideal.Quotient.mk_surjective (htame m) fun P _ _ ↦
        (he'dvd m P).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ m))

end StrictlyHenselian

end TauCeti
