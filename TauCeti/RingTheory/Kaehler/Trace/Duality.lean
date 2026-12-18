/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.RingTheory.Kaehler.Trace.Injective
public import TauCeti.RingTheory.Kaehler.Trace.Polynomial
import TauCeti.RingTheory.Derivation.Adjoin
import TauCeti.FieldTheory.Minpoly.FractionRing
public import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.RingTheory.Adjoin.Conductor
import TauCeti.RingTheory.DedekindDomain.Conductor
import TauCeti.RingTheory.DedekindDomain.Different.DualFamily
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.Trace.Localization
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Duality for the differential trace pairing

Let `R → B` be a finite free extension of domains with integrally closed base and Dedekind
extension, separable fraction fields and separable residue fields. If the differential module
is locally cyclic and a derivation `D : R → R` takes an element to `1`, its differential trace
pairing identifies the Kähler differentials of `B` with the `R`-linear dual of `B` carrying the
precomposition action under these hypotheses.

The polynomial chain rule gives a relation between the trace and the trace derivation at a
root of a polynomial. Locally the extension is monogenic; its minimal polynomial has at
least one nonzero partial derivative modulo the maximal ideal, since otherwise two independent
residue-valued derivations would contradict cyclicity of the differential module. Euler's
formula for the trace dual of a monogenic order then implies surjectivity at every maximal
ideal. Injectivity follows from the existing locally cyclic criterion.

## Main results

* `Algebra.exists_smul_trace_eq_of_adjoin_eq_top`: multiplying an integral linear functional
  by the minimal polynomial derivative gives a trace functional.
* `Derivation.bijective_liftKaehlerDifferential_traceDerivation`: the differential trace pairing
  is bijective under the separability and local cyclicity hypotheses.
-/

public section

open Algebra Polynomial TauCeti.Algebra

namespace Algebra

open scoped nonZeroDivisors

variable {R B K L : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
  [Algebra R B] [Module.Free R B] [Module.Finite R B]
  [Field K] [Field L] [Algebra R K] [Algebra K L] [Algebra B L] [Algebra R L]
  [IsScalarTower R K L] [IsScalarTower R B L] [IsFractionRing R K] [IsFractionRing B L]
  [IsIntegrallyClosed R] [IsIntegrallyClosed B] [Algebra.IsSeparable K L]

include K L in
/-- Euler's formula for the trace dual of a monogenic order: multiplication by the derivative
of the minimal polynomial sends every integral linear functional to a trace functional. -/
theorem exists_smul_trace_eq_of_adjoin_eq_top {a : B}
    (ha : Algebra.adjoin K {algebraMap B L a} = ⊤) (φ : PrecompLinearMap R B R) :
    ∃ c : B, aeval a (minpoly R a).derivative • φ =
      c • PrecompLinearMap.ofLinearMap (Algebra.trace R B) := by
  classical
  have hloc := (IsFractionRing.isLocalization_algebraMapSubmonoid_iff R L).mpr
    (inferInstance : IsFractionRing B L)
  have hfin := IsFractionRing.finite_of_free (R := R) (S := B) (T := L) (QR := K)
  obtain ⟨y, hy⟩ := TauCeti.exists_trace_mul_algebraMap_eq K (L := L)
    (PrecompLinearMap.toLinearMap φ)
  have hInt : IsIntegral R a := Algebra.IsIntegral.isIntegral a
  have hd := minpoly.aeval_derivative_eq_fractionRing K L hInt
  have hne : aeval (algebraMap B L a) (minpoly K (algebraMap B L a)).derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable _ _).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have hm : y ∈ (traceForm K L).dualSubmodule
      (Algebra.adjoin R {algebraMap B L a}).toSubmodule := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro w hw
    rw [Subalgebra.mem_toSubmodule, ← IsScalarTower.coe_toAlgHom' R B L,
      ← AlgHom.map_adjoin_singleton] at hw
    obtain ⟨w', -, rfl⟩ := hw
    -- Unfold the trace form so the integral value given by `hy` can be read off.
    change Algebra.trace K L (y * algebraMap B L w') ∈ (1 : Submodule R K)
    rw [hy, Submodule.mem_one]
    exact ⟨_, rfl⟩
  rw [traceForm_dualSubmodule_adjoin R K ha (hInt.map (IsScalarTower.toAlgHom R B L)),
    Submodule.mem_smul_pointwise_iff_exists] at hm
  obtain ⟨w, hw, hwy⟩ := hm
  rw [Subalgebra.mem_toSubmodule, ← IsScalarTower.coe_toAlgHom' R B L,
    ← AlgHom.map_adjoin_singleton] at hw
  obtain ⟨c, -, rfl⟩ := hw
  refine ⟨c, PrecompLinearMap.ext fun x ↦ ?_⟩
  simp only [PrecompLinearMap.smul_apply, smul_eq_mul, PrecompLinearMap.ofLinearMap_apply]
  apply IsFractionRing.injective R K
  rw [← PrecompLinearMap.toLinearMap_apply, ← hy,
    ← Algebra.trace_localization R (Rₘ := K) (Sₘ := L) R⁰,
    ← hwy, hd, smul_eq_mul]
  congr 1
  -- The scalar action on the trace dual is multiplication in `L`.
  simp only [map_mul, ← hd]
  rw [mul_mul_mul_comm, inv_mul_cancel₀ hne, one_mul]
  -- The underlying ring homomorphism of `IsScalarTower.toAlgHom` is `algebraMap`.
  rfl

end Algebra

namespace Derivation

variable {k R B : Type*} [CommRing k] [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
  [Algebra k R] [Algebra R B] [Algebra k B] [IsScalarTower k R B]
  [Module.Free R B] [Module.Finite R B] [IsIntegrallyClosed R]

/-- The residue-valued polynomial derivation descends to the singly generated subalgebra when
it kills the minimal polynomial. -/
private theorem exists_adjoin_derivation (D : Derivation k R R) (q : Ideal B) [q.IsPrime]
    (a : B) (u v : q.ResidueField)
    (h : u * algebraMap B q.ResidueField (aeval a (D.mapCoeffsToPolynomial (minpoly R a))) +
        v * algebraMap B q.ResidueField (aeval a (minpoly R a).derivative) = 0) :
    ∃ δ : Derivation k (Algebra.adjoin R {a}) q.ResidueField,
      ∀ p : R[X],
        δ (aeval (⟨a, Algebra.self_mem_adjoin_singleton R a⟩ : Algebra.adjoin R {a}) p) =
          u * algebraMap B q.ResidueField (aeval a (D.mapCoeffsToPolynomial p)) +
            v * algebraMap B q.ResidueField (aeval a p.derivative) := by
  classical
  let C := Algebra.adjoin R {a}
  let E := q.ResidueField
  let x : C := ⟨a, Algebra.self_mem_adjoin_singleton R a⟩
  let f : R[X] →ₐ[k] C := (aeval x).restrictScalars k
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨p, hp⟩ := Algebra.adjoin_eq_exists_aeval R a b
    refine ⟨p, Subtype.ext ?_⟩
    -- The restriction of scalars on `f` leaves the evaluation map unchanged.
    change ((aeval x p : C) : B) = (b : B)
    rwa [aeval_subalgebra_coe]
  let : Algebra R[X] C := f.toRingHom.toAlgebra
  let : Algebra R[X] E := ((algebraMap C E).comp f.toRingHom).toAlgebra
  have : IsScalarTower R[X] C E := .of_algebraMap_eq' rfl
  have : IsScalarTower k R[X] C := .of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have : IsScalarTower k R[X] E := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply k C E]
    -- The polynomial action on `E` was defined through evaluation into `C`.
    change algebraMap C E (algebraMap k C r) = algebraMap C E (f (algebraMap k R[X] r))
    rw [f.commutes]
  let δp : Derivation k R[X] E :=
    u • (Algebra.linearMap R[X] E).compDer D.mapCoeffsToPolynomial +
      v • (Algebra.linearMap R[X] E).compDer (derivative'.restrictScalars k)
  have key (g : R[X]) : algebraMap R[X] E g = algebraMap B E (aeval a g) := by
    -- Factor the action through `C` before comparing evaluations in `C` and `B`.
    change algebraMap C E (f g) = _
    rw [IsScalarTower.algebraMap_apply C B E]
    congr 1
    exact aeval_subalgebra_coe g C x
  have hδp (p : R[X]) : δp p =
      u * algebraMap B E (aeval a (D.mapCoeffsToPolynomial p)) +
        v * algebraMap B E (aeval a p.derivative) := by
    simp only [δp, add_apply, smul_apply, LinearMap.compDer_apply,
      Algebra.linearMap_apply, Derivation.restrictScalars_apply, derivative'_apply, smul_eq_mul]
    rw [key, key]
  have hker : LinearMap.ker f.toLinearMap ≤ LinearMap.ker δp.toLinearMap := by
    intro p hp
    rw [LinearMap.mem_ker] at hp ⊢
    have hp' : aeval a p = 0 := by
      have e := congrArg (fun y : C ↦ (y : B)) hp
      simpa only [f, AlgHom.toLinearMap_apply, AlgHom.restrictScalars_apply,
        aeval_subalgebra_coe, Subalgebra.coe_zero] using e
    exact aeval_ker_le_ker_derivation a (Algebra.IsIntegral.isIntegral a) δp key
      ((hδp _).trans h) p hp'
  let l := f.toLinearMap.liftOfSurjective hf ⟨δp.toLinearMap, hker⟩
  have hl (p : R[X]) : l (f p) = δp p := LinearMap.equivOfSurjective_apply hf hker
  let δC : Derivation k C E := Derivation.mk' l (by
    intro b c
    obtain ⟨b, rfl⟩ := hf b
    obtain ⟨c, rfl⟩ := hf c
    rw [← map_mul, hl, hl, hl, δp.leibniz]
    exact congrArg₂ (· + ·) (algebraMap_smul C b (δp c)).symm
      (algebraMap_smul C c (δp b)).symm)
  exact ⟨δC, fun p ↦ (hl p).trans (hδp p)⟩

/-- At a prime where the conductor of `R[a]` is not contained in the prime, any pair of values
on the coefficient derivation and on `a` satisfying the minimal-polynomial relation defines a
derivation into the residue field. -/
private theorem exists_residueField_derivation (D : Derivation k R R) (q : Ideal B) [q.IsPrime]
    {a : B} (ha : ¬ conductor R a ≤ q) (u v : q.ResidueField)
    (h : u * algebraMap B q.ResidueField (aeval a (D.mapCoeffsToPolynomial (minpoly R a))) +
        v * algebraMap B q.ResidueField (aeval a (minpoly R a).derivative) = 0) :
    ∃ δ : Derivation k B q.ResidueField,
      (∀ r : R, δ (algebraMap R B r) = u * algebraMap R q.ResidueField (D r)) ∧ δ a = v := by
  let C := Algebra.adjoin R {a}
  let T := Localization.AtPrime q
  let E := q.ResidueField
  let x : C := ⟨a, Algebra.self_mem_adjoin_singleton R a⟩
  obtain ⟨δC, hδC⟩ := exists_adjoin_derivation D q a u v h
  have : IsLocalization (q.comap (algebraMap C B)).primeCompl T :=
    q.isLocalization_adjoin_of_not_conductor_le ha T
  let δT : Derivation k T E := δC.extendOfIsLocalization (q.comap (algebraMap C B)).primeCompl
  let δ := δT.compAlgebraMap B
  have he (c : C) : δ (c : B) = δC c := by
    -- Restriction along `B → T` gives the same extension value along `C → T`.
    change δT (algebraMap B T (algebraMap C B c)) = _
    rw [← IsScalarTower.algebraMap_apply C B T, Derivation.extendOfIsLocalization_algebraMap]
  refine ⟨δ, fun r ↦ ?_, ?_⟩
  · -- View a coefficient in `C` to apply `he` and the constant evaluation formula.
    change δ ((algebraMap R C r : C) : B) = _
    rw [he]
    rw [← aeval_C x r, hδC, Derivation.mapCoeffsToPolynomial_C, derivative_C, aeval_C, map_zero,
      map_zero, mul_zero, add_zero, ← IsScalarTower.algebraMap_apply]
  · -- View the generator in `C` to apply `he` and the evaluation formula for `X`.
    change δ (x : B) = v
    rw [he, ← aeval_X (R := R) x, hδC, Derivation.mapCoeffsToPolynomial_X, derivative_X,
      map_zero, map_zero, map_one, map_one, mul_zero, mul_one, zero_add]

/-- The two partial derivatives of the local monogenic relation cannot both vanish at a prime
where the differential module is cyclic. -/
private theorem derivative_or_mapCoeffs_notMem (D : Derivation k R R) (t : R) (ht : D t = 1)
    (q : Ideal B) [q.IsMaximal] {a : B} (ha : ¬ conductor R a ≤ q)
    (hcyc : ∃ ω : Ω[B⁄k], ∀ η : Ω[B⁄k], ∃ s ∉ q, ∃ b : B, s • η = b • ω) :
    aeval a (minpoly R a).derivative ∉ q ∨
      aeval a (D.mapCoeffsToPolynomial (minpoly R a)) ∉ q := by
  by_contra! h
  have h₁ := (Ideal.algebraMap_residueField_eq_zero (I := q)).mpr h.1
  have h₂ := (Ideal.algebraMap_residueField_eq_zero (I := q)).mpr h.2
  obtain ⟨δ₁, hr₁, ha₁⟩ := exists_residueField_derivation D q ha 1 0 (by simp [h₂])
  obtain ⟨δ₂, _, ha₂⟩ := exists_residueField_derivation D q ha 0 1 (by simp [h₁])
  obtain ⟨ω, hω⟩ := hcyc
  obtain ⟨s, hs, b, hb⟩ := hω (KaehlerDifferential.D k B (algebraMap R B t))
  obtain ⟨s', hs', b', hb'⟩ := hω (KaehlerDifferential.D k B a)
  have e₁ : δ₁.liftKaehlerDifferential (s • KaehlerDifferential.D k B (algebraMap R B t)) =
      δ₁.liftKaehlerDifferential (b • ω) := congrArg _ hb
  have e₂ : δ₁.liftKaehlerDifferential (s' • KaehlerDifferential.D k B a) =
      δ₁.liftKaehlerDifferential (b' • ω) := congrArg _ hb'
  have e₃ : δ₂.liftKaehlerDifferential (s' • KaehlerDifferential.D k B a) =
      δ₂.liftKaehlerDifferential (b' • ω) := congrArg _ hb'
  simp only [LinearMap.map_smul, liftKaehlerDifferential_comp_D, hr₁, ht, map_one, mul_one,
    ha₁, ha₂, Algebra.smul_def, mul_zero] at e₁ e₂ e₃
  have hn : δ₁.liftKaehlerDifferential ω ≠ 0 := by
    intro hz
    exact hs (Ideal.algebraMap_residueField_eq_zero.mp (by simpa [hz] using e₁))
  have hb0 : algebraMap B q.ResidueField b' = 0 :=
    (mul_eq_zero.mp e₂.symm).resolve_right hn
  exact hs' (Ideal.algebraMap_residueField_eq_zero.mp (by simpa [hb0] using e₃))

variable {K L : Type*} [Field K] [Field L]
  [Algebra R K] [Algebra K L] [Algebra B L] [Algebra R L]
  [IsScalarTower R K L] [IsScalarTower R B L] [IsFractionRing R K] [IsFractionRing B L]
  [Algebra.IsSeparable K L]

include K L in
omit [IsDomain B] in
/-- **Perfectness of the differential trace pairing.** For a finite free extension of domains,
with integrally closed base and Dedekind extension, assume separable fraction fields and separable
residue fields at all maximal ideals. If the differential module is cyclic locally at every
maximal ideal, a base derivation taking some element to `1` induces a perfect differential trace
pairing. -/
theorem bijective_liftKaehlerDifferential_traceDerivation [IsDedekindDomain B]
    (D : Derivation k R R) (t : R) (ht : D t = 1)
    (hres : ∀ q : Ideal B, q.IsMaximal → Algebra.IsSeparable (R ⧸ q.under R) (B ⧸ q))
    (hcyc : ∀ q : Ideal B, q.IsMaximal →
      ∃ ω : Ω[B⁄k], ∀ η : Ω[B⁄k], ∃ s ∉ q, ∃ a : B, s • η = a • ω) :
    Function.Bijective (traceDerivation (B := B) D).liftKaehlerDifferential := by
  refine ⟨D.injective_liftKaehlerDifferential_traceDerivation (fun h ↦ ?_)
    (Algebra.trace_ne_zero_of_isSeparable_fractionRing R B K L) hcyc, ?_⟩
  · simp [h] at ht
  let ψ := (traceDerivation (B := B) D).liftKaehlerDifferential
  let tr := PrecompLinearMap.ofLinearMap (Algebra.trace R B)
  have ht' : ψ (KaehlerDifferential.D k B (algebraMap R B t)) = tr := by
    rw [liftKaehlerDifferential_comp_D, traceDerivation_algebraMap, ht]
    apply PrecompLinearMap.ext
    simp [tr]
  intro φ
  let I : Ideal B := Submodule.comap (LinearMap.toSpanSingleton B _ φ) (LinearMap.range ψ)
  suffices I = ⊤ by
    have h : (1 : B) ∈ I := this ▸ Submodule.mem_top
    simpa [I] using h
  by_contra hI
  obtain ⟨q, hq, hIq⟩ := Ideal.exists_le_maximal I hI
  have := hres q hq
  obtain ⟨a, ha⟩ := q.exists_not_conductor_le (p := q.under R)
  have := IsFractionRing.finite_of_free (R := R) (S := B) (T := L) (QR := K)
  have ha' := TauCeti.algebra_adjoin_eq_top_of_conductor_ne_bot K L (x := a)
    (fun h ↦ ha (h ▸ bot_le))
  obtain ⟨c, hc⟩ := Algebra.exists_smul_trace_eq_of_adjoin_eq_top ha' φ
  have hmem (x : B) (ω : Ω[B⁄k]) (h : x • φ = ψ ω) : x ∈ I := ⟨ω, h.symm⟩
  rcases derivative_or_mapCoeffs_notMem D t ht q ha (hcyc q hq) with hd | hD
  · exact hd (hIq (hmem _ (c • KaehlerDifferential.D k B (algebraMap R B t))
      (by rw [hc, LinearMap.map_smul, ht'])))
  · refine hD (hIq (hmem _ (-(c • KaehlerDifferential.D k B a)) ?_))
    have hne := minpoly.aeval_derivative_ne_zero_of_isSeparable K L
      (Algebra.IsIntegral.isIntegral (R := R) a)
      (Algebra.IsSeparable.isSeparable K (algebraMap B L a))
    apply (smul_right_injective _ hne)
    -- Expose multiplication by the polynomial derivative before substituting the trace law.
    change _ • (_ • φ) = _ • ψ _
    have hF := traceDerivation_aeval D (minpoly R a) a
    rw [minpoly.aeval, map_zero] at hF
    have hF' := eq_neg_of_add_eq_zero_right hF.symm
    rw [smul_comm _ _ φ, hc, LinearMap.map_neg, LinearMap.map_smul, smul_neg,
      liftKaehlerDifferential_comp_D, smul_comm _ c (D.traceDerivation a), hF', smul_neg,
      neg_neg]
    exact smul_comm _ _ _

end Derivation

end
