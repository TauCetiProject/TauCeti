/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.RingTheory.NoetherNormalization.Cone
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Generic points and étale projections for cone Noether normalizations

* `TauCeti.exists_minimalPrime_residueField_colon`, `TauCeti.injective_away_lift_of_mul_eq_zero`:
  minimal prime `q = (0 : γ) ≤ P` and injectivity of `Localization.Away (γ * c) →+* B`.
* `TauCeti.exists_generic_noetherNormalization`: over an infinite field `k`, a tuple `w₀ : ι → A`
  not wholly in `P` admits `κ : Localization.Away β ↪ q.ResidueField` and a unit-rescaled `w`
  with `∑ i, Λ 0 i • w i = 1`, `IsNoetherNormalization k Λ (κ ∘ w)`, and
  `LiesOnCone k (κ ∘ w) (algebraMap A q.ResidueField ∘ w₀)`.
* `TauCeti.isEtaleAt_bot_of_isSeparable`, `TauCeti.exists_etale_away_of_isSeparable`: generic
  étaleness at `⊥` and away from a nonzero element `δ` for separable fraction-field extensions.
* `TauCeti.nonempty_basis_kaehler_of_formallyEtale_mvPolynomial`,
  `TauCeti.nonempty_equiv_of_formallyEtale_mvPolynomial`: Kähler differential basis and
  cardinality invariance for formally étale polynomial coordinates.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026
  Anthropic, PBC), files `src/Lib/Cohomology/PointClass/LinearIndependence.lean`
  (`exists_residueField_algHom_ker_le`, `New.Variety.exists_generic_chart`,
  `New.Variety.exists_etale_projection`) and `src/Lib/General/Geometry/EtaleCharts.lean`
  (`New.Variety.EtaleChart.nonempty_basis_kaehler`).
-/

public section

namespace TauCeti

/-- Below any prime ideal `P` of a reduced Noetherian ring `A` lies a minimal prime `q` that is
the annihilator of some `γ : A`: `algebraMap A q.ResidueField` kills `{x | x * γ = 0}` and does
not vanish at `γ`. -/
theorem exists_minimalPrime_residueField_colon {A : Type*} [CommRing A] [IsNoetherianRing A]
    [IsReduced A] (P : Ideal A) [P.IsPrime] :
    ∃ (q : Ideal A) (_ : q.IsPrime) (γ : A), q ≤ P ∧
      (∀ x : A, algebraMap A q.ResidueField x = 0 ↔ x * γ = 0) ∧
      algebraMap A q.ResidueField γ ≠ 0 := by
  obtain ⟨q, hq, hqP⟩ : ∃ q ∈ ((⊥ : Ideal A).colon {1}).minimalPrimes, q ≤ P :=
    Ideal.exists_minimalPrimes_le fun x hx ↦ by
      simp only [Submodule.mem_colon_singleton, smul_eq_mul, mul_one, Ideal.mem_bot] at hx
      simp [hx]
  have hq_prime : q.IsPrime := hq.isPrime
  obtain ⟨γ, hγ⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes hq
  have hiff (x : A) : algebraMap A q.ResidueField x = 0 ↔ x * γ = 0 := by
    have hq_ker : algebraMap A q.ResidueField x = 0 ↔ x ∈ q := by
      rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
    exact hq_ker.trans (by
      simpa [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_bot] using Ideal.ext_iff.mp hγ x)
  refine ⟨q, hq_prime, γ, hqP, hiff, fun hγ0 ↦ ?_⟩
  have hsq : γ ^ 2 = 0 := by simpa [sq] using (hiff γ).mp hγ0
  exact one_ne_zero (α := q.ResidueField)
    (by simpa [map_one] using (hiff 1).mpr (by simpa [one_mul] using IsReduced.eq_zero γ ⟨2, hsq⟩))

/-- If `ψ : A →+* B` kills exactly the annihilator of `γ` and sends `γ * c` to a unit, then
`IsLocalization.Away.lift (γ * c) hunit : Localization.Away (γ * c) →+* B` is injective. -/
theorem injective_away_lift_of_mul_eq_zero {A B : Type*} [CommRing A] [CommRing B]
    (ψ : A →+* B) {γ c : A} (hψ : ∀ x : A, ψ x = 0 ↔ x * γ = 0) (hunit : IsUnit (ψ (γ * c))) :
    Function.Injective
      (IsLocalization.Away.lift (S := Localization.Away (γ * c)) (γ * c) hunit) := by
  have hγc : IsUnit (algebraMap A (Localization.Away (γ * c)) (γ * c)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (γ * c)) (γ * c)
  have hγ_unit : IsUnit (algebraMap A (Localization.Away (γ * c)) γ) :=
    isUnit_of_mul_isUnit_left (by rwa [← map_mul])
  refine IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers (γ * c))
    (Localization.Away (γ * c)) _ fun r hr ↦ hγ_unit.mul_right_cancel ?_
  rw [← map_mul, (hψ r).mp (by simpa [IsLocalization.Away.lift_eq] using hr), map_zero, zero_mul]

/-- Over an infinite field `k`, for a reduced Noetherian `k`-algebra `A`, a prime `P`, and a tuple
`w₀ : ι → A` not wholly in `P`, there exist a minimal prime `q ≤ P`, `β : A`, an injective
`κ : Localization.Away β →ₐ[k] q.ResidueField`, `Λ`, and a unit `u` normalizing `w = u⁻¹ • w₀`. -/
theorem exists_generic_noetherNormalization {k A ι : Type*} [Field k] [Infinite k] [CommRing A]
    [Algebra k A] [IsNoetherianRing A] [IsReduced A] [Fintype ι] (P : Ideal A) [P.IsPrime]
    {w₀ : ι → A} (hw₀ : ∃ i : ι, w₀ i ∉ P) :
    ∃ (q : Ideal A) (_ : q.IsPrime) (β : A) (κ : Localization.Away β →ₐ[k] q.ResidueField)
      (n : ℕ) (Λ : Fin (n + 1) → ι → k) (u : (Localization.Away β)ˣ),
      q ≤ P ∧ Function.Injective κ ∧
      κ.comp (IsScalarTower.toAlgHom k A (Localization.Away β)) =
        IsScalarTower.toAlgHom k A q.ResidueField ∧
      (let w : ι → Localization.Away β := fun i ↦ ↑u⁻¹ * algebraMap A (Localization.Away β) (w₀ i)
       (∑ i, Λ 0 i • w i = 1) ∧ IsNoetherNormalization k Λ (κ ∘ w) ∧
       LiesOnCone k (κ ∘ w) (fun i ↦ algebraMap A q.ResidueField (w₀ i))) := by
  obtain ⟨q, hq_prime, γ, hqP, hψ_iff, hψγ⟩ := exists_minimalPrime_residueField_colon P
  let ψ : A →ₐ[k] q.ResidueField := IsScalarTower.toAlgHom k A q.ResidueField
  obtain ⟨i₀, hi₀⟩ := hw₀
  have hψw₀_ne : (fun i : ι ↦ ψ (w₀ i)) ≠ 0 := fun hzero ↦ hi₀ <| hqP <| by
    rw [← Ideal.ker_algebraMap_residueField q, RingHom.mem_ker]; exact congrFun hzero i₀
  obtain ⟨n, Λ, hΛ₀, hΛ⟩ := exists_isNoetherNormalization (k := k) hψw₀_ne
  let c : A := ∑ i, Λ 0 i • w₀ i
  have hψc : ψ c ≠ 0 := by simpa [c, map_sum, map_smul] using hΛ₀
  let β : A := γ * c
  have hunit_β : IsUnit (ψ.toRingHom β) := by rw [map_mul]; exact (mul_ne_zero hψγ hψc).isUnit
  let κ : Localization.Away β →ₐ[k] q.ResidueField :=
    { IsLocalization.Away.lift (S := Localization.Away β) β hunit_β with
      commutes' := fun r ↦ by
        rw [IsScalarTower.algebraMap_apply k A (Localization.Away β)]
        exact (IsLocalization.Away.lift_eq (S := Localization.Away β) β hunit_β _).trans
          (ψ.commutes r) }
  have hκ_comp : κ.comp (IsScalarTower.toAlgHom k A (Localization.Away β)) = ψ := by
    ext x; exact IsLocalization.Away.lift_eq (S := Localization.Away β) β hunit_β x
  have hβ_unit : IsUnit (algebraMap A (Localization.Away β) (γ * c)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away β) β
  let u := (isUnit_of_mul_isUnit_right (x := algebraMap A (Localization.Away β) γ)
    (by rwa [← map_mul])).unit
  have hκ_u : IsUnit (κ (u⁻¹ : (Localization.Away β)ˣ)) := u⁻¹.isUnit.map κ
  have hκw_eq : (fun i ↦ κ (↑u⁻¹ * algebraMap A (Localization.Away β) (w₀ i))) =
      κ (u⁻¹ : (Localization.Away β)ˣ) • fun i ↦ ψ (w₀ i) := by
    ext i; rw [map_mul, Pi.smul_apply, smul_eq_mul]; congr 1; exact AlgHom.congr_fun hκ_comp (w₀ i)
  refine ⟨q, hq_prime, β, κ, n, Λ, u, hqP,
    injective_away_lift_of_mul_eq_zero ψ.toRingHom hψ_iff hunit_β, hκ_comp, ?_, ?_, ?_⟩
  · have hsum : ∑ i, Λ 0 i • (↑u⁻¹ * algebraMap A (Localization.Away β) (w₀ i)) =
        ↑u⁻¹ * IsScalarTower.toAlgHom k A (Localization.Away β) c := by
      simp [c, map_sum, map_smul, Finset.mul_sum]
    rw [hsum]; exact u.inv_mul
  · rw [Function.comp_def, hκw_eq]; exact hΛ _ hκ_u.ne_zero
  · rw [Function.comp_def, hκw_eq]; exact (liesOnCone_smul_left_iff hκ_u).mpr (liesOnCone_refl _)

/-- An integral domain `A` over `S` with separable fraction-field extension over `K = Frac(S)` is
étale at `⊥`. -/
theorem isEtaleAt_bot_of_isSeparable (S A K L : Type*) [CommRing S] [CommRing A] [IsDomain A]
    [Algebra S A] [Field K] [Field L] [Algebra S K] [IsFractionRing S K] [Algebra A L]
    [IsFractionRing A L] [Algebra S L] [IsScalarTower S A L] [Algebra K L] [IsScalarTower S K L]
    [Algebra.IsSeparable K L] : Algebra.IsEtaleAt S (⊥ : Ideal A) := by
  have : Algebra.FormallyEtale S K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors S)
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  have : Algebra.FormallyEtale S L := Algebra.FormallyEtale.comp S K L
  have : IsLocalization (nonZeroDivisors A) (Localization (⊥ : Ideal A).primeCompl) := by
    rw [← Ideal.primeCompl_bot]; infer_instance
  exact Algebra.FormallyEtale.of_equiv ((IsLocalization.algEquiv (nonZeroDivisors A) L
    (Localization (⊥ : Ideal A).primeCompl)).restrictScalars S)

/-- A finitely presented domain `A` over `S` whose fraction-field extension over `K = Frac(S)` is
separable becomes étale after inverting some nonzero element `δ : A`. -/
theorem exists_etale_away_of_isSeparable (S A K L : Type*) [CommRing S] [CommRing A] [IsDomain A]
    [Algebra S A] [Algebra.FinitePresentation S A] [Field K] [Field L] [Algebra S K]
    [IsFractionRing S K] [Algebra A L] [IsFractionRing A L] [Algebra S L] [IsScalarTower S A L]
    [Algebra K L] [IsScalarTower S K L] [Algebra.IsSeparable K L] :
    ∃ δ : A, δ ≠ 0 ∧ Algebra.Etale S (Localization.Away δ) := by
  have : Algebra.IsEtaleAt S (⊥ : Ideal A) := isEtaleAt_bot_of_isSeparable S A K L
  obtain ⟨δ, hδ, het⟩ := Algebra.exists_etale_of_isEtaleAt (R := S) (⊥ : Ideal A)
  exact ⟨δ, by simpa [Ideal.mem_bot] using hδ, het⟩

/-- A formally étale `k`-algebra map `MvPolynomial σ k →ₐ[k] A` induces a `σ`-indexed `A`-module
basis of the Kähler differentials `Ω[A⁄k]`. -/
theorem nonempty_basis_kaehler_of_formallyEtale_mvPolynomial {k A σ : Type*} [CommRing k]
    [CommRing A] [Algebra k A] (f : MvPolynomial σ k →ₐ[k] A) (hf : f.toRingHom.FormallyEtale) :
    Nonempty (Module.Basis σ A (KaehlerDifferential k A)) := by
  let : Algebra (MvPolynomial σ k) A := f.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial σ k) A :=
    IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have : Algebra.FormallyEtale (MvPolynomial σ k) A := RingHom.formallyEtale_algebraMap.mp hf
  exact ⟨IsBaseChange.basis (KaehlerDifferential.mvPolynomialBasis k σ)
    (KaehlerDifferential.isBaseChange_of_formallyEtale k (MvPolynomial σ k) A)⟩

/-- If a nontrivial `k`-algebra `A` admits formally étale `k`-algebra homomorphisms from
`MvPolynomial σ k` and `MvPolynomial τ k`, then `σ` and `τ` have the same cardinality. -/
theorem nonempty_equiv_of_formallyEtale_mvPolynomial {k A σ τ : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [Nontrivial A] (f : MvPolynomial σ k →ₐ[k] A) (hf : f.toRingHom.FormallyEtale)
    (g : MvPolynomial τ k →ₐ[k] A) (hg : g.toRingHom.FormallyEtale) : Nonempty (σ ≃ τ) := by
  obtain ⟨b₁⟩ := nonempty_basis_kaehler_of_formallyEtale_mvPolynomial f hf
  obtain ⟨b₂⟩ := nonempty_basis_kaehler_of_formallyEtale_mvPolynomial g hg
  exact ⟨b₁.indexEquiv b₂⟩

end TauCeti
