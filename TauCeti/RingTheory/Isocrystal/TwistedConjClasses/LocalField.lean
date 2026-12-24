/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RingTheory.Isocrystal.DecentBasis.LocalField
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.Acceptable
public import TauCeti.RingTheory.Valuation.Discrete.AddVal
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.RingTheory.LocalRing.Frobenius.Lift

/-!
# Acceptable classes in `GL_n` over a nonarchimedean local field

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` the arithmetic Frobenius and `π` a uniformizer of `E`. This file specializes the
Kottwitz invariant, the basic classes and the acceptable classes of `σ`-conjugacy classes in
`GL_n` to `Breve E`, where they describe Kottwitz's set `B(GL_n)` and its finite subsets
`B(GL_n, {μ})`. This holds in both characteristics.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.kottwitzInvariant`: the Kottwitz invariant `B(GL_n) → ℤ`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.sum_newtonVectorEquiv`: the Newton slopes of a class add up to
  its Kottwitz invariant.
* `TauCeti.MaxUnramifiedCompletion.bijOn_kottwitzInvariant_isBasic`: for `n ≠ 0` the Kottwitz
  invariant is a bijection from the basic classes to `ℤ`.
* `TauCeti.MaxUnramifiedCompletion.bijOn_newtonVectorEquiv_acceptableClasses`: for decreasing `μ`
  the Newton vector is a bijection from `B(GL_n, {μ})` to `TauCeti.admissibleNewtonVectors μ`.
* `TauCeti.MaxUnramifiedCompletion.finite_acceptableClasses`: `B(GL_n, {μ})` is finite.
* `TauCeti.MaxUnramifiedCompletion.existsUnique_isBasic_mem_acceptableClasses`: `B(GL_n, {μ})`
  contains exactly one basic class.
* `TauCeti.MaxUnramifiedCompletion.acceptableClasses_eq_of_irreducible`: `B(GL_n, {μ})` does not
  depend on the uniformizer.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §§4–6.
-/

public section

open Function Matrix MonoidHom ValuativeRel
open scoped WithZero

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

variable (E) in
/-- The Frobenius of `Breve E` preserves the normalized discrete valuation. -/
theorem discreteNormalization_frobenius (x : Breve E) :
    (valuation (Breve E)).discreteNormalization ((frobenius E : Breve E →+* Breve E) x) =
      (valuation (Breve E)).discreteNormalization x :=
  (valuation (Breve E)).isEquiv_discreteNormalization.eq_iff.2 (frobenius_valuation_eq x)

/-- A uniformizer of `E` has normalized valuation `exp (-1)` in `Breve E`. -/
theorem discreteNormalization_algebraMap_of_irreducible {π : 𝒪[E]} (hπ : Irreducible π) :
    (valuation (Breve E)).discreteNormalization (algebraMap E (Breve E) π) = WithZero.exp (-1) := by
  have := breveIsDiscreteValuationRing E
  have h := hπ.algebraMap_integer_breve.isUniformizer_valuation (K := Breve E)
  rw [Valuation.HasExtension.val_algebraMap] at h
  exact h.discreteNormalization_eq_exp_neg_one

variable (E) in
/-- The Frobenius of `Breve E` has elements of every minimal period `n ≠ 0`. -/
theorem exists_minimalPeriod_frobenius_eq {n : ℕ} (hn : n ≠ 0) :
    ∃ x, minimalPeriod (frobenius E : Breve E →+* Breve E) x = n := by
  have := breveIsAdicComplete E
  obtain ⟨p, f, hp, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  have : Fact p.Prime := ⟨hp⟩
  have : FaithfulSMul 𝒪[Breve E] (Breve E) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  exact IsLocalRing.exists_minimalPeriod_eq_of_algebraMap (O := 𝒪[Breve E])
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hf hφ hn

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (E ι) in
/-- The **Kottwitz invariant** `κ : B(GL_n) → π₁(GL_n)_Γ = ℤ`: the class of `b` is sent to the
normalized valuation of `det b`. -/
noncomputable abbrev kottwitzInvariant :
    (GeneralLinearGroup.map (n := ι) (frobenius E : Breve E →+* Breve E)).TwistedConjClasses → ℤ :=
  TwistedConjClasses.kottwitzInvariant (discreteNormalization_frobenius E)

/-- The decreasing tuple `newtonVectorEquiv hπ n c` is a tuple of Newton slopes of `c`. -/
theorem hasNewtonSlopes_newtonVectorEquiv {π : 𝒪[E]} (hπ : Irreducible π) {n : ℕ}
    (c : (GeneralLinearGroup.map (n := Fin n)
      (frobenius E : Breve E →+* Breve E)).TwistedConjClasses) :
    c.HasNewtonSlopes (algebraMap E (Breve E) π) (newtonVectorEquiv hπ n c : Fin n → ℚ) := by
  obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ c
  exact TwistedConjClasses.hasNewtonSlopes_mk.2 ((newtonVectorEquiv_mk_eq_iff hπ).1 rfl)

/-- **The Newton slopes of a class add up to its Kottwitz invariant.** -/
theorem sum_newtonVectorEquiv {π : 𝒪[E]} (hπ : Irreducible π) {n : ℕ}
    (c : (GeneralLinearGroup.map (n := Fin n)
      (frobenius E : Breve E →+* Breve E)).TwistedConjClasses) :
    ∑ i, (newtonVectorEquiv hπ n c : Fin n → ℚ) i = kottwitzInvariant E (Fin n) c :=
  (hasNewtonSlopes_newtonVectorEquiv hπ c).sum_eq_kottwitzInvariant
    (discreteNormalization_frobenius E)
    (discreteNormalization_algebraMap_of_irreducible hπ)

/-- **Basic classes in `B(GL_n)` correspond to integers.** For `n ≠ 0` the Kottwitz invariant is a
bijection from the basic classes to `ℤ`. -/
theorem bijOn_kottwitzInvariant_isBasic [Nonempty ι] {π : 𝒪[E]} (hπ : Irreducible π) :
    Set.BijOn (kottwitzInvariant E ι) {c | c.IsBasic (algebraMap E (Breve E) π)} Set.univ :=
  TwistedConjClasses.bijOn_kottwitzInvariant_isBasic (discreteNormalization_frobenius E)
    (discreteNormalization_algebraMap_of_irreducible hπ) (by simp)
    fun _ ↦ exists_minimalPeriod_frobenius_eq E

/-- A uniformizer of `E` is nonzero in `Breve E` and does not have valuation `1`. -/
private theorem algebraMap_ne_zero_and_ne_one {π : 𝒪[E]} (hπ : Irreducible π) :
    algebraMap E (Breve E) π ≠ 0 ∧
      (valuation (Breve E)).discreteNormalization (algebraMap E (Breve E) π) ≠ 1 := by
  have h := discreteNormalization_algebraMap_of_irreducible hπ
  exact ⟨(Valuation.ne_zero_iff _).1 (h ▸ WithZero.exp_ne_zero),
    by simp [h, ← WithZero.exp_zero]⟩

/-- A class is acceptable for `μ` exactly when its Newton vector is majorized by `μ`. -/
theorem mem_acceptableClasses_iff_majorizes_newtonVectorEquiv {π : 𝒪[E]} (hπ : Irreducible π)
    {n : ℕ} {c : (GeneralLinearGroup.map (n := Fin n)
      (frobenius E : Breve E →+* Breve E)).TwistedConjClasses} {μ : Fin n → ℤ} :
    c ∈ GeneralLinear.acceptableClasses _ (algebraMap E (Breve E) π) μ ↔
      Majorizes (newtonVectorEquiv hπ n c : Fin n → ℚ) fun i ↦ (μ i : ℚ) :=
  GeneralLinear.mem_acceptableClasses_iff_majorizes (discreteNormalization_frobenius E)
    (algebraMap_ne_zero_and_ne_one hπ).2 (by simp)
    (hasNewtonSlopes_newtonVectorEquiv hπ c)

/-- **Acceptable classes and Newton vectors.** For decreasing `μ` the Newton vector is a bijection
from `B(GL_n, {μ})` to the set `TauCeti.admissibleNewtonVectors μ` of Newton vectors `ν ≼ μ`. -/
theorem bijOn_newtonVectorEquiv_acceptableClasses {π : 𝒪[E]} (hπ : Irreducible π) {n : ℕ}
    {μ : Fin n → ℤ} (hμ : Antitone μ) :
    Set.BijOn (fun c ↦ (newtonVectorEquiv hπ n c : Fin n → ℚ))
      (GeneralLinear.acceptableClasses _ (algebraMap E (Breve E) π) μ)
      (admissibleNewtonVectors μ) := by
  have key (c) : c ∈ GeneralLinear.acceptableClasses _ (algebraMap E (Breve E) π) μ ↔
      (newtonVectorEquiv hπ n c : Fin n → ℚ) ∈ admissibleNewtonVectors μ :=
    GeneralLinear.mem_acceptableClasses_iff_mem_admissibleNewtonVectors
      (discreteNormalization_frobenius E) (discreteNormalization_algebraMap_of_irreducible hπ)
      (by simp) hμ (newtonVectorEquiv hπ n c).property.antitone
      (hasNewtonSlopes_newtonVectorEquiv hπ c)
  refine ⟨fun c ↦ (key c).1, (Subtype.val_injective.comp (Equiv.injective _)).injOn,
    fun ν hν ↦ ?_⟩
  have h : (newtonVectorEquiv hπ n ((newtonVectorEquiv hπ n).symm
      ⟨ν, (mem_admissibleNewtonVectors.1 hν).1⟩) : Fin n → ℚ) = ν := by
    rw [Equiv.apply_symm_apply]
  exact ⟨_, (key _).2 (h.symm ▸ hν), h⟩

/-- **`B(GL_n, {μ})` is finite.** -/
theorem finite_acceptableClasses {π : 𝒪[E]} (hπ : Irreducible π) (μ : ι → ℤ) :
    (GeneralLinear.acceptableClasses (frobenius E : Breve E →+* Breve E)
      (algebraMap E (Breve E) π) μ).Finite :=
  GeneralLinear.finite_acceptableClasses (discreteNormalization_frobenius E)
    (discreteNormalization_algebraMap_of_irreducible hπ) (by simp)
    (fun _ ↦ exists_minimalPeriod_frobenius_eq E) μ

/-- **`B(GL_n, {μ})` contains exactly one basic class.** -/
theorem existsUnique_isBasic_mem_acceptableClasses {π : 𝒪[E]} (hπ : Irreducible π) (μ : ι → ℤ) :
    ∃! b, b.IsBasic (algebraMap E (Breve E) π) ∧
      b ∈ GeneralLinear.acceptableClasses (frobenius E : Breve E →+* Breve E)
        (algebraMap E (Breve E) π) μ :=
  GeneralLinear.existsUnique_isBasic_mem_acceptableClasses (discreteNormalization_frobenius E)
    (algebraMap_ne_zero_and_ne_one hπ).1 (algebraMap_ne_zero_and_ne_one hπ).2 (by simp)
    (fun _ ↦ exists_minimalPeriod_frobenius_eq E) μ

/-- The Newton slopes of a class do not depend on the uniformizer of `E`. -/
theorem twistedConjClasses_hasNewtonSlopes_iff_of_irreducible {π ϖ : 𝒪[E]} (hπ : Irreducible π)
    (hϖ : Irreducible ϖ) {κ : Type*} {s : κ → ℚ} {c : (GeneralLinearGroup.map (n := ι)
      (frobenius E : Breve E →+* Breve E)).TwistedConjClasses} :
    c.HasNewtonSlopes (algebraMap E (Breve E) π) s ↔
      c.HasNewtonSlopes (algebraMap E (Breve E) ϖ) s := by
  obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ c
  simp only [TwistedConjClasses.hasNewtonSlopes_mk, hasNewtonSlopes_iff_of_irreducible hπ hϖ]

/-- `B(GL_n, {μ})` does not depend on the uniformizer of `E`. -/
theorem acceptableClasses_eq_of_irreducible {π ϖ : 𝒪[E]} (hπ : Irreducible π)
    (hϖ : Irreducible ϖ) (μ : ι → ℤ) :
    GeneralLinear.acceptableClasses (frobenius E : Breve E →+* Breve E)
        (algebraMap E (Breve E) π) μ =
      GeneralLinear.acceptableClasses _ (algebraMap E (Breve E) ϖ) μ := by
  ext c
  simp only [GeneralLinear.mem_acceptableClasses,
    twistedConjClasses_hasNewtonSlopes_iff_of_irreducible hπ hϖ]

end TauCeti.MaxUnramifiedCompletion
