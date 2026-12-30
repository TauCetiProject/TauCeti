/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RingTheory.Isocrystal.DecentBasis.LocalField
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.Acceptable
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.Levi
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation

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
* `TauCeti.MaxUnramifiedCompletion.twistedConjClasses_hasNewtonSlopes_iff_of_irreducible`,
  `TauCeti.MaxUnramifiedCompletion.isBasic_iff_of_irreducible` and
  `TauCeti.MaxUnramifiedCompletion.acceptableClasses_eq_of_irreducible`: the Newton slopes of a
  class, whether it is basic, and `B(GL_n, {μ})` do not depend on the uniformizer.
* `TauCeti.MaxUnramifiedCompletion.existsUnique_blockDiagonal_iff`: a basic class has a unique
  lift to the block Levi precisely when its slope denominator divides every block size.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §§4–6.
-/

public section

open Function Matrix MonoidHom ValuativeRel
open scoped WithZero

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (E ι) in
/-- The **Kottwitz invariant** `κ : B(GL_n) → π₁(GL_n)_Γ = ℤ`: the class of `b` is sent to
`ord (det b)`, the order of `det b` for the normalized valuation, for which a uniformizer has
order `1`. -/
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

/-- A class is acceptable for `μ` exactly when its Newton vector is majorized by `μ`. -/
theorem mem_acceptableClasses_iff_majorizes_newtonVectorEquiv {π : 𝒪[E]} (hπ : Irreducible π)
    {n : ℕ} {c : (GeneralLinearGroup.map (n := Fin n)
      (frobenius E : Breve E →+* Breve E)).TwistedConjClasses} {μ : Fin n → ℤ} :
    c ∈ GeneralLinear.acceptableClasses _ (algebraMap E (Breve E) π) μ ↔
      Majorizes (newtonVectorEquiv hπ n c : Fin n → ℚ) fun i ↦ (μ i : ℚ) :=
  GeneralLinear.mem_acceptableClasses_iff_majorizes (discreteNormalization_frobenius E)
    (discreteNormalization_algebraMap_ne_one_of_irreducible hπ)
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
      hμ (newtonVectorEquiv hπ n c).property.antitone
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
    hπ.algebraMap_breve_ne_zero
    (discreteNormalization_algebraMap_ne_one_of_irreducible hπ) (by simp)
    (fun _ ↦ exists_minimalPeriod_frobenius_eq E) μ

/-- The Newton slopes of a class do not depend on the uniformizer of `E`. -/
theorem twistedConjClasses_hasNewtonSlopes_iff_of_irreducible {π ϖ : 𝒪[E]} (hπ : Irreducible π)
    (hϖ : Irreducible ϖ) {κ : Type*} {s : κ → ℚ} {c : (GeneralLinearGroup.map (n := ι)
      (frobenius E : Breve E →+* Breve E)).TwistedConjClasses} :
    c.HasNewtonSlopes (algebraMap E (Breve E) π) s ↔
      c.HasNewtonSlopes (algebraMap E (Breve E) ϖ) s := by
  obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ c
  simp only [TwistedConjClasses.hasNewtonSlopes_mk, hasNewtonSlopes_iff_of_irreducible hπ hϖ]

/-- Whether a class is basic does not depend on the uniformizer of `E`. -/
theorem isBasic_iff_of_irreducible {π ϖ : 𝒪[E]} (hπ : Irreducible π) (hϖ : Irreducible ϖ)
    {c : (GeneralLinearGroup.map (n := ι) (frobenius E : Breve E →+* Breve E)).TwistedConjClasses} :
    c.IsBasic (algebraMap E (Breve E) π) ↔ c.IsBasic (algebraMap E (Breve E) ϖ) := by
  simp only [TwistedConjClasses.isBasic_iff,
    twistedConjClasses_hasNewtonSlopes_iff_of_irreducible hπ hϖ]

/-- `B(GL_n, {μ})` does not depend on the uniformizer of `E`. -/
theorem acceptableClasses_eq_of_irreducible {π ϖ : 𝒪[E]} (hπ : Irreducible π)
    (hϖ : Irreducible ϖ) (μ : ι → ℤ) :
    GeneralLinear.acceptableClasses (frobenius E : Breve E →+* Breve E)
        (algebraMap E (Breve E) π) μ =
      GeneralLinear.acceptableClasses _ (algebraMap E (Breve E) ϖ) μ := by
  ext c
  simp only [GeneralLinear.mem_acceptableClasses,
    twistedConjClasses_hasNewtonSlopes_iff_of_irreducible hπ hϖ]

open MonoidHom.TwistedConjClasses

variable {κ : ι → Type*}
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {b : (GeneralLinearGroup.map (n := Sigma κ)
    (frobenius E : Breve E →+* Breve E)).TwistedConjClasses}

/-- **Basic Levi fibres for `GL_n` over a local field.** A basic class of slope `q` has
exactly one lift to the block Levi if and only if the denominator of `q` divides each
block size. -/
theorem existsUnique_blockDiagonal_iff {π : 𝒪[E]} (hπ : Irreducible π) {q : ℚ}
    (hq : b.HasNewtonSlopes (algebraMap E (Breve E) π) fun _ : Sigma κ ↦ q) :
    (∃! c, TwistedConjClasses.blockDiagonal κ (frobenius E : Breve E →+* Breve E) c = b) ↔
      ∀ i, q.den ∣ Fintype.card (κ i) := by
  have hu := hπ.algebraMap_integer_breve.isUniformizer_valuation (K := Breve E)
  rw [Valuation.HasExtension.val_algebraMap] at hu
  have hper := fun n ↦ exists_minimalPeriod_frobenius_eq E (n := n)
  have hσπ : (frobenius E : Breve E →+* Breve E) (algebraMap E (Breve E) π) =
      algebraMap E (Breve E) π := by simp
  rw [← mem_range_blockDiagonal_iff_of_hasNewtonSlopes_const hσπ hper
    (frobenius_valuation_eq (E := E)) hu hq]
  have hb := (isBasic_iff.mpr ⟨q, hq⟩).subsingleton_fiber_blockDiagonal hσπ hper
  exact ⟨fun h ↦ h.exists, fun ⟨c, hc⟩ ↦ ⟨c, hc, fun _ hd ↦ hb hd hc⟩⟩

end TauCeti.MaxUnramifiedCompletion
