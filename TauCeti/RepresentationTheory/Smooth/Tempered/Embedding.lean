/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.Basic
public import TauCeti.RepresentationTheory.Smooth.Tempered.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.RepresentationTheory.LinearCharacter.BaseChange
import TauCeti.RepresentationTheory.Smooth.BaseChange

/-!
# Temperedness at a complex embedding of the coefficient field

Let `F` be a nonarchimedean local field and let `ρ` be a representation of `GL m F` over a field
`E`, for instance an algebraic closure of `ℚ`. For a field embedding `ι : E →+* ℂ`, the
representation `ρ` is *`ι`-tempered* when `ℂ ⊗[E, ι] ρ` is tempered, and *absolutely tempered* when
this holds for every `ι`.

The central character of `ℂ ⊗[E, ι] ρ` is that of `ρ` followed by `ι`, and if `E` is algebraically
closed, so are the exponents. In that case `ρ` is `ι`-tempered exactly when it is admissible, its
central character `ω` satisfies `|ι (ω z)| = 1`, and its exponents `χ` satisfy
`|ι (χ a)| ≤ δ_P(a) ^ (1/2)` on the negative cones. In particular `ι`-temperedness depends on `ι`
only through the absolute values of these elements of `E`. They do depend on `ι` in
general: a root of `X⁴ - X³ - X² - X + 1` on the unit circle has a conjugate of absolute value
greater than `1`. If `E` is algebraically closed and all the values of the exponents are Weil
`q`-numbers of integer weights, then their absolute values are the same at every embedding, and a
representation which is tempered at one embedding is tempered at all of them.

The same statements are proved for Casselman's strict criterion.

## Main definitions

* `Representation.IsIotaTempered ι ρ`: `ℂ ⊗[E, ι] ρ` is tempered.
* `Representation.SatisfiesIotaStrictCasselmanCriterion ι ρ`: `ℂ ⊗[E, ι] ρ` satisfies Casselman's
  strict criterion.
* `Representation.IsAbsolutelyTempered ρ`: `ρ` is `ι`-tempered for every `ι`.
* `Representation.HasWeilExponents ρ q`: all values of the exponents of `ρ` are Weil `q`-numbers of
  integer weights.

## Main results

* `Representation.isIotaTempered_iff`,
  `Representation.satisfiesIotaStrictCasselmanCriterion_iff`: the criteria in terms of the
  central character and the exponents of `ρ` itself.
* `Representation.HasWeilExponents.isIotaTempered_iff`,
  `Representation.HasWeilExponents.satisfiesIotaStrictCasselmanCriterion_iff`: independence of the
  embedding for representations with Weil exponents over an algebraically closed field.
* `Representation.HasWeilExponents.isAbsolutelyTempered_iff`: such a representation is absolutely
  tempered as soon as it is `ι`-tempered for one `ι`.
* `Representation.isIotaTempered_ofLinearCharacter_iff`: the case of characters of `GL₁`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.4.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1 (2023), §4.1, Definition 4.1.
-/

public section

open Matrix TauCeti
open scoped TensorProduct

namespace Representation

section Weil

variable {E F V m : Type*} [Field E] [CharZero E] [CommRing F] [Fintype m] [DecidableEq m]
  [AddCommGroup V] [Module E V] (ρ : Representation E (GL m F) V) (q : ℝ)

/-- A representation of `GL m F` has **Weil exponents** for `q` if all values of its exponents along
all rankings are Weil `q`-numbers of integer weights. For a nonzero representation with a central
character this includes the values of the central character, which is the exponent along a constant
ranking (`Representation.isBlockExponent_const`). -/
def HasWeilExponents : Prop :=
  ∀ ⦃r : ℕ⦄ (b : m → Fin r) (χ : (Fin r → Fˣ) →* Eˣ), IsBlockExponent ρ b χ →
    ∀ a, ∃ n : ℤ, IsWeilNumber q n (χ a : E)

/-- Unfolding of `Representation.HasWeilExponents`. -/
theorem hasWeilExponents_def : HasWeilExponents ρ q ↔
    ∀ ⦃r : ℕ⦄ (b : m → Fin r) (χ : (Fin r → Fˣ) →* Eˣ), IsBlockExponent ρ b χ →
      ∀ a, ∃ n : ℤ, IsWeilNumber q n (χ a : E) :=
  .rfl

variable {ρ q}

/-- The values of Weil exponents have the same absolute value at any two embeddings. -/
theorem HasWeilExponents.norm_apply_eq (h : HasWeilExponents ρ q) (ι ι' : E →+* ℂ) {r : ℕ}
    {b : m → Fin r} {χ : (Fin r → Fˣ) →* Eˣ} (hχ : IsBlockExponent ρ b χ) (a : Fin r → Fˣ) :
    ‖ι (χ a)‖ = ‖ι' (χ a)‖ := by
  obtain ⟨n, hn⟩ := h b χ hχ a
  rw [hn.norm_apply_eq, hn.norm_apply_eq]

/-- For a representation with Weil exponents, the central character is unitary at one embedding
exactly when it is unitary at another. -/
theorem HasWeilExponents.exists_norm_centralCharacter_eq_one_iff (h : HasWeilExponents ρ q)
    (ι ι' : E →+* ℂ) :
    (∃ ω : Fˣ →* Eˣ, (∀ z v, ρ (GeneralLinearGroup.scalar m z) v = (ω z : E) • v) ∧
      ∀ z, ‖ι (ω z)‖ = 1) ↔
    ∃ ω : Fˣ →* Eˣ, (∀ z v, ρ (GeneralLinearGroup.scalar m z) v = (ω z : E) • v) ∧
      ∀ z, ‖ι' (ω z)‖ = 1 := by
  cases subsingleton_or_nontrivial V with
  | inl _ =>
    have hι (ι : E →+* ℂ) : ∃ ω : Fˣ →* Eˣ,
        (∀ z v, ρ (GeneralLinearGroup.scalar m z) v = (ω z : E) • v) ∧ ∀ z, ‖ι (ω z)‖ = 1 :=
      ⟨1, fun _ _ ↦ Subsingleton.elim _ _, by simp⟩
    exact iff_of_true (hι ι) (hι ι')
  | inr _ =>
    refine exists_congr fun ω ↦ and_congr_right fun hω ↦ forall_congr' fun z ↦ ?_
    -- The central character is the exponent along a constant ranking.
    have hz := h.norm_apply_eq ι ι' (isBlockExponent_const hω (0 : Fin 1)) fun _ ↦ z
    rw [MonoidHom.comp_apply, Pi.evalMonoidHom_apply] at hz
    rw [hz]

end Weil

section CentralCharacter

variable {E F V m : Type*} [Field E] [CommRing F] [Fintype m] [DecidableEq m]
  [AddCommGroup V] [Module E V] {ρ : Representation E (GL m F) V} {ι : E →+* ℂ}

/-- **The central character after an extension of scalars.** The central character of
`ℂ ⊗[E, ι] ρ` is unitary exactly when `ρ` has a central character `ω` with `|ι (ω z)| = 1` for all
`z`. -/
theorem hasUnitaryCentralCharacter_baseChangeAlong_iff :
    (ρ.baseChangeAlong ι).HasUnitaryCentralCharacter ↔
      ∃ ω : Fˣ →* Eˣ, (∀ z v, ρ (GeneralLinearGroup.scalar m z) v = (ω z : E) • v) ∧
        ∀ z, ‖ι (ω z)‖ = 1 := by
  let := ι.toAlgebra
  refine (ρ.baseChangeAlgebraMapEquiv (B := ℂ)).hasUnitaryCentralCharacter_iff.symm.trans ?_
  rw [hasUnitaryCentralCharacter_iff]
  constructor
  · rintro ⟨ω, hω, hω1⟩
    cases subsingleton_or_nontrivial V with
    | inl _ => exact ⟨1, fun _ _ ↦ Subsingleton.elim _ _, by simp⟩
    | inr _ =>
      -- A linear functional `f` with `f v₀ = 1` sends `ρ z v₀` to `ω z`, so `ω` has values in `E`.
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
      obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one E hv₀
      obtain ⟨ω₀, rfl, -⟩ := (ω.existsUnique_comp_eq_iff_of_injective _
          (Units.map_injective (algebraMap E ℂ).injective)).2 fun z ↦ by
        have hz : algebraMap E ℂ (f (ρ (GeneralLinearGroup.scalar m z) v₀)) = ω z := by
          simpa [baseChange_apply, hf, Algebra.smul_def, TensorProduct.smul_tmul'] using
            congrArg ((_root_.TensorProduct.rid E ℂ).toLinearMap ∘ₗ f.lTensor ℂ) (hω z (1 ⊗ₜ v₀))
        exact ⟨Units.mk0 _ fun h ↦ (ω z).ne_zero (by rw [← hz, h, map_zero]), Units.ext hz⟩
      have hinj := Module.FaithfullyFlat.tensorProduct_mk_injective (A := E) (B := ℂ) V
      refine ⟨ω₀, fun z v ↦ hinj ?_, by simpa [RingHom.algebraMap_toAlgebra] using hω1⟩
      simpa [baseChange_apply, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        Algebra.smul_def] using hω z (1 ⊗ₜ v)
  · rintro ⟨ω, hω, hω1⟩
    refine ⟨(Units.map (ι : E →* ℂ)).comp ω, fun z v ↦ ?_, hω1⟩
    induction v using TensorProduct.inductionOn with
    | tmul c v =>
      -- The structure homomorphism of the `E`-algebra `ℂ` is `ι` by definition.
      rw [baseChange_apply, LinearMap.baseChange_tmul, hω, TensorProduct.tmul_smul,
        ← algebraMap_smul ℂ (ω z : E), RingHom.algebraMap_toAlgebra]
      simp
    | add x y hx hy => rw [map_add, hx, hy, smul_add]

end CentralCharacter

variable {E F V m : Type*} [Field E] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype m] [DecidableEq m] [AddCommGroup V] [Module E V]
  (ι : E →+* ℂ) (ρ : Representation E (GL m F) V)

/-- A representation `ρ` of `GL m F` over a field `E` is **`ι`-tempered** for a field embedding
`ι : E →+* ℂ` if the complex representation `ℂ ⊗[E, ι] ρ` is tempered. -/
def IsIotaTempered : Prop :=
  (ρ.baseChangeAlong ι).IsTempered

/-- A representation `ρ` of `GL m F` over a field `E` satisfies **Casselman's strict criterion at a
field embedding** `ι : E →+* ℂ` if the complex representation `ℂ ⊗[E, ι] ρ` satisfies it. -/
def SatisfiesIotaStrictCasselmanCriterion : Prop :=
  (ρ.baseChangeAlong ι).SatisfiesStrictCasselmanCriterion

/-- A representation `ρ` of `GL m F` over a field `E` is **absolutely tempered** if it is
`ι`-tempered for every field embedding `ι : E →+* ℂ`. -/
def IsAbsolutelyTempered : Prop :=
  ∀ ι : E →+* ℂ, IsIotaTempered ι ρ

variable {ι ρ}

/-- Unfolding of `Representation.IsIotaTempered`. -/
theorem isIotaTempered_def : IsIotaTempered ι ρ ↔ (ρ.baseChangeAlong ι).IsTempered :=
  .rfl

/-- Unfolding of `Representation.SatisfiesIotaStrictCasselmanCriterion`. -/
theorem satisfiesIotaStrictCasselmanCriterion_def :
    SatisfiesIotaStrictCasselmanCriterion ι ρ ↔
      (ρ.baseChangeAlong ι).SatisfiesStrictCasselmanCriterion :=
  .rfl

/-- Unfolding of `Representation.IsAbsolutelyTempered`. -/
theorem isAbsolutelyTempered_def :
    IsAbsolutelyTempered ρ ↔ ∀ ι : E →+* ℂ, IsIotaTempered ι ρ :=
  .rfl

/-- A representation satisfying Casselman's strict criterion at `ι` is `ι`-tempered. -/
theorem SatisfiesIotaStrictCasselmanCriterion.isIotaTempered
    (h : SatisfiesIotaStrictCasselmanCriterion ι ρ) : IsIotaTempered ι ρ :=
  SatisfiesStrictCasselmanCriterion.isTempered h

/-- For a complex representation, temperedness is `ι`-temperedness for the identity embedding. -/
@[simp]
theorem isIotaTempered_id_iff [Module ℂ V] {ρ : Representation ℂ (GL m F) V} :
    IsIotaTempered (RingHom.id ℂ) ρ ↔ ρ.IsTempered := by
  rw [isIotaTempered_def, ← Algebra.algebraMap_self]
  exact ρ.baseChangeAlgebraMapEquiv.isTempered_iff.symm.trans ρ.baseChangeSelfEquiv.isTempered_iff

/-- **A character of `GL₁`** over `E` is `ι`-tempered exactly when it is smooth and its values have
absolute value `1` at `ι`. -/
theorem isIotaTempered_ofLinearCharacter_iff [Subsingleton m] {χ : GL m F →* Eˣ} :
    IsIotaTempered ι (ofLinearCharacter χ) ↔ IsSmoothCharacter χ ∧
      ∀ z, ‖ι (χ (GeneralLinearGroup.scalar m z))‖ = 1 := by
  let := ι.toAlgebra
  obtain ⟨e⟩ := nonempty_equiv_baseChange_ofLinearCharacter (A := ℂ) χ
  have hker : ((Units.map (algebraMap E ℂ : E →* ℂ)).comp χ).ker = χ.ker :=
    MonoidHom.ker_comp_of_injective _ _ (Units.map_injective (algebraMap E ℂ).injective)
  refine ((ofLinearCharacter χ).baseChangeAlgebraMapEquiv (B := ℂ)).isTempered_iff.symm.trans ?_
  rw [e.isTempered_iff, isTempered_ofLinearCharacter_iff, isSmoothCharacter_iff, hker,
    ← isSmoothCharacter_iff]
  -- The structure homomorphism of the `E`-algebra `ℂ` is `ι` by definition.
  simp [RingHom.algebraMap_toAlgebra]

section Criterion

variable [IsAlgClosed E]

/-- **The criterion for `ι`-temperedness.** Over an algebraically closed field `E`, a representation
`ρ` is `ι`-tempered exactly when it is admissible, it has a central character `ω` with
`|ι (ω z)| = 1`, and its exponents `χ` satisfy `|ι (χ a)| ^ 2 ≤ δ_P(a)` on the negative cones. -/
theorem isIotaTempered_iff : IsIotaTempered ι ρ ↔ IsAdmissible ρ ∧
    (∃ ω : Fˣ →* Eˣ, (∀ z v, ρ (GeneralLinearGroup.scalar m z) v = (ω z : E) • v) ∧
      ∀ z, ‖ι (ω z)‖ = 1) ∧
    ∀ ⦃r : ℕ⦄ (b : m → Fin r) (χ : (Fin r → Fˣ) →* Eˣ), IsBlockExponent ρ b χ →
      ∀ a ∈ blockNegativeCone F b, ‖ι (χ a)‖ ^ 2 ≤ blockScalarModulus F b a := by
  rw [isIotaTempered_def, isTempered_iff, isAdmissible_baseChangeAlong_iff,
    hasUnitaryCentralCharacter_baseChangeAlong_iff]
  refine and_congr_right' (and_congr_right' (forall₂_congr fun r b ↦ ?_))
  simp only [isBlockExponent_baseChangeAlong_iff]
  exact ⟨fun h χ hχ a ha ↦ h _ ⟨χ, rfl, hχ⟩ a ha, fun h _ ⟨χ, h', hχ⟩ a ha ↦ h' ▸ h χ hχ a ha⟩

/-- **Casselman's strict criterion at `ι`** in terms of the central character and the exponents of
`ρ` itself, over an algebraically closed field `E`. -/
theorem satisfiesIotaStrictCasselmanCriterion_iff : SatisfiesIotaStrictCasselmanCriterion ι ρ ↔
    IsAdmissible ρ ∧
    (∃ ω : Fˣ →* Eˣ, (∀ z v, ρ (GeneralLinearGroup.scalar m z) v = (ω z : E) • v) ∧
      ∀ z, ‖ι (ω z)‖ = 1) ∧
    ∀ ⦃r : ℕ⦄ (b : m → Fin r) (χ : (Fin r → Fˣ) →* Eˣ), IsBlockExponent ρ b χ →
      ∀ a ∈ blockNegativeCone F b, (∃ i j, normalizedAbsoluteValue F (a (b i) : F) ≠
        normalizedAbsoluteValue F (a (b j) : F)) →
          ‖ι (χ a)‖ ^ 2 < blockScalarModulus F b a := by
  rw [satisfiesIotaStrictCasselmanCriterion_def, satisfiesStrictCasselmanCriterion_iff,
    isAdmissible_baseChangeAlong_iff, hasUnitaryCentralCharacter_baseChangeAlong_iff]
  refine and_congr_right' (and_congr_right' (forall₂_congr fun r b ↦ ?_))
  simp only [isBlockExponent_baseChangeAlong_iff]
  exact ⟨fun h χ hχ a ha ↦ h _ ⟨χ, rfl, hχ⟩ a ha, fun h _ ⟨χ, h', hχ⟩ a ha ↦ h' ▸ h χ hχ a ha⟩

variable [CharZero E] {q : ℝ}

/-- **Independence of the embedding.** Let `ρ` be a representation over an algebraically closed
field `E`. If all values of the exponents of `ρ` are Weil `q`-numbers of integer weights, then `ρ`
is `ι`-tempered for one embedding exactly when it is for another. -/
theorem HasWeilExponents.isIotaTempered_iff (h : HasWeilExponents ρ q) (ι ι' : E →+* ℂ) :
    IsIotaTempered ι ρ ↔ IsIotaTempered ι' ρ := by
  rw [Representation.isIotaTempered_iff, Representation.isIotaTempered_iff,
    h.exists_norm_centralCharacter_eq_one_iff ι ι']
  refine and_congr_right' (and_congr_right' <| forall₄_congr fun r b χ hχ ↦ ?_)
  simp only [h.norm_apply_eq ι ι' hχ]

/-- **Independence of the embedding for Casselman's strict criterion**, for a representation with
Weil exponents over an algebraically closed field `E`. -/
theorem HasWeilExponents.satisfiesIotaStrictCasselmanCriterion_iff (h : HasWeilExponents ρ q)
    (ι ι' : E →+* ℂ) :
    SatisfiesIotaStrictCasselmanCriterion ι ρ ↔ SatisfiesIotaStrictCasselmanCriterion ι' ρ := by
  rw [Representation.satisfiesIotaStrictCasselmanCriterion_iff,
    Representation.satisfiesIotaStrictCasselmanCriterion_iff,
    h.exists_norm_centralCharacter_eq_one_iff ι ι']
  refine and_congr_right' (and_congr_right' <| forall₄_congr fun r b χ hχ ↦ ?_)
  simp only [h.norm_apply_eq ι ι' hχ]

/-- **Tempered at one embedding implies absolutely tempered**, for a representation with Weil
exponents over an algebraically closed field `E`. -/
theorem HasWeilExponents.isAbsolutelyTempered_iff (h : HasWeilExponents ρ q) (ι : E →+* ℂ) :
    IsAbsolutelyTempered ρ ↔ IsIotaTempered ι ρ :=
  ⟨fun hρ ↦ hρ ι, fun hι ι' ↦ (h.isIotaTempered_iff ι ι').1 hι⟩

end Criterion

end Representation
