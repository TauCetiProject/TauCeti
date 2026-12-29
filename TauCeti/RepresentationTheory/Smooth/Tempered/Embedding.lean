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
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.LinearAlgebra.Eigenspace.BaseChange
import TauCeti.RepresentationTheory.Smooth.BaseChange
import TauCeti.RepresentationTheory.Smooth.Character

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

* `Representation.HasIotaUnitaryCentralCharacter ι ρ`: scalar matrices act through a character with
  values of absolute value `1` at `ι`.
* `Representation.IsIotaTempered ι ρ`: `ℂ ⊗[E, ι] ρ` is tempered.
* `Representation.SatisfiesIotaStrictCasselmanCriterion ι ρ`: `ℂ ⊗[E, ι] ρ` satisfies Casselman's
  strict criterion.
* `Representation.IsAbsolutelyTempered ρ`: `ρ` is `ι`-tempered for every `ι`.
* `Representation.HasWeilExponents ρ q`: all values of the exponents of `ρ` are Weil `q`-numbers of
  integer weights.

## Main results

* `Representation.hasUnitaryCentralCharacter_baseChangeAlong_iff`: the central character of
  `ℂ ⊗[E, ι] ρ` is unitary exactly when that of `ρ` is `ι`-unitary.
* `Representation.IsIotaTempered.norm_sq_le`,
  `Representation.SatisfiesIotaStrictCasselmanCriterion.norm_sq_lt`: over every field `E`, the
  bounds hold for the exponents of `ρ` itself.
* `Representation.isIotaTempered_baseChangeAlong_iff`,
  `Representation.satisfiesIotaStrictCasselmanCriterion_baseChangeAlong_iff`: extending the field
  `E` along `φ` replaces the embedding `ι` by `ι ∘ φ`, so the criteria over an algebraically closed
  field apply after passing to an algebraic closure;
  `Representation.hasWeilExponents_baseChangeAlong_iff` is the corresponding statement for Weil
  exponents, over an algebraically closed field.
* `Representation.isIotaTempered_iff`, `Representation.satisfiesIotaStrictCasselmanCriterion_iff`:
  over an algebraically closed field, the criteria in terms of the central character and the
  exponents of `ρ` itself.
* `Representation.isIotaTempered_iff_forall_monotone`,
  `Representation.satisfiesIotaStrictCasselmanCriterion_iff_forall_monotone`,
  `Representation.hasWeilExponents_iff_forall_monotone`: standard parabolic subgroups suffice, for
  the first two over an algebraically closed field.
* `Representation.HasWeilExponents.isIotaTempered_iff`,
  `Representation.HasWeilExponents.satisfiesIotaStrictCasselmanCriterion_iff`: independence of the
  embedding for representations with Weil exponents over an algebraically closed field.
* `Representation.HasWeilExponents.isAbsolutelyTempered_iff`: such a representation is absolutely
  tempered as soon as it is `ι`-tempered for one `ι`.
* `Representation.isIotaTempered_iff_of_subsingleton`,
  `Representation.satisfiesIotaStrictCasselmanCriterion_iff_of_subsingleton`,
  `Representation.isIotaTempered_ofLinearCharacter_iff`,
  `Representation.satisfiesIotaStrictCasselmanCriterion_ofLinearCharacter_iff`: for `GL₁` only the
  central character matters.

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

section CentralCharacter

variable {E F V W m : Type*} [Field E] [CommRing F] [Fintype m] [DecidableEq m]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W] (ι : E →+* ℂ)
  (ρ : Representation E (GL m F) V)

/-- A representation of `GL m F` over a field `E` has an **`ι`-unitary central character** for a
field embedding `ι : E →+* ℂ` if the scalar matrices act through a character `ω` with
`|ι (ω z)| = 1` for all `z`. -/
def HasIotaUnitaryCentralCharacter : Prop :=
  ∃ ω : Fˣ →* Eˣ, (∀ z v, ρ (GeneralLinearGroup.scalar m z) v = (ω z : E) • v) ∧
    ∀ z, ‖ι (ω z)‖ = 1

/-- Unfolding of `Representation.HasIotaUnitaryCentralCharacter`. -/
theorem hasIotaUnitaryCentralCharacter_iff : HasIotaUnitaryCentralCharacter ι ρ ↔
    ∃ ω : Fˣ →* Eˣ, (∀ z v, ρ (GeneralLinearGroup.scalar m z) v = (ω z : E) • v) ∧
      ∀ z, ‖ι (ω z)‖ = 1 :=
  .rfl

variable {ι ρ}

/-- **The central character after an extension of scalars.** The central character of
`ℂ ⊗[E, ι] ρ` is unitary exactly when that of `ρ` is `ι`-unitary. -/
@[simp]
theorem hasUnitaryCentralCharacter_baseChangeAlong_iff :
    (ρ.baseChangeAlong ι).HasUnitaryCentralCharacter ↔ HasIotaUnitaryCentralCharacter ι ρ := by
  -- The structure homomorphism of the `E`-algebra `ℂ` is `ι` by definition.
  let := ι.toAlgebra
  have hι : algebraMap E ℂ = ι := RingHom.algebraMap_toAlgebra ι
  refine (ρ.baseChangeEquivBaseChangeAlongAlgebraMap
    (B := ℂ)).hasUnitaryCentralCharacter_iff.symm.trans ?_
  rw [hasUnitaryCentralCharacter_iff, hasIotaUnitaryCentralCharacter_iff]
  constructor
  · rintro ⟨ω, hω, hω1⟩
    cases subsingleton_or_nontrivial V with
    | inl _ => exact ⟨1, fun _ _ ↦ Subsingleton.elim _ _, by simp⟩
    | inr _ =>
      have hinj := Module.FaithfullyFlat.tensorProduct_mk_injective (A := E) (B := ℂ) V
      -- For `v₀ ≠ 0` the vector `1 ⊗ v₀` has the eigenvalue `ω z`, which therefore lies in `E`.
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
      obtain ⟨ω₀, rfl, -⟩ := (ω.existsUnique_comp_eq_iff_of_injective
          (Units.map (algebraMap E ℂ : E →* ℂ))
          (Units.map_injective (algebraMap E ℂ).injective)).2 fun z ↦ by
        have hz : Module.End.HasEigenvector ((ρ (GeneralLinearGroup.scalar m z)).baseChange ℂ)
            (ω z : ℂ) (1 ⊗ₜ v₀) :=
          Module.End.hasEigenvector_iff.2
            ⟨Module.End.mem_eigenspace_iff.2 (by rw [← baseChange_apply, hω]),
              (map_ne_zero_iff (TensorProduct.mk E ℂ V 1) hinj).2 hv₀⟩
        obtain ⟨c, hc, -⟩ := Module.End.hasEigenvector_baseChange_one_tmul_iff.1 hz
        exact (mem_range_iff_exists_units_map_eq (algebraMap E ℂ) (ω z)).1 ⟨c, hc⟩
      refine ⟨ω₀, fun z v ↦ hinj ?_, by simpa [hι] using hω1⟩
      simpa only [baseChange_apply, LinearMap.baseChange_tmul, MonoidHom.comp_apply, Units.coe_map,
        MonoidHom.coe_ofClass, algebraMap_smul, ← TensorProduct.tmul_smul,
        TensorProduct.mk_apply] using hω z (1 ⊗ₜ v)
  · rintro ⟨ω, hω, hω1⟩
    refine ⟨(Units.map (ι : E →* ℂ)).comp ω, fun z v ↦ ?_, by simpa using hω1⟩
    induction v using TensorProduct.inductionOn with
    | tmul c v =>
      rw [baseChange_apply, LinearMap.baseChange_tmul, hω, TensorProduct.tmul_smul,
        ← algebraMap_smul ℂ (ω z : E), hι]
      simp
    | add x y hx hy => rw [map_add, hx, hy, smul_add]

/-- For a complex representation, a central character is unitary at the identity embedding exactly
when it is unitary. -/
@[simp]
theorem hasIotaUnitaryCentralCharacter_id_iff [Module ℂ V] {ρ : Representation ℂ (GL m F) V} :
    HasIotaUnitaryCentralCharacter (RingHom.id ℂ) ρ ↔ ρ.HasUnitaryCentralCharacter := by
  simp only [hasIotaUnitaryCentralCharacter_iff, hasUnitaryCentralCharacter_iff, RingHom.id_apply]

/-- The central character after an extension of scalars along `φ : E →+* E'` is unitary at `ι`
exactly when the original one is unitary at `ι ∘ φ`. -/
@[simp]
theorem hasIotaUnitaryCentralCharacter_baseChangeAlong_iff {E' : Type*} [Field E'] {φ : E →+* E'}
    {ι : E' →+* ℂ} : HasIotaUnitaryCentralCharacter ι (ρ.baseChangeAlong φ) ↔
      HasIotaUnitaryCentralCharacter (ι.comp φ) ρ := by
  rw [← hasUnitaryCentralCharacter_baseChangeAlong_iff,
    ← hasUnitaryCentralCharacter_baseChangeAlong_iff,
    (ρ.baseChangeAlongCompEquiv φ ι).hasUnitaryCentralCharacter_iff]

/-- Equivalent representations have `ι`-unitary central characters together. -/
theorem Equiv.hasIotaUnitaryCentralCharacter_iff {σ : Representation E (GL m F) W}
    (e : ρ.Equiv σ) :
    HasIotaUnitaryCentralCharacter ι ρ ↔ HasIotaUnitaryCentralCharacter ι σ := by
  simp only [← hasUnitaryCentralCharacter_baseChangeAlong_iff,
    (e.baseChangeAlong ι).hasUnitaryCentralCharacter_iff]

/-- The line of a character `χ` of `GL m F` has an `ι`-unitary central character exactly when `χ`
has absolute value `1` at `ι` on the scalar matrices. -/
@[simp]
theorem hasIotaUnitaryCentralCharacter_ofLinearCharacter_iff {χ : GL m F →* Eˣ} :
    HasIotaUnitaryCentralCharacter ι (ofLinearCharacter χ) ↔
      ∀ z, ‖ι (χ (GeneralLinearGroup.scalar m z))‖ = 1 :=
  ⟨fun ⟨ω, hω, hω1⟩ z ↦ by simpa [hω1] using congrArg (fun x : E ↦ ‖ι x‖) (hω z 1),
    fun h ↦ ⟨χ.comp (GeneralLinearGroup.scalar m), by simp, h⟩⟩

end CentralCharacter

section Weil

variable {E F V W m : Type*} [Field E] [CharZero E] [CommRing F] [Fintype m] [DecidableEq m]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W] (ρ : Representation E (GL m F) V)
  (q : ℝ)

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

/-- Equivalent representations have Weil exponents together. -/
theorem Equiv.hasWeilExponents_iff {σ : Representation E (GL m F) W} (e : ρ.Equiv σ) :
    HasWeilExponents ρ q ↔ HasWeilExponents σ q := by
  simp only [hasWeilExponents_def, e.isBlockExponent_iff]

/-- **Standard parabolic subgroups suffice**: for a partial order on the indices, the Weil condition
on the exponents can be checked on the monotone rankings. -/
theorem hasWeilExponents_iff_forall_monotone [PartialOrder m] : HasWeilExponents ρ q ↔
    ∀ ⦃r : ℕ⦄ (b : m → Fin r), Monotone b → ∀ χ : (Fin r → Fˣ) →* Eˣ, IsBlockExponent ρ b χ →
      ∀ a, ∃ n : ℤ, IsWeilNumber q n (χ a : E) :=
  (hasWeilExponents_def ρ q).trans <| forall_congr' fun _ ↦
    forall_isBlockExponent_iff_forall_monotone fun _ _ _ ↦ id

/-- If a representation has Weil exponents after an extension of the coefficient field, then it has
Weil exponents. -/
theorem HasWeilExponents.of_baseChangeAlong {E' : Type*} [Field E'] [CharZero E'] {φ : E →+* E'}
    (h : HasWeilExponents (ρ.baseChangeAlong φ) q) : HasWeilExponents ρ q := fun _ b _ hχ a ↦
  (h b _ (isBlockExponent_baseChangeAlong_comp_iff.2 hχ) a).imp fun _ ↦
    (isWeilNumber_map_iff φ).1

/-- **Weil exponents after an extension of the coefficient field**: for a representation over an
algebraically closed field, they are Weil numbers exactly when they were before. -/
@[simp]
theorem hasWeilExponents_baseChangeAlong_iff [IsAlgClosed E] {E' : Type*} [Field E'] [CharZero E']
    {φ : E →+* E'} : HasWeilExponents (ρ.baseChangeAlong φ) q ↔ HasWeilExponents ρ q := by
  simp only [hasWeilExponents_def, forall_isBlockExponent_baseChangeAlong_iff,
    MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_ofClass, isWeilNumber_map_iff]

/-- The values of Weil exponents have the same absolute value at any two embeddings. -/
theorem HasWeilExponents.norm_apply_eq (h : HasWeilExponents ρ q) (ι ι' : E →+* ℂ) {r : ℕ}
    {b : m → Fin r} {χ : (Fin r → Fˣ) →* Eˣ} (hχ : IsBlockExponent ρ b χ) (a : Fin r → Fˣ) :
    ‖ι (χ a)‖ = ‖ι' (χ a)‖ := by
  obtain ⟨n, hn⟩ := h b χ hχ a
  rw [hn.norm_apply_eq, hn.norm_apply_eq]

/-- For a representation with Weil exponents, the central character is unitary at one embedding
exactly when it is unitary at another. -/
theorem HasWeilExponents.hasIotaUnitaryCentralCharacter_iff (h : HasWeilExponents ρ q)
    (ι ι' : E →+* ℂ) :
    HasIotaUnitaryCentralCharacter ι ρ ↔ HasIotaUnitaryCentralCharacter ι' ρ := by
  cases subsingleton_or_nontrivial V with
  | inl _ =>
    have hι (ι : E →+* ℂ) : HasIotaUnitaryCentralCharacter ι ρ :=
      ⟨1, fun _ _ ↦ Subsingleton.elim _ _, by simp⟩
    exact iff_of_true (hι ι) (hι ι')
  | inr _ =>
    refine exists_congr fun ω ↦ and_congr_right fun hω ↦ forall_congr' fun z ↦ ?_
    -- The central character is the exponent along a constant ranking.
    have hz := h.norm_apply_eq ι ι' (isBlockExponent_const hω (0 : Fin 1)) fun _ ↦ z
    rw [MonoidHom.comp_apply, Pi.evalMonoidHom_apply] at hz
    rw [hz]

end Weil

variable {E F V W m : Type*} [Field E] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype m] [DecidableEq m] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] (ι : E →+* ℂ) (ρ : Representation E (GL m F) V)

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

/-- Equivalent representations are `ι`-tempered together. -/
theorem Equiv.isIotaTempered_iff {σ : Representation E (GL m F) W} (e : ρ.Equiv σ) :
    IsIotaTempered ι ρ ↔ IsIotaTempered ι σ :=
  (e.baseChangeAlong ι).isTempered_iff

/-- Equivalent representations satisfy Casselman's strict criterion at `ι` together. -/
theorem Equiv.satisfiesIotaStrictCasselmanCriterion_iff {σ : Representation E (GL m F) W}
    (e : ρ.Equiv σ) :
    SatisfiesIotaStrictCasselmanCriterion ι ρ ↔ SatisfiesIotaStrictCasselmanCriterion ι σ :=
  (e.baseChangeAlong ι).satisfiesStrictCasselmanCriterion_iff

/-- Equivalent representations are absolutely tempered together. -/
theorem Equiv.isAbsolutelyTempered_iff {σ : Representation E (GL m F) W} (e : ρ.Equiv σ) :
    IsAbsolutelyTempered ρ ↔ IsAbsolutelyTempered σ :=
  forall_congr' fun _ ↦ e.isIotaTempered_iff

/-- A representation satisfying Casselman's strict criterion at `ι` is `ι`-tempered. -/
theorem SatisfiesIotaStrictCasselmanCriterion.isIotaTempered
    (h : SatisfiesIotaStrictCasselmanCriterion ι ρ) : IsIotaTempered ι ρ :=
  SatisfiesStrictCasselmanCriterion.isTempered h

/-- **Temperedness after an extension of the coefficient field**: `ρ.baseChangeAlong φ` is
`ι`-tempered exactly when `ρ` is tempered at `ι ∘ φ`. -/
@[simp]
theorem isIotaTempered_baseChangeAlong_iff {E' : Type*} [Field E'] {φ : E →+* E'} {ι : E' →+* ℂ} :
    IsIotaTempered ι (ρ.baseChangeAlong φ) ↔ IsIotaTempered (ι.comp φ) ρ :=
  (ρ.baseChangeAlongCompEquiv φ ι).isTempered_iff

/-- **Casselman's strict criterion after an extension of the coefficient field**:
`ρ.baseChangeAlong φ` satisfies it at `ι` exactly when `ρ` satisfies it at `ι ∘ φ`. -/
@[simp]
theorem satisfiesIotaStrictCasselmanCriterion_baseChangeAlong_iff {E' : Type*} [Field E']
    {φ : E →+* E'} {ι : E' →+* ℂ} :
    SatisfiesIotaStrictCasselmanCriterion ι (ρ.baseChangeAlong φ) ↔
      SatisfiesIotaStrictCasselmanCriterion (ι.comp φ) ρ :=
  (ρ.baseChangeAlongCompEquiv φ ι).satisfiesStrictCasselmanCriterion_iff

/-- Absolute temperedness is preserved by an extension of the coefficient field. -/
theorem IsAbsolutelyTempered.baseChangeAlong {E' : Type*} [Field E'] (h : IsAbsolutelyTempered ρ)
    (φ : E →+* E') : IsAbsolutelyTempered (ρ.baseChangeAlong φ) :=
  fun ι ↦ isIotaTempered_baseChangeAlong_iff.2 (h (ι.comp φ))

/-- An `ι`-tempered representation is admissible. -/
theorem IsIotaTempered.isAdmissible (h : IsIotaTempered ι ρ) : IsAdmissible ρ :=
  (isAdmissible_baseChangeAlong_iff ι ρ).1 (isIotaTempered_def.1 h).toIsAdmissible

/-- An `ι`-tempered representation has an `ι`-unitary central character. -/
theorem IsIotaTempered.hasIotaUnitaryCentralCharacter (h : IsIotaTempered ι ρ) :
    HasIotaUnitaryCentralCharacter ι ρ :=
  hasUnitaryCentralCharacter_baseChangeAlong_iff.1
    (isIotaTempered_def.1 h).hasUnitaryCentralCharacter

/-- The exponents `χ` of an `ι`-tempered representation satisfy `|ι (χ a)| ^ 2 ≤ δ_P(a)` on the
negative cones. If `E` is not algebraically closed, this can be weaker than `ι`-temperedness, as
`ℂ ⊗[E, ι] ρ` can have further exponents. -/
theorem IsIotaTempered.norm_sq_le (h : IsIotaTempered ι ρ) {r : ℕ} {b : m → Fin r}
    {χ : (Fin r → Fˣ) →* Eˣ} (hχ : IsBlockExponent ρ b χ) {a : Fin r → Fˣ}
    (ha : a ∈ blockNegativeCone F b) : ‖ι (χ a)‖ ^ 2 ≤ blockScalarModulus F b a :=
  (isIotaTempered_def.1 h).norm_sq_le b _ (isBlockExponent_baseChangeAlong_comp_iff.2 hχ) a ha

/-- The exponents `χ` of a representation satisfying Casselman's strict criterion at `ι` satisfy
`|ι (χ a)| ^ 2 < δ_P(a)` on the negative cones, away from the elements which are compact modulo the
centre. -/
theorem SatisfiesIotaStrictCasselmanCriterion.norm_sq_lt
    (h : SatisfiesIotaStrictCasselmanCriterion ι ρ) {r : ℕ} {b : m → Fin r}
    {χ : (Fin r → Fˣ) →* Eˣ} (hχ : IsBlockExponent ρ b χ) {a : Fin r → Fˣ}
    (ha : a ∈ blockNegativeCone F b) (ha' : a ∉ blockCompactModCenter F b) :
    ‖ι (χ a)‖ ^ 2 < blockScalarModulus F b a :=
  (satisfiesIotaStrictCasselmanCriterion_def.1 h).norm_sq_lt b _
    (isBlockExponent_baseChangeAlong_comp_iff.2 hχ) a ha ha'

/-- For a complex representation, temperedness is `ι`-temperedness for the identity embedding. -/
@[simp]
theorem isIotaTempered_id_iff [Module ℂ V] {ρ : Representation ℂ (GL m F) V} :
    IsIotaTempered (RingHom.id ℂ) ρ ↔ ρ.IsTempered := by
  rw [isIotaTempered_def, ← Algebra.algebraMap_self]
  exact ρ.baseChangeEquivBaseChangeAlongAlgebraMap.isTempered_iff.symm.trans
    ρ.baseChangeSelfEquiv.isTempered_iff

/-- For a complex representation, Casselman's strict criterion is the criterion at the identity
embedding. -/
@[simp]
theorem satisfiesIotaStrictCasselmanCriterion_id_iff [Module ℂ V]
    {ρ : Representation ℂ (GL m F) V} :
    SatisfiesIotaStrictCasselmanCriterion (RingHom.id ℂ) ρ ↔
      ρ.SatisfiesStrictCasselmanCriterion := by
  rw [satisfiesIotaStrictCasselmanCriterion_def, ← Algebra.algebraMap_self]
  exact ρ.baseChangeEquivBaseChangeAlongAlgebraMap.satisfiesStrictCasselmanCriterion_iff.symm.trans
    ρ.baseChangeSelfEquiv.satisfiesStrictCasselmanCriterion_iff

/-- **A representation of `GL₁`** over `E` is `ι`-tempered exactly when it is admissible with
`ι`-unitary central character. -/
theorem isIotaTempered_iff_of_subsingleton [Subsingleton m] :
    IsIotaTempered ι ρ ↔ IsAdmissible ρ ∧ HasIotaUnitaryCentralCharacter ι ρ := by
  rw [isIotaTempered_def, isTempered_iff_of_subsingleton, isAdmissible_baseChangeAlong_iff,
    hasUnitaryCentralCharacter_baseChangeAlong_iff]

/-- **A representation of `GL₁`** over `E` satisfies Casselman's strict criterion at `ι` exactly
when it is admissible with `ι`-unitary central character. -/
theorem satisfiesIotaStrictCasselmanCriterion_iff_of_subsingleton [Subsingleton m] :
    SatisfiesIotaStrictCasselmanCriterion ι ρ ↔
      IsAdmissible ρ ∧ HasIotaUnitaryCentralCharacter ι ρ := by
  rw [satisfiesIotaStrictCasselmanCriterion_def,
    satisfiesStrictCasselmanCriterion_iff_of_subsingleton, isAdmissible_baseChangeAlong_iff,
    hasUnitaryCentralCharacter_baseChangeAlong_iff]

/-- **A character of `GL₁`** over `E` is `ι`-tempered exactly when it is smooth and its values have
absolute value `1` at `ι`. -/
@[simp]
theorem isIotaTempered_ofLinearCharacter_iff [Subsingleton m] {χ : GL m F →* Eˣ} :
    IsIotaTempered ι (ofLinearCharacter χ) ↔ IsSmoothCharacter χ ∧
      ∀ z, ‖ι (χ (GeneralLinearGroup.scalar m z))‖ = 1 := by
  rw [isIotaTempered_iff_of_subsingleton,
    hasIotaUnitaryCentralCharacter_ofLinearCharacter_iff, ← isSmooth_ofLinearCharacter_iff]
  exact and_congr_left' ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-- **A character of `GL₁`** over `E` satisfies Casselman's strict criterion at `ι` exactly when it
is smooth and its values have absolute value `1` at `ι`. -/
@[simp]
theorem satisfiesIotaStrictCasselmanCriterion_ofLinearCharacter_iff [Subsingleton m]
    {χ : GL m F →* Eˣ} :
    SatisfiesIotaStrictCasselmanCriterion ι (ofLinearCharacter χ) ↔ IsSmoothCharacter χ ∧
      ∀ z, ‖ι (χ (GeneralLinearGroup.scalar m z))‖ = 1 := by
  rw [satisfiesIotaStrictCasselmanCriterion_iff_of_subsingleton,
    ← isIotaTempered_iff_of_subsingleton, isIotaTempered_ofLinearCharacter_iff]

section Criterion

variable [IsAlgClosed E]

/-- **The criterion for `ι`-temperedness.** Over an algebraically closed field `E`, a representation
`ρ` is `ι`-tempered exactly when it is admissible, its central character is `ι`-unitary, and
its exponents `χ` satisfy `|ι (χ a)| ^ 2 ≤ δ_P(a)` on the negative cones. -/
theorem isIotaTempered_iff : IsIotaTempered ι ρ ↔ IsAdmissible ρ ∧
    HasIotaUnitaryCentralCharacter ι ρ ∧
    ∀ ⦃r : ℕ⦄ (b : m → Fin r) (χ : (Fin r → Fˣ) →* Eˣ), IsBlockExponent ρ b χ →
      ∀ a ∈ blockNegativeCone F b, ‖ι (χ a)‖ ^ 2 ≤ blockScalarModulus F b a := by
  simp only [isIotaTempered_def, isTempered_iff, isAdmissible_baseChangeAlong_iff,
    hasUnitaryCentralCharacter_baseChangeAlong_iff, forall_isBlockExponent_baseChangeAlong_iff,
    MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_ofClass]

/-- **Casselman's strict criterion at `ι`** in terms of the central character and the exponents of
`ρ` itself, over an algebraically closed field `E`. -/
theorem satisfiesIotaStrictCasselmanCriterion_iff : SatisfiesIotaStrictCasselmanCriterion ι ρ ↔
    IsAdmissible ρ ∧
    HasIotaUnitaryCentralCharacter ι ρ ∧
    ∀ ⦃r : ℕ⦄ (b : m → Fin r) (χ : (Fin r → Fˣ) →* Eˣ), IsBlockExponent ρ b χ →
      ∀ a ∈ blockNegativeCone F b, a ∉ blockCompactModCenter F b →
        ‖ι (χ a)‖ ^ 2 < blockScalarModulus F b a := by
  simp only [satisfiesIotaStrictCasselmanCriterion_def, satisfiesStrictCasselmanCriterion_iff,
    isAdmissible_baseChangeAlong_iff, hasUnitaryCentralCharacter_baseChangeAlong_iff,
    forall_isBlockExponent_baseChangeAlong_iff, MonoidHom.comp_apply, Units.coe_map,
    MonoidHom.coe_ofClass]

/-- **Standard parabolic subgroups suffice**: for a partial order on the indices, the criterion for
`ι`-temperedness over an algebraically closed field `E` can be checked on the monotone rankings. -/
theorem isIotaTempered_iff_forall_monotone [PartialOrder m] : IsIotaTempered ι ρ ↔
    IsAdmissible ρ ∧
    HasIotaUnitaryCentralCharacter ι ρ ∧
    ∀ ⦃r : ℕ⦄ (b : m → Fin r), Monotone b → ∀ χ : (Fin r → Fˣ) →* Eˣ, IsBlockExponent ρ b χ →
      ∀ a ∈ blockNegativeCone F b, ‖ι (χ a)‖ ^ 2 ≤ blockScalarModulus F b a :=
  isIotaTempered_iff.trans <| and_congr_right' <| and_congr_right' <| forall_congr' fun _ ↦
    forall_isBlockExponent_iff_forall_monotone fun e b χ ↦ by simp

/-- **Standard parabolic subgroups suffice for Casselman's strict criterion at `ι`**, over an
algebraically closed field `E` and for a partial order on the indices. -/
theorem satisfiesIotaStrictCasselmanCriterion_iff_forall_monotone [PartialOrder m] :
    SatisfiesIotaStrictCasselmanCriterion ι ρ ↔ IsAdmissible ρ ∧
    HasIotaUnitaryCentralCharacter ι ρ ∧
    ∀ ⦃r : ℕ⦄ (b : m → Fin r), Monotone b → ∀ χ : (Fin r → Fˣ) →* Eˣ, IsBlockExponent ρ b χ →
      ∀ a ∈ blockNegativeCone F b, a ∉ blockCompactModCenter F b →
        ‖ι (χ a)‖ ^ 2 < blockScalarModulus F b a :=
  satisfiesIotaStrictCasselmanCriterion_iff.trans <| and_congr_right' <| and_congr_right' <|
    forall_congr' fun _ ↦ forall_isBlockExponent_iff_forall_monotone
      fun e b χ ↦ by simp only [blockNegativeCone_comp_symm, blockCompactModCenter_comp_symm,
        blockScalarModulus_comp_symm, imp_self]

variable [CharZero E] {q : ℝ}

/-- **Independence of the embedding.** Let `ρ` be a representation over an algebraically closed
field `E`. If all values of the exponents of `ρ` are Weil `q`-numbers of integer weights, then `ρ`
is `ι`-tempered for one embedding exactly when it is for another. -/
theorem HasWeilExponents.isIotaTempered_iff (h : HasWeilExponents ρ q) (ι ι' : E →+* ℂ) :
    IsIotaTempered ι ρ ↔ IsIotaTempered ι' ρ := by
  grind [Representation.isIotaTempered_iff, h.hasIotaUnitaryCentralCharacter_iff ι ι',
    HasWeilExponents.norm_apply_eq]

/-- **Independence of the embedding for Casselman's strict criterion**, for a representation with
Weil exponents over an algebraically closed field `E`. -/
theorem HasWeilExponents.satisfiesIotaStrictCasselmanCriterion_iff (h : HasWeilExponents ρ q)
    (ι ι' : E →+* ℂ) :
    SatisfiesIotaStrictCasselmanCriterion ι ρ ↔ SatisfiesIotaStrictCasselmanCriterion ι' ρ := by
  grind [Representation.satisfiesIotaStrictCasselmanCriterion_iff,
    h.hasIotaUnitaryCentralCharacter_iff ι ι', HasWeilExponents.norm_apply_eq]

/-- **Tempered at one embedding implies absolutely tempered**, for a representation with Weil
exponents over an algebraically closed field `E`. -/
theorem HasWeilExponents.isAbsolutelyTempered_iff (h : HasWeilExponents ρ q) (ι : E →+* ℂ) :
    IsAbsolutelyTempered ρ ↔ IsIotaTempered ι ρ :=
  ⟨fun hρ ↦ hρ ι, fun hι ι' ↦ (h.isIotaTempered_iff ι ι').1 hι⟩

end Criterion

end Representation
