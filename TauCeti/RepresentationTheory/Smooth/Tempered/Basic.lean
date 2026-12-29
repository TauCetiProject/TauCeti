/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.BlockScalarModulus
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Jacquet.BlockExponent
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.RepresentationTheory.Smooth.Character
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Tempered representations of `GL_n` over a local field

Let `F` be a nonarchimedean local field. This file defines temperedness of a complex representation
`ρ` of `GL m F` by Casselman's criterion on exponents. A ranking `b : m → Fin r` of the indices
defines a parabolic subgroup `P = M N`, and the split central torus of `M` consists of the
block-scalar matrices with entry `a (b i)` in row `i`, for families of units `a`. Let `δ_P(a)` be
the factor by which conjugation by `a` scales Haar measure on `N` (`TauCeti.blockScalarModulus`).
The *negative cone* (`TauCeti.blockNegativeCone`) consists of the families `a` whose roots
`a (b i) / a (b j)`, for `b i < b j`, have absolute value at most `1`.
Then `ρ` is *tempered* when it is admissible, its central character is unitary and

`|χ a| ≤ δ_P(a) ^ (1/2)` for every exponent `χ` of `ρ` along `b` and every `a` in the negative cone.

The exponents `χ` are those of the unnormalised Jacquet module `V_N`, so `χ a / δ_P(a) ^ (1/2)` is
the value of an exponent of the normalised Jacquet module, and the condition says that normalised
exponents are bounded by `1`. The inequality is stated for the squares, which avoids the choice of a
square root of the modulus character.

With a strict inequality away from the elements which are compact modulo the centre, one obtains
Casselman's criterion for square-integrability modulo the centre. This file defines the strict
condition and proves that it implies temperedness; matrix coefficients are not considered.

All rankings are allowed, so `P` runs over the parabolic subgroups containing the diagonal torus. It
suffices to consider the monotone rankings, which give the standard parabolic subgroups
(`Representation.isTempered_iff_forall_monotone`). For the constant ranking `P` is the whole group,
and the condition is a consequence of the unitarity of the central character.

## Main definitions

* `Representation.HasIotaUnitaryCentralCharacter ι ρ`: for a representation over a field `E` with an
  embedding `ι : E →+* ℂ`, scalar matrices act through a character with values of absolute value `1`
  at `ι`. For `E = ℂ` and `ι = RingHom.id ℂ` the central character is unitary.
* `Representation.IsTempered ρ`: temperedness.
* `Representation.SatisfiesStrictCasselmanCriterion ρ`: Casselman's strict criterion.

## Main results

* `Representation.HasIotaUnitaryCentralCharacter.norm_exponent_eq_one`: the exponents of a smooth
  representation with `ι`-unitary central character have absolute value `1` at `ι` on the elements
  which are compact modulo the centre.
* `Representation.SatisfiesStrictCasselmanCriterion.isTempered`: the strict criterion implies
  temperedness.
* `Representation.isTempered_iff_forall_monotone`,
  `Representation.satisfiesStrictCasselmanCriterion_iff_forall_monotone`: standard parabolic
  subgroups suffice.
* `Representation.isTempered_iff_of_subsingleton`,
  `Representation.satisfiesStrictCasselmanCriterion_iff_of_subsingleton`,
  `Representation.isTempered_ofLinearCharacter_iff`,
  `Representation.satisfiesStrictCasselmanCriterion_ofLinearCharacter_iff`: for `GL₁` only the
  central character matters.
* `Representation.not_isTempered_of_isTrivial`: a nonzero trivial representation of `GL_n` is not
  tempered if `n ≥ 2`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.4, in particular Theorem 4.4.6.
* T. Konno, *A note on the Langlands classification and irreducibility of induced representations of
  `p`-adic groups*, Kyushu J. Math. 57 (2003), §2, for temperedness in terms of exponents.
-/

public section

open Matrix

namespace Representation

section CentralCharacter

variable {E F V W m : Type*} [Field E] [CommRing F] [Fintype m] [DecidableEq m]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W] (ι : E →+* ℂ)
  (ρ : Representation E (GL m F) V)

/-- A representation of `GL m F` over a field `E` has an **`ι`-unitary central character** for a
field embedding `ι : E →+* ℂ` if the scalar matrices act through a character `ω` with
`|ι (ω z)| = 1` for all `z`. For a complex representation and `ι = RingHom.id ℂ` this says that the
central character is unitary. -/
def HasIotaUnitaryCentralCharacter : Prop :=
  ∃ ω : Fˣ →* Eˣ, (∀ z v, ρ (GeneralLinearGroup.scalar m z) v = (ω z : E) • v) ∧
    ∀ z, ‖ι (ω z)‖ = 1

/-- Unfolding of `Representation.HasIotaUnitaryCentralCharacter`. -/
theorem hasIotaUnitaryCentralCharacter_iff : HasIotaUnitaryCentralCharacter ι ρ ↔
    ∃ ω : Fˣ →* Eˣ, (∀ z v, ρ (GeneralLinearGroup.scalar m z) v = (ω z : E) • v) ∧
      ∀ z, ‖ι (ω z)‖ = 1 :=
  .rfl

variable {ι ρ}

/-- Equivalent representations have `ι`-unitary central characters together. -/
theorem Equiv.hasIotaUnitaryCentralCharacter_iff {σ : Representation E (GL m F) W}
    (e : ρ.Equiv σ) :
    HasIotaUnitaryCentralCharacter ι ρ ↔ HasIotaUnitaryCentralCharacter ι σ := by
  refine exists_congr fun ω ↦ and_congr_left' (forall_congr' fun z ↦ ?_)
  refine (e.toLinearEquiv.surjective.forall.trans (forall_congr' fun v ↦ ?_)).symm
  have h : e.toLinearEquiv (ρ (GeneralLinearGroup.scalar m z) v) =
      σ (GeneralLinearGroup.scalar m z) (e.toLinearEquiv v) :=
    IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap _ v
  rw [← map_smul, ← h, e.toLinearEquiv.injective.eq_iff]

/-- The line of a character `χ` of `GL m F` has an `ι`-unitary central character exactly when `χ`
has absolute value `1` at `ι` on the scalar matrices. -/
@[simp]
theorem hasIotaUnitaryCentralCharacter_ofLinearCharacter_iff {χ : GL m F →* Eˣ} :
    HasIotaUnitaryCentralCharacter ι (ofLinearCharacter χ) ↔
      ∀ z, ‖ι (χ (GeneralLinearGroup.scalar m z))‖ = 1 :=
  ⟨fun ⟨ω, hω, hω1⟩ z ↦ by simpa [hω1] using congrArg (fun x : E ↦ ‖ι x‖) (hω z 1),
    fun h ↦ ⟨χ.comp (GeneralLinearGroup.scalar m), by simp, h⟩⟩

end CentralCharacter

end Representation

variable {F V W m α : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype m] [DecidableEq m] [LinearOrder α]

namespace Representation

open TauCeti

/-- **Exponents are unitary on the elements which are compact modulo the centre.** Let `χ` be an
exponent of a smooth representation with `ι`-unitary central character. If `a` is compact modulo the
centre, then `|ι (χ a)| = 1`. -/
theorem HasIotaUnitaryCentralCharacter.norm_exponent_eq_one {E : Type*} [Field E]
    [AddCommGroup V] [Module E V] {ι : E →+* ℂ} {ρ : Representation E (GL m F) V} [IsSmooth ρ]
    (hρ : HasIotaUnitaryCentralCharacter ι ρ) {b : m → α} {χ : (α → Fˣ) →* Eˣ}
    (hχ : IsBlockExponent ρ b χ) {a : α → Fˣ}
    (ha : a ∈ blockCompactModCenter F b) : ‖ι (χ a)‖ = 1 := by
  rw [mem_blockCompactModCenter_iff] at ha
  obtain ⟨ω, hω, hω1⟩ := hρ
  cases isEmpty_or_nonempty m with
  | inl _ => rw [hχ.apply_congr (v := 1) isEmptyElim, map_one, Units.val_one, map_one, norm_one]
  | inr h =>
    obtain ⟨i₀⟩ := h
    -- Up to the scalar `a (b i₀)`, the family `a` consists of units of the ring of integers.
    let c := a (b i₀)
    let u : α → Fˣ := fun x ↦ if x ∈ Set.range b then c⁻¹ * a x else 1
    have hau : χ a = χ (fun _ ↦ c) * χ u := by
      rw [← map_mul]
      exact hχ.apply_congr fun i ↦ by simp [u]
    let U : Subgroup (α → Fˣ) := Subgroup.pi Set.univ fun _ ↦ unitFiltration F 0
    have huU : u ∈ U := by
      refine (Subgroup.mem_pi _).2 fun x _ ↦ (mem_unitFiltration_zero _).2 ?_
      by_cases hx : x ∈ Set.range b
      · obtain ⟨i, rfl⟩ := hx
        rw [← normalizedAbsoluteValue_eq_one_iff]
        have hc : normalizedAbsoluteValue F (c : F) ≠ 0 :=
          (normalizedAbsoluteValue F).ne_zero c.ne_zero
        simp only [u, Set.mem_range_self, ite_true, Units.val_mul, map_mul, ha i i₀,
          Units.val_inv_eq_inv_val, map_inv₀]
        exact inv_mul_cancel₀ hc
      · simp only [u, ite_eq_right hx, Units.val_one, map_one]
    have hU : IsCompact (U : Set (α → Fˣ)) := by
      rw [Subgroup.coe_pi]
      exact isCompact_univ_pi fun _ ↦ isCompact_unitFiltration 0
    have : CompactSpace U := isCompact_iff_compactSpace.1 hU
    let ψ : (α → Fˣ) →* ℂˣ := (Units.map (ι : E →* ℂ)).comp χ
    have hψ : Continuous ψ := (isSmoothCharacter_iff_isLocallyConstant.1
      (hχ.isSmoothCharacter.unitsMap (ι : E →* ℂ))).continuous
    have hu1 : ‖ι (χ u)‖ = 1 := by
      simpa [ψ] using ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace
        (⟨ψ.comp U.subtype, hψ.comp continuous_subtypeVal⟩ : U →ₜ* ℂˣ) ⟨u, huU⟩
    rw [hau, Units.val_mul, map_mul, norm_mul, hu1, hχ.apply_const (hω c), hω1, mul_one]

variable [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (GL m F) V)

/-- A complex representation of `GL m F` is **tempered** if it is admissible, its central character
is unitary, and every exponent `χ` along every ranking `b` satisfies `|χ a| ≤ δ_P(a) ^ (1/2)` on the
negative cone, where `δ_P` is the modulus character of the block upper triangular subgroup `P` of
`b`. The bound is stated for the squares; `Representation.IsTempered.norm_div_sqrt_le_one` is the
form for normalised exponents. This is Casselman's criterion, taken as the definition. -/
@[mk_iff]
structure IsTempered : Prop extends IsAdmissible ρ where
  /-- The central character is unitary. -/
  hasIotaUnitaryCentralCharacter : HasIotaUnitaryCentralCharacter (RingHom.id ℂ) ρ
  /-- The squares of the absolute values of the exponents are at most the modulus on the negative
  cone. -/
  norm_sq_le ⦃r : ℕ⦄ (b : m → Fin r) (χ : (Fin r → Fˣ) →* ℂˣ) (hχ : IsBlockExponent ρ b χ)
    (a : Fin r → Fˣ) (ha : a ∈ blockNegativeCone F b) :
    ‖(χ a : ℂ)‖ ^ 2 ≤ blockScalarModulus F b a

/-- A complex representation of `GL m F` **satisfies Casselman's strict criterion** if it is
admissible, its central character is unitary, and every exponent `χ` along every ranking `b`
satisfies `|χ a| < δ_P(a) ^ (1/2)` at every point of the negative cone, walls included, except those
which are compact modulo the centre (`TauCeti.blockCompactModCenter`). Casselman proved that this
characterises the admissible representations with unitary central character whose matrix
coefficients are square-integrable modulo the centre. That theorem is not used here, and this
file makes no statement about matrix coefficients. -/
@[mk_iff]
structure SatisfiesStrictCasselmanCriterion : Prop extends IsAdmissible ρ where
  /-- The central character is unitary. -/
  hasIotaUnitaryCentralCharacter : HasIotaUnitaryCentralCharacter (RingHom.id ℂ) ρ
  /-- The squares of the absolute values of the exponents are less than the modulus on the negative
  cone, away from the elements which are compact modulo the centre. -/
  norm_sq_lt ⦃r : ℕ⦄ (b : m → Fin r) (χ : (Fin r → Fˣ) →* ℂˣ) (hχ : IsBlockExponent ρ b χ)
    (a : Fin r → Fˣ) (ha : a ∈ blockNegativeCone F b)
    (ha' : a ∉ blockCompactModCenter F b) :
    ‖(χ a : ℂ)‖ ^ 2 < blockScalarModulus F b a

variable {ρ}

/-- Equivalent representations are tempered together. -/
theorem Equiv.isTempered_iff {σ : Representation ℂ (GL m F) W} (e : ρ.Equiv σ) :
    ρ.IsTempered ↔ σ.IsTempered := by
  simp only [Representation.isTempered_iff, e.isAdmissible_iff,
    e.hasIotaUnitaryCentralCharacter_iff, e.isBlockExponent_iff]

/-- Equivalent representations satisfy Casselman's strict criterion together. -/
theorem Equiv.satisfiesStrictCasselmanCriterion_iff {σ : Representation ℂ (GL m F) W}
    (e : ρ.Equiv σ) :
    ρ.SatisfiesStrictCasselmanCriterion ↔ σ.SatisfiesStrictCasselmanCriterion := by
  simp only [Representation.satisfiesStrictCasselmanCriterion_iff, e.isAdmissible_iff,
    e.hasIotaUnitaryCentralCharacter_iff, e.isBlockExponent_iff]

/-- The normalised form of the temperedness bound: an exponent divided by the square root of the
modulus character has absolute value at most `1` on the negative cone. -/
theorem IsTempered.norm_div_sqrt_le_one (h : ρ.IsTempered) {r : ℕ} {b : m → Fin r}
    {χ : (Fin r → Fˣ) →* ℂˣ} (hχ : IsBlockExponent ρ b χ) {a : Fin r → Fˣ}
    (ha : a ∈ blockNegativeCone F b) : ‖(χ a : ℂ)‖ / √(blockScalarModulus F b a : ℝ) ≤ 1 :=
  div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (h.norm_sq_le b χ hχ a ha)) (Real.sqrt_nonneg _)

/-- The normalised form of Casselman's strict criterion: an exponent divided by the square root of
the modulus character has absolute value less than `1` on the negative cone, away from the elements
which are compact modulo the centre. -/
theorem SatisfiesStrictCasselmanCriterion.norm_div_sqrt_lt_one
    (h : ρ.SatisfiesStrictCasselmanCriterion) {r : ℕ} {b : m → Fin r} {χ : (Fin r → Fˣ) →* ℂˣ}
    (hχ : IsBlockExponent ρ b χ) {a : Fin r → Fˣ} (ha : a ∈ blockNegativeCone F b)
    (ha' : a ∉ blockCompactModCenter F b) :
    ‖(χ a : ℂ)‖ / √(blockScalarModulus F b a : ℝ) < 1 :=
  (div_lt_one (Real.sqrt_pos.2 (by exact_mod_cast blockScalarModulus_pos a))).2
    (Real.lt_sqrt_of_sq_lt (h.norm_sq_lt b χ hχ a ha ha'))

/-- **Standard parabolic subgroups suffice**: for a partial order on the indices, temperedness can
be checked on the monotone rankings. For a linear order, these are the rankings whose block upper
triangular subgroups contain the upper triangular subgroup. -/
theorem isTempered_iff_forall_monotone [PartialOrder m] : ρ.IsTempered ↔
    ρ.IsAdmissible ∧ HasIotaUnitaryCentralCharacter (RingHom.id ℂ) ρ ∧
      ∀ ⦃r : ℕ⦄ (b : m → Fin r), Monotone b → ∀ χ : (Fin r → Fˣ) →* ℂˣ, IsBlockExponent ρ b χ →
        ∀ a ∈ blockNegativeCone F b, ‖(χ a : ℂ)‖ ^ 2 ≤ blockScalarModulus F b a :=
  (isTempered_iff ρ).trans <| and_congr_right' <| and_congr_right' <| forall_congr' fun _ ↦
    forall_isBlockExponent_iff_forall_monotone fun e b χ ↦ by simp

/-- **Standard parabolic subgroups suffice for Casselman's strict criterion**: for a partial order
on the indices, it can be checked on the monotone rankings. -/
theorem satisfiesStrictCasselmanCriterion_iff_forall_monotone [PartialOrder m] :
    ρ.SatisfiesStrictCasselmanCriterion ↔
    ρ.IsAdmissible ∧ HasIotaUnitaryCentralCharacter (RingHom.id ℂ) ρ ∧
      ∀ ⦃r : ℕ⦄ (b : m → Fin r), Monotone b → ∀ χ : (Fin r → Fˣ) →* ℂˣ, IsBlockExponent ρ b χ →
        ∀ a ∈ blockNegativeCone F b, a ∉ blockCompactModCenter F b →
          ‖(χ a : ℂ)‖ ^ 2 < blockScalarModulus F b a :=
  (satisfiesStrictCasselmanCriterion_iff ρ).trans <| and_congr_right' <| and_congr_right' <|
    forall_congr' fun _ ↦ forall_isBlockExponent_iff_forall_monotone fun e b χ ↦ by
      simp only [blockNegativeCone_comp_symm, blockCompactModCenter_comp_symm,
        blockScalarModulus_comp_symm, imp_self]

/-- **Casselman's strict criterion implies temperedness.** -/
theorem SatisfiesStrictCasselmanCriterion.isTempered (h : ρ.SatisfiesStrictCasselmanCriterion) :
    ρ.IsTempered where
  toIsAdmissible := h.toIsAdmissible
  hasIotaUnitaryCentralCharacter := h.hasIotaUnitaryCentralCharacter
  norm_sq_le r b χ hχ a ha := by
    have := h.toIsAdmissible
    by_cases ha' : a ∈ blockCompactModCenter F b
    · have hχ1 := h.hasIotaUnitaryCentralCharacter.norm_exponent_eq_one hχ ha'
      rw [RingHom.id_apply] at hχ1
      simp [hχ1, blockScalarModulus_eq_one ha']
    · exact (h.norm_sq_lt b χ hχ a ha ha').le

/-- **A representation of `GL₁`** satisfies Casselman's strict criterion exactly when it is
admissible with unitary central character: there are no proper parabolic subgroups. -/
theorem satisfiesStrictCasselmanCriterion_iff_of_subsingleton [Subsingleton m] :
    ρ.SatisfiesStrictCasselmanCriterion ↔
      ρ.IsAdmissible ∧ HasIotaUnitaryCentralCharacter (RingHom.id ℂ) ρ :=
  ⟨fun h ↦ ⟨h.toIsAdmissible, h.hasIotaUnitaryCentralCharacter⟩, fun ⟨h, hω⟩ ↦
    ⟨h, hω, fun _ _ _ _ _ _ ha ↦ absurd (mem_blockCompactModCenter_iff.2 fun i j ↦ by
      rw [Subsingleton.elim i j]) ha⟩⟩

/-- **A representation of `GL₁`** is tempered exactly when it is admissible with unitary central
character: there are no proper parabolic subgroups. -/
theorem isTempered_iff_of_subsingleton [Subsingleton m] :
    ρ.IsTempered ↔ ρ.IsAdmissible ∧ HasIotaUnitaryCentralCharacter (RingHom.id ℂ) ρ :=
  ⟨fun h ↦ ⟨h.toIsAdmissible, h.hasIotaUnitaryCentralCharacter⟩, fun h ↦
    (satisfiesStrictCasselmanCriterion_iff_of_subsingleton.2 h).isTempered⟩

/-- **A character of `GL₁`** is tempered exactly when it is smooth and unitary. -/
@[simp]
theorem isTempered_ofLinearCharacter_iff [Subsingleton m] {χ : GL m F →* ℂˣ} :
    (ofLinearCharacter χ).IsTempered ↔ IsSmoothCharacter χ ∧
      ∀ z, ‖(χ (GeneralLinearGroup.scalar m z) : ℂ)‖ = 1 := by
  rw [isTempered_iff_of_subsingleton, hasIotaUnitaryCentralCharacter_ofLinearCharacter_iff,
    ← isSmooth_ofLinearCharacter_iff]
  exact and_congr_left' ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-- **A character of `GL₁`** satisfies Casselman's strict criterion exactly when it is smooth and
unitary. -/
@[simp]
theorem satisfiesStrictCasselmanCriterion_ofLinearCharacter_iff [Subsingleton m]
    {χ : GL m F →* ℂˣ} :
    (ofLinearCharacter χ).SatisfiesStrictCasselmanCriterion ↔ IsSmoothCharacter χ ∧
      ∀ z, ‖(χ (GeneralLinearGroup.scalar m z) : ℂ)‖ = 1 := by
  rw [satisfiesStrictCasselmanCriterion_iff_of_subsingleton, ← isTempered_iff_of_subsingleton,
    isTempered_ofLinearCharacter_iff]

/-- **The trivial representation of `GL_n` is not tempered** if `n ≥ 2`. -/
theorem not_isTempered_of_isTrivial [Nontrivial m] [Nontrivial V] [ρ.IsTrivial] :
    ¬ρ.IsTempered := by
  intro h
  obtain ⟨i₀, j₀, hij⟩ := exists_pair_ne m
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  have hϖ1 : normalizedAbsoluteValue F (ϖ : F) < 1 := (normalizedAbsoluteValue_lt_one_iff _).2
    (hϖ.valuation_eq.trans_lt ValuativeRel.uniformizer_lt_one)
  -- Test the block upper triangular subgroup with blocks `{i₀}` and its complement at `(ϖ, 1)`.
  let b : m → Fin 2 := fun i ↦ if i = i₀ then 0 else 1
  let a : Fin 2 → Fˣ := ![ϖ, 1]
  have hb₀ : b i₀ = 0 := by simp [b]
  have hb₁ : b j₀ = 1 := by simp [b, hij.symm]
  have ha : a ∈ blockNegativeCone F b := mem_blockNegativeCone_iff.2 fun i j hbij ↦ by
    have hi : b i = 0 := by omega
    have hj : b j = 1 := by omega
    simpa [a, hi, hj] using hϖ1.le
  have hlt : blockScalarModulus F b a < 1 :=
    blockScalarModulus_lt_one ha (i := i₀) (j := j₀) (by simp [hb₀, hb₁])
      (by simpa [a, hb₀, hb₁] using hϖ1)
  have hle := h.norm_sq_le b 1 isBlockExponent_one_of_isTrivial a ha
  rw [one_apply, Units.val_one, norm_one, one_pow] at hle
  exact hle.not_gt (by exact_mod_cast hlt)

end Representation
