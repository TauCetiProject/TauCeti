/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.ParabolicModulus
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Jacquet.BlockExponent
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.GroupTheory.Perm.AdjacentSwap.Sort
import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.RepresentationTheory.Smooth.Character

/-!
# Tempered representations of `GL_n` over a local field

Let `F` be a nonarchimedean local field. This file defines temperedness of a complex representation
`ρ` of `GL m F` by Casselman's criterion on exponents. A ranking `b : m → Fin r` of the indices
defines a parabolic subgroup `P = M N`, and the split central torus of `M` consists of the
block-scalar matrices with entry `a (b i)` in row `i`, for families of units `a`. Let `δ_P(a)` be
the factor by which conjugation by `a` scales Haar measure on `N`. The *negative cone* consists of
the families `a` whose roots `a (b i) / a (b j)`, for `b i < b j`, have absolute value at most `1`.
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

* `TauCeti.blockNegativeCone F b`: the negative cone of the block-scalar torus.
* `TauCeti.blockScalarModulus F b a`: the modulus `δ_P(a)`.
* `Representation.HasUnitaryCentralCharacter ρ`: scalar matrices act through a unitary character.
* `Representation.IsTempered ρ`: temperedness.
* `Representation.SatisfiesCasselmanCriterion ρ`: Casselman's strict criterion.

## Main results

* `TauCeti.blockScalarModulus_eq_prod`: `δ_P(a) = ∏_{b i < b j} |a (b i)| / |a (b j)|`.
* `Representation.HasUnitaryCentralCharacter.norm_exponent_eq_one`: exponents have absolute value
  `1` on the elements which are compact modulo the centre.
* `Representation.SatisfiesCasselmanCriterion.isTempered`: the strict criterion implies
  temperedness.
* `Representation.isTempered_iff_forall_monotone`: standard parabolic subgroups suffice.
* `Representation.isTempered_iff_of_subsingleton`,
  `Representation.isTempered_ofLinearCharacter_iff`: for `GL₁` only the central character matters.
* `Representation.not_isTempered_of_isTrivial`: a nonzero trivial representation of `GL_n` is not
  tempered if `n ≥ 2`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.4, in particular Theorem 4.4.6.
* T. Konno, *A note on the Langlands classification and irreducibility of induced representations of
  `p`-adic groups*, Kyushu J. Math. 57 (2003), §2, for temperedness in terms of exponents.
-/

public section

open Matrix ValuativeRel TauCeti.BlockTriangularGroup

namespace Representation

section CentralCharacter

variable {F V W m : Type*} [CommRing F] [Fintype m] [DecidableEq m] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GL m F) V)

/-- A complex representation of `GL m F` has a **unitary central character** if the scalar matrices
act through a character with values of absolute value `1`. -/
def HasUnitaryCentralCharacter : Prop :=
  ∃ ω : Fˣ →* ℂˣ, (∀ z v, ρ (GeneralLinearGroup.scalar m z) v = (ω z : ℂ) • v) ∧
    ∀ z, ‖(ω z : ℂ)‖ = 1

/-- Unfolding of `Representation.HasUnitaryCentralCharacter`. -/
theorem hasUnitaryCentralCharacter_iff : ρ.HasUnitaryCentralCharacter ↔
    ∃ ω : Fˣ →* ℂˣ, (∀ z v, ρ (GeneralLinearGroup.scalar m z) v = (ω z : ℂ) • v) ∧
      ∀ z, ‖(ω z : ℂ)‖ = 1 :=
  .rfl

variable {ρ}

/-- Equivalent representations have unitary central characters together. -/
theorem Equiv.hasUnitaryCentralCharacter_iff {σ : Representation ℂ (GL m F) W} (e : ρ.Equiv σ) :
    ρ.HasUnitaryCentralCharacter ↔ σ.HasUnitaryCentralCharacter := by
  refine exists_congr fun ω ↦ and_congr_left' (forall_congr' fun z ↦ ?_)
  refine (e.toLinearEquiv.surjective.forall.trans (forall_congr' fun v ↦ ?_)).symm
  have h : e.toLinearEquiv (ρ (GeneralLinearGroup.scalar m z) v) =
      σ (GeneralLinearGroup.scalar m z) (e.toLinearEquiv v) :=
    IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap _ v
  rw [← map_smul, ← h, e.toLinearEquiv.injective.eq_iff]

/-- The line of a character `χ` of `GL m F` has a unitary central character exactly when `χ` has
absolute value `1` on the scalar matrices. -/
@[simp]
theorem hasUnitaryCentralCharacter_ofLinearCharacter_iff {χ : GL m F →* ℂˣ} :
    (ofLinearCharacter χ).HasUnitaryCentralCharacter ↔
      ∀ z, ‖(χ (GeneralLinearGroup.scalar m z) : ℂ)‖ = 1 := by
  refine ⟨fun ⟨ω, hω, hω1⟩ z ↦ ?_, fun h ↦ ⟨χ.comp (GeneralLinearGroup.scalar m), by simp, h⟩⟩
  have := hω z 1
  simp only [ofLinearCharacter_apply, smul_eq_mul, mul_one] at this
  rw [this, hω1]

end CentralCharacter

end Representation

variable {F V W m α : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype m] [DecidableEq m] [LinearOrder α]

namespace TauCeti

section Cone

variable (F) (b : m → α)

/-- **The negative cone** of the block-scalar torus for a ranking `b`: the families `a` with
`|a (b i)| ≤ |a (b j)|` whenever `b i < b j`. For these the roots of the torus in the unipotent
radical, `a (b i) / a (b j)`, have absolute value at most `1`, so that conjugation by `a` contracts
the unipotent radical. The walls are included. -/
def blockNegativeCone : Submonoid (α → Fˣ) where
  carrier := {a | ∀ i j, b i < b j →
    normalizedAbsoluteValue F (a (b i) : F) ≤ normalizedAbsoluteValue F (a (b j) : F)}
  one_mem' := by simp
  mul_mem' ha hc i j hij := by
    simpa using mul_le_mul' (ha i j hij) (hc i j hij)

variable {F b}

omit [Fintype m] [DecidableEq m] in
/-- Membership in the negative cone. -/
@[simp]
theorem mem_blockNegativeCone_iff {a : α → Fˣ} : a ∈ blockNegativeCone F b ↔ ∀ i j, b i < b j →
    normalizedAbsoluteValue F (a (b i) : F) ≤ normalizedAbsoluteValue F (a (b j) : F) :=
  .rfl

omit [Fintype m] [DecidableEq m] in
/-- Relabelling the indices does not change the negative cone. -/
@[simp]
theorem blockNegativeCone_comp_symm (e : Equiv.Perm m) :
    blockNegativeCone F (b ∘ e.symm) = blockNegativeCone F b := by
  ext a
  simp only [mem_blockNegativeCone_iff, Function.comp_apply]
  exact ⟨fun h i j hij ↦ by simpa using h (e i) (e j) (by simpa using hij), fun h i j ↦ h _ _⟩

variable (F b)

/-- **The modulus of a block-scalar matrix** for the parabolic subgroup `P = M N` of a ranking `b`:
the factor `δ_P(a) = |det(Ad(a) | Lie N)|` by which `u ↦ a u a⁻¹` scales Haar measure on `N`. -/
noncomputable def blockScalarModulus (a : α → Fˣ) : ℚ≥0 :=
  normalizedAbsoluteValue F (blockRadicalAdDet F b (blockScalar b a) : F)

variable {F b}

/-- Unfolding of `TauCeti.blockScalarModulus`. -/
theorem blockScalarModulus_def (a : α → Fˣ) : blockScalarModulus F b a =
    normalizedAbsoluteValue F (blockRadicalAdDet F b (blockScalar b a) : F) :=
  (rfl)

/-- The modulus of a block-scalar matrix is the factor by which its conjugation scales Haar measure
on the unipotent radical. -/
theorem conjModulus_blockScalar (a : α → Fˣ) :
    (unitriangularSubgroup b F).conjModulus (Subgroup.inclusion
        (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b) (blockScalar b a)) =
      blockScalarModulus F b a :=
  conjModulus_unitriangularSubgroup _

/-- The modulus of a block-scalar matrix is the product of the absolute values of the ratios
`a (b i) / a (b j)` over the entries `(i, j)` above the diagonal blocks. -/
theorem blockScalarModulus_eq_prod (a : α → Fˣ) :
    blockScalarModulus F b a = ∏ p : m × m with b p.1 < b p.2,
      normalizedAbsoluteValue F (a (b p.1) : F) / normalizedAbsoluteValue F (a (b p.2) : F) := by
  simp only [blockScalarModulus_def, blockRadicalAdDet_blockScalar, Units.coe_prod, map_prod,
    Units.val_div_eq_div_val, map_div₀]

/-- The modulus of a block-scalar matrix is positive. -/
theorem blockScalarModulus_pos (a : α → Fˣ) : 0 < blockScalarModulus F b a :=
  (normalizedAbsoluteValue F).pos (Units.ne_zero _)

/-- The modulus is at most `1` on the negative cone. -/
theorem blockScalarModulus_le_one {a : α → Fˣ} (ha : a ∈ blockNegativeCone F b) :
    blockScalarModulus F b a ≤ 1 := by
  rw [blockScalarModulus_eq_prod]
  exact Finset.prod_le_one fun p hp ↦ div_le_one_of_le₀ (ha _ _ (by simpa using hp)) zero_le

/-- The modulus is less than `1` at an element of the negative cone for which some root in the
unipotent radical has absolute value less than `1`. -/
theorem blockScalarModulus_lt_one {a : α → Fˣ} (ha : a ∈ blockNegativeCone F b) {i j : m}
    (hij : b i < b j)
    (h : normalizedAbsoluteValue F (a (b i) : F) < normalizedAbsoluteValue F (a (b j) : F)) :
    blockScalarModulus F b a < 1 := by
  have hpos (x : α) : 0 < normalizedAbsoluteValue F (a x : F) :=
    (normalizedAbsoluteValue F).pos (a x).ne_zero
  rw [blockScalarModulus_eq_prod, ← Finset.prod_const_one]
  exact Finset.prod_lt_prod₀ (fun p _ ↦ div_pos (hpos _) (hpos _))
    (fun p hp ↦ div_le_one_of_le₀ (ha _ _ (by simpa using hp)) zero_le)
    ⟨(i, j), by simpa using hij, (div_lt_one (hpos _)).2 h⟩

/-- The modulus is `1` at a family whose values at the ranks which occur have equal absolute
values. -/
theorem blockScalarModulus_eq_one {a : α → Fˣ} (ha : ∀ i j,
    normalizedAbsoluteValue F (a (b i) : F) = normalizedAbsoluteValue F (a (b j) : F)) :
    blockScalarModulus F b a = 1 := by
  rw [blockScalarModulus_eq_prod]
  exact Finset.prod_eq_one fun p _ ↦ by
    rw [ha p.1 p.2, div_self ((normalizedAbsoluteValue F).ne_zero (Units.ne_zero _))]

/-- Relabelling the indices does not change the modulus. -/
@[simp]
theorem blockScalarModulus_comp_symm (e : Equiv.Perm m) (a : α → Fˣ) :
    blockScalarModulus F (b ∘ e.symm) a = blockScalarModulus F b a := by
  simp only [blockScalarModulus_eq_prod, Finset.prod_filter]
  exact Fintype.prod_equiv (e.prodCongr e).symm _ _ fun p ↦ by simp

end Cone

end TauCeti

namespace Representation

open TauCeti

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
  hasUnitaryCentralCharacter : ρ.HasUnitaryCentralCharacter
  /-- The squares of the absolute values of the exponents are at most the modulus on the negative
  cone. -/
  norm_sq_le ⦃r : ℕ⦄ (b : m → Fin r) (χ : (Fin r → Fˣ) →* ℂˣ) (hχ : IsBlockExponent ρ b χ)
    (a : Fin r → Fˣ) (ha : a ∈ blockNegativeCone F b) :
    ‖(χ a : ℂ)‖ ^ 2 ≤ blockScalarModulus F b a

/-- A complex representation of `GL m F` **satisfies Casselman's strict criterion** if it is
admissible, its central character is unitary, and every exponent `χ` along every ranking `b`
satisfies `|χ a| < δ_P(a) ^ (1/2)` at every point of the negative cone, walls included, except those
which are compact modulo the centre: the families whose values at the ranks which occur all have the
same absolute value. Casselman proved that this characterises the admissible representations with
unitary central character whose matrix coefficients are square-integrable modulo the centre. That
theorem is not used here, and this file makes no statement about matrix coefficients. -/
@[mk_iff]
structure SatisfiesCasselmanCriterion : Prop extends IsAdmissible ρ where
  /-- The central character is unitary. -/
  hasUnitaryCentralCharacter : ρ.HasUnitaryCentralCharacter
  /-- The squares of the absolute values of the exponents are less than the modulus on the negative
  cone, away from the elements which are compact modulo the centre. -/
  norm_sq_lt ⦃r : ℕ⦄ (b : m → Fin r) (χ : (Fin r → Fˣ) →* ℂˣ) (hχ : IsBlockExponent ρ b χ)
    (a : Fin r → Fˣ) (ha : a ∈ blockNegativeCone F b)
    (ha' : ∃ i j, normalizedAbsoluteValue F (a (b i) : F) ≠
      normalizedAbsoluteValue F (a (b j) : F)) :
    ‖(χ a : ℂ)‖ ^ 2 < blockScalarModulus F b a

variable {ρ}

/-- Equivalent representations are tempered together. -/
theorem Equiv.isTempered_iff {σ : Representation ℂ (GL m F) W} (e : ρ.Equiv σ) :
    ρ.IsTempered ↔ σ.IsTempered := by
  simp only [Representation.isTempered_iff, e.isAdmissible_iff, e.hasUnitaryCentralCharacter_iff,
    e.isBlockExponent_iff]

/-- Equivalent representations satisfy Casselman's strict criterion together. -/
theorem Equiv.satisfiesCasselmanCriterion_iff {σ : Representation ℂ (GL m F) W} (e : ρ.Equiv σ) :
    ρ.SatisfiesCasselmanCriterion ↔ σ.SatisfiesCasselmanCriterion := by
  simp only [Representation.satisfiesCasselmanCriterion_iff, e.isAdmissible_iff,
    e.hasUnitaryCentralCharacter_iff, e.isBlockExponent_iff]

/-- The normalised form of the temperedness bound: an exponent divided by the square root of the
modulus character has absolute value at most `1` on the negative cone. -/
theorem IsTempered.norm_div_sqrt_le_one (h : ρ.IsTempered) {r : ℕ} {b : m → Fin r}
    {χ : (Fin r → Fˣ) →* ℂˣ} (hχ : IsBlockExponent ρ b χ) {a : Fin r → Fˣ}
    (ha : a ∈ blockNegativeCone F b) : ‖(χ a : ℂ)‖ / √(blockScalarModulus F b a : ℝ) ≤ 1 :=
  div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (h.norm_sq_le b χ hχ a ha)) (Real.sqrt_nonneg _)

/-- **Exponents are unitary on the elements which are compact modulo the centre.** Let `χ` be an
exponent of a smooth representation with unitary central character. If the values of `a` at the
ranks which occur have equal absolute values, then `|χ a| = 1`. -/
theorem HasUnitaryCentralCharacter.norm_exponent_eq_one [IsSmooth ρ]
    (hρ : ρ.HasUnitaryCentralCharacter) {b : m → α} {χ : (α → Fˣ) →* ℂˣ}
    (hχ : IsBlockExponent ρ b χ) {a : α → Fˣ} (ha : ∀ i j,
      normalizedAbsoluteValue F (a (b i) : F) = normalizedAbsoluteValue F (a (b j) : F)) :
    ‖(χ a : ℂ)‖ = 1 := by
  obtain ⟨ω, hω, hω1⟩ := hρ
  cases isEmpty_or_nonempty m with
  | inl _ => rw [hχ.apply_congr (v := 1) isEmptyElim, map_one, Units.val_one, norm_one]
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
    have hχc : Continuous χ :=
      (isSmoothCharacter_iff_isLocallyConstant.1 hχ.isSmoothCharacter).continuous
    have hu1 : ‖(χ u : ℂ)‖ = 1 := ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace
      (⟨χ.comp U.subtype, hχc.comp continuous_subtypeVal⟩ : U →ₜ* ℂˣ) ⟨u, huU⟩
    rw [hau, Units.val_mul, norm_mul, hu1, hχ.apply_const (hω c), hω1, mul_one]

/-- **Standard parabolic subgroups suffice**: for a linear order on the indices, temperedness can be
checked on the monotone rankings, whose block upper triangular subgroups contain the upper
triangular subgroup. -/
theorem isTempered_iff_forall_monotone [LinearOrder m] : ρ.IsTempered ↔
    ρ.IsAdmissible ∧ ρ.HasUnitaryCentralCharacter ∧ ∀ ⦃r : ℕ⦄ (b : m → Fin r), Monotone b →
      ∀ χ : (Fin r → Fˣ) →* ℂˣ, IsBlockExponent ρ b χ → ∀ a ∈ blockNegativeCone F b,
        ‖(χ a : ℂ)‖ ^ 2 ≤ blockScalarModulus F b a := by
  refine ⟨fun h ↦ ⟨h.toIsAdmissible, h.hasUnitaryCentralCharacter, fun r b _ ↦ h.norm_sq_le b⟩,
    fun ⟨h, hω, hb⟩ ↦ ⟨h, hω, fun r b χ hχ a ha ↦ ?_⟩⟩
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm m, Monotone (b ∘ e.symm) :=
    (exists_monotone_of_covBy_swap b (fun _ ↦ True) ⟨1, True.intro⟩ (by simp)).elim
      fun σ hσ ↦ ⟨σ.symm, hσ.2⟩
  simpa using hb _ he χ (by simpa using hχ) a (by simpa using ha)

/-- **Casselman's strict criterion implies temperedness.** -/
theorem SatisfiesCasselmanCriterion.isTempered (h : ρ.SatisfiesCasselmanCriterion) :
    ρ.IsTempered where
  toIsAdmissible := h.toIsAdmissible
  hasUnitaryCentralCharacter := h.hasUnitaryCentralCharacter
  norm_sq_le r b χ hχ a ha := by
    have := h.toIsAdmissible
    by_cases ha' : ∃ i j, normalizedAbsoluteValue F (a (b i) : F) ≠
      normalizedAbsoluteValue F (a (b j) : F)
    · exact (h.norm_sq_lt b χ hχ a ha ha').le
    · push Not at ha'
      rw [h.hasUnitaryCentralCharacter.norm_exponent_eq_one hχ ha', blockScalarModulus_eq_one ha']
      simp

/-- **A representation of `GL₁`** is tempered exactly when it is admissible with unitary central
character: there are no proper parabolic subgroups. -/
theorem isTempered_iff_of_subsingleton [Subsingleton m] :
    ρ.IsTempered ↔ ρ.IsAdmissible ∧ ρ.HasUnitaryCentralCharacter := by
  refine ⟨fun h ↦ ⟨h.toIsAdmissible, h.hasUnitaryCentralCharacter⟩, fun ⟨h, hω⟩ ↦
    SatisfiesCasselmanCriterion.isTempered ⟨h, hω, fun r b χ _ a _ ⟨i, j, hij⟩ ↦ ?_⟩⟩
  exact absurd (by rw [Subsingleton.elim i j]) hij

/-- **A character of `GL₁`** is tempered exactly when it is smooth and unitary. -/
theorem isTempered_ofLinearCharacter_iff [Subsingleton m] {χ : GL m F →* ℂˣ} :
    (ofLinearCharacter χ).IsTempered ↔ IsSmoothCharacter χ ∧
      ∀ z, ‖(χ (GeneralLinearGroup.scalar m z) : ℂ)‖ = 1 := by
  rw [isTempered_iff_of_subsingleton, hasUnitaryCentralCharacter_ofLinearCharacter_iff,
    ← isSmooth_ofLinearCharacter_iff]
  exact and_congr_left' ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-- **The trivial representation of `GL_n` is not tempered** if `n ≥ 2`. -/
theorem not_isTempered_of_isTrivial [Nontrivial m] [Nontrivial V] [ρ.IsTrivial] :
    ¬ρ.IsTempered := by
  intro h
  obtain ⟨i₀, j₀, hij⟩ := exists_pair_ne m
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  have hϖ1 : normalizedAbsoluteValue F (ϖ : F) < 1 := by
    obtain ⟨π, hπ, hπϖ⟩ := (isUniformizer_iff_exists_irreducible F ϖ).1 hϖ
    rw [← hπϖ, normalizedAbsoluteValue_irreducible hπ]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast Finite.one_lt_card)
  -- Test the block upper triangular subgroup with blocks `{i₀}` and its complement at `(ϖ, 1)`.
  let b : m → Fin 2 := fun i ↦ if i = i₀ then 0 else 1
  let a : Fin 2 → Fˣ := ![ϖ, 1]
  have hb₀ : b i₀ = 0 := by simp [b]
  have hb₁ : b j₀ = 1 := by simp [b, hij.symm]
  have ha : a ∈ blockNegativeCone F b := fun i j hbij ↦ by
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
