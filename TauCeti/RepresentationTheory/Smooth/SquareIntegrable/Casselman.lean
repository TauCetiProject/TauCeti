/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.SquareIntegrable.Basic
public import TauCeti.RepresentationTheory.Smooth.Tempered.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Normed.Algebra.CommutingPowers
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.LocalField.Haar.CongruenceIndex
import TauCeti.RepresentationTheory.Smooth.Jacquet.Exponent.Eigenvalue
import TauCeti.RepresentationTheory.Smooth.SquareIntegrable.DoubleCoset
import TauCeti.RepresentationTheory.Smooth.UOperator.MatrixCoefficients
import TauCeti.RepresentationTheory.Smooth.UOperator.Positive

/-!
# Casselman's criterion for square-integrability

Let `F` be a nonarchimedean local field and let `ρ` be a complex representation of `GL m F`. This
file proves **Casselman's criterion**: `ρ` is square-integrable modulo the centre
(`Representation.IsIotaSquareIntegrableMod`) if and only if it is admissible with unitary central
character and its exponents satisfy `|χ a| < δ_P(a) ^ (1/2)` on the negative cone, away from the
elements which are compact modulo the centre
(`Representation.SatisfiesStrictCasselmanCriterion`). Irreducibility is not needed.

Let `K_r` be the principal congruence subgroup of level `r ≥ 1`, and for a block-scalar matrix `t`
in the negative cone let `U_t = e_{K_r} ∘ ρ(t)` on the finite-dimensional space `V ^ K_r`.

* If `χ` is an exponent, then `χ a` is an eigenvalue of `U_t` for the block-scalar matrix `t` of
  `a`, for large `r`. An eigenvector has a matrix coefficient of absolute value `|χ a| ^ k` on
  `K_r t ^ k K_r`, and the volume of this double coset modulo the centre is a constant multiple of
  `δ_P(a) ^ (-k)`. If `a` is not compact modulo the centre, then `δ_P(a) < 1`, so these double
  cosets are disjoint modulo the centre. If the coefficient is square-integrable, the geometric
  series with ratio `|χ a|² / δ_P(a)` therefore converges.
* Conversely, by the Cartan decomposition `GL m F` is covered modulo the centre by the double cosets
  of `GL m 𝒪[F]` of the products `∏ t_j ^ c_j`, where `t_j = diag(ϖ, …, ϖ, 1, …, 1)` with `j + 1`
  entries `ϖ`. On each of them the coefficient of a smooth linear form is bounded by finitely many
  values of `|l (∏ U_{t_j} ^ c_j v)|`. The eigenvalues of `U_{t_j}` are `0` or values of exponents
  along the maximal parabolic subgroup of `t_j`, so the criterion bounds them by `δ(t_j) ^ (1/2)`,
  and the sum over all `c` converges.

## Main results

* `Representation.isIotaSquareIntegrableMod_center_iff_satisfiesStrictCasselmanCriterion`:
  Casselman's criterion.
* `Representation.IsIotaSquareIntegrableMod.isTempered`: representations which are square-integrable
  modulo the centre are tempered.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.4, Theorem 4.4.6.
-/

public section

open DoubleCoset Matrix MeasureTheory Module OrderDual TauCeti TauCeti.BlockTriangularGroup
  ValuativeRel
open scoped Pointwise

namespace Representation

/-! ### The generators of the negative cone -/

variable {n : ℕ}

/-- The ranking of `Fin (n + 1)` with the two blocks `{0, …, j}` and `{j + 1, …, n}`. -/
private def step (j : Fin n) (k : Fin (n + 1)) : Fin 2 := if k ≤ j.castSucc then 0 else 1

private theorem monotone_step (j : Fin n) : Monotone (step j) := fun k k' h ↦ by
  by_cases h2 : k' ≤ j.castSucc
  · simp [step, h2, h.trans h2]
  · simp only [step, h2, ite_false]
    split_ifs <;> simp

variable {F m : Type*} [Field F]

/-- The family `(ϖ, …, ϖ, 1, …, 1)` with `j + 1` entries `ϖ`. These families generate the negative
cone up to scalars and units. -/
private def gen (ϖ : Fˣ) (j : Fin n) : Fin (n + 1) → Fˣ := ![ϖ, 1] ∘ step j

private theorem gen_apply (ϖ : Fˣ) (j : Fin n) (k : Fin (n + 1)) :
    gen ϖ j k = if k ≤ j.castSucc then ϖ else 1 := by
  unfold gen step
  split_ifs <;> simp [*]

variable [Fintype m] [DecidableEq m]

/-- The block-scalar matrix of a product of powers of the generators, in the form of
`TauCeti.exists_mem_doubleCoset_diagGL_prod_pow_mul_center`. -/
private theorem coe_blockScalar_prod_gen_pow (e : m ≃ Fin (n + 1)) (ϖ : Fˣ) (c : Fin n → ℕ) :
    (blockScalar e (∏ j, gen ϖ j ^ c j) : GL m F) = GeneralLinearGroup.diagonal fun i ↦
      ∏ j, (if e i ≤ j.castSucc then ϖ else 1) ^ c j := by
  simp only [coe_blockScalar, Finset.prod_apply, Pi.pow_apply, gen_apply]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-! ### Principal congruence subgroups -/

variable (F m) in
/-- The principal congruence subgroup of level `𝓂[F] ^ r` in `GL m F`. -/
private noncomputable abbrev level (r : ℕ) : Subgroup (GL m F) :=
  (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
    (GeneralLinearGroup.map (algebraMap 𝒪[F] F))

private instance (r : ℕ) : CompactSpace (level F m r) :=
  isCompact_iff_compactSpace.1 (isCompact_map_ker_map_quotientMk r)

private theorem hasUnitProOrder_level (r : ℕ) : HasUnitProOrder ℂ (level F m r) :=
  hasUnitProOrder_of_algebra ℂ

private theorem hasIwahoriFactorization_level {α : Type*} [LinearOrder α] (b : m → α) {r : ℕ}
    (hr : r ≠ 0) : (level F m r).HasIwahoriFactorization (unitriangularSubgroup b F)
      (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype :=
  hasIwahoriFactorization_map_ker_map_quotientMk
    ((Ideal.pow_le_self hr).trans (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL m F) V}

private theorem finiteDimensional_invariants_level [IsAdmissible ρ] (r : ℕ) :
    FiniteDimensional ℂ (invariants (ρ.comp (level F m r).subtype)) :=
  IsAdmissible.finite_invariants (ρ := ρ) ⟨level F m r, isOpen_map_ker_map_quotientMk r⟩
    (isCompact_map_ker_map_quotientMk r)

/-! ### Eigenvalues of the operators of the generators -/

/-- The criterion bounds the eigenvalues of the operator of a generator on the invariants of a
principal congruence subgroup: they are `0` or values of exponents along the maximal parabolic
subgroup of the generator. -/
private theorem norm_sq_lt_of_hasEigenvalue (h : ρ.SatisfiesStrictCasselmanCriterion)
    (e : m ≃ Fin (n + 1)) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {π : Fˣ}
    (hπ : algebraMap 𝒪[F] F ϖ = π) {r : ℕ} (hr : r ≠ 0) (j : Fin n) [IsSmooth ρ] {c : ℂ}
    (hc : (ρ.invariantsUOperator (level F m r) (hasUnitProOrder_level r)
      (blockScalar e (gen π j))).HasEigenvalue c) :
    ‖c‖ ^ 2 < (blockScalarModulus F e (gen π j) : ℝ) := by
  have := h.toIsAdmissible
  have hπ0 : ϖ ∈ 𝓂[F] := (IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit
  have hπ1 : normalizedAbsoluteValue F (π : F) < 1 :=
    hπ ▸ (normalizedAbsoluteValue_lt_one_iff _).2 (Valuation.integer.v_irreducible_lt_one hϖ)
  -- The generator is the two-block element `(π, 1)` along the coarser ranking `step j ∘ e`.
  have hgen : (blockScalar e (gen π j) : GL m F) = blockScalar (step j ∘ e) ![π, 1] := by
    rw [coe_blockScalar, coe_blockScalar]
    simp only [gen, Function.comp_apply]
  rw [gen, blockScalarModulus_comp_of_monotone (monotone_step j)]
  rcases eq_or_ne c 0 with rfl | hc0
  · simpa using blockScalarModulus_pos (F := F) (b := step j ∘ e) ![π, 1]
  have hstrict : (level F m r).IsStrictlyPositive (unitriangularSubgroup (step j ∘ e) F)
      (unitriangularSubgroup (toDual ∘ step j ∘ e) F) (leviSubgroup (step j ∘ e) F).subtype
      (leviBlockScalar (step j ∘ e) ![π, 1]) := by
    have h1 : (![π, 1] : Fin 2 → Fˣ) = fun x ↦ π ^ (![1, 0] : Fin 2 → ℤ) x := by
      ext x
      fin_cases x <;> simp
    have h2 : leviBlockScalar (step j ∘ e) ![π, 1] =
        ⟨blockCocharacter (step j ∘ e) π ![1, 0], blockCocharacter_mem_leviSubgroup _ _⟩ :=
      Subtype.ext (by rw [coe_leviBlockScalar, h1, coe_blockScalar_zpow])
    rw [h2]
    exact isStrictlyPositive_blockCocharacter hπ0 hπ
      (fun x _ y _ hxy ↦ by fin_cases x <;> fin_cases y <;> simp at hxy ⊢) r
  have := finiteDimensional_invariants_level (ρ := ρ) r
  rw [hgen] at hc
  obtain ⟨χ, hχ, rfl⟩ := exists_isBlockExponent_of_hasEigenvalue_invariantsUOperator
    (hasUnitProOrder_level r) (hasIwahoriFactorization_level _ hr) hstrict hc0 hc
  refine h.norm_sq_lt _ χ hχ _ (mem_blockNegativeCone_iff.2 fun i i' hii ↦ ?_) fun hmem ↦ ?_
  · have h1 : (step j ∘ e) i = 0 := by omega
    have h2 : (step j ∘ e) i' = 1 := by omega
    rw [h1, h2]
    simpa only [cons_val_zero, cons_val_one, Units.val_one, map_one] using hπ1.le
  · have h1 := mem_blockCompactModCenter_iff.1 hmem (e.symm j.castSucc) (e.symm j.succ)
    have h2 : (step j ∘ e) (e.symm j.castSucc) = 0 := by simp [step]
    have h3 : (step j ∘ e) (e.symm j.succ) = 1 := by simp [step]
    rw [h2, h3] at h1
    exact hπ1.ne (by simpa only [cons_val_zero, cons_val_one, Units.val_one, map_one] using h1)

omit [Fintype m] [DecidableEq m] in
/-- The products of powers of the generators lie in the negative cone. -/
private theorem prod_gen_pow_mem_blockNegativeCone (e : m ≃ Fin (n + 1)) {π : Fˣ}
    (hπ : normalizedAbsoluteValue F (π : F) < 1) (c : Fin n → ℕ) :
    ∏ j, gen π j ^ c j ∈ blockNegativeCone F e := by
  refine prod_mem fun j _ ↦ pow_mem (mem_blockNegativeCone_iff.2 fun i i' hii ↦ ?_) _
  rw [gen_apply, gen_apply]
  by_cases h : e i' ≤ j.castSucc
  · rw [ite_eq_left h, ite_eq_left (hii.le.trans h)]
  · rw [ite_eq_right h, Units.val_one, map_one]
    split_ifs
    · exact hπ.le
    · rw [Units.val_one, map_one]

/-- The criterion implies that the squares of the coefficients `l (U_t v)`, divided by the modulus
of `t`, are summable over the products `t` of powers of the generators. -/
private theorem summable_norm_sq_apply_invariantsUOperator
    (h : ρ.SatisfiesStrictCasselmanCriterion) (e : m ≃ Fin (n + 1)) {ϖ : 𝒪[F]}
    (hϖ : Irreducible ϖ) {π : Fˣ} (hπ : algebraMap 𝒪[F] F ϖ = π)
    (hcone : ∀ c : Fin n → ℕ, ∏ j, gen π j ^ c j ∈ blockNegativeCone F e) {r : ℕ} (hr : r ≠ 0)
    [IsSmooth ρ] (l : Dual ℂ (invariants (ρ.comp (level F m r).subtype)))
    (v : invariants (ρ.comp (level F m r).subtype)) :
    Summable fun c : Fin n → ℕ ↦ (blockScalarModulus F e (∏ j, gen π j ^ c j) : ℝ)⁻¹ *
      ‖l (ρ.invariantsUOperator (level F m r) (hasUnitProOrder_level r)
        (blockScalar e (∏ j, gen π j ^ c j)) v)‖ ^ 2 := by
  have := h.toIsAdmissible
  have := finiteDimensional_invariants_level (ρ := ρ) r
  have hf := hasIwahoriFactorization_level (F := F) e hr
  let Φ : Multiplicative (Fin n → ℕ) →* End ℂ (invariants (ρ.comp (level F m r).subtype)) :=
    { toFun c := ρ.invariantsUOperator (level F m r) (hasUnitProOrder_level r)
        (blockScalar e (∏ j, gen π j ^ c.toAdd j))
      map_one' := by simp
      map_mul' c c' := by
        have h1 := ρ.invariantsUOperator_mul_of_mem_positiveSubmonoid (hasUnitProOrder_level r) hf
          (blockScalar_mem_positiveSubmonoid (hcone c.toAdd) r)
          (blockScalar_mem_positiveSubmonoid (hcone c'.toAdd) r)
          fun _ ↦ inv_leviBlockScalar_mul_mul_mem _
        simp only [← map_mul, Subgroup.subtype_apply, coe_leviBlockScalar] at h1
        simp only [toAdd_mul, Pi.add_apply, pow_add, Finset.prod_mul_distrib, h1] }
  -- This is the definition of `Φ`.
  have hΦ_apply (c : Fin n → ℕ) : Φ (.ofAdd c) = ρ.invariantsUOperator (level F m r)
      (hasUnitProOrder_level r) (blockScalar e (∏ j, gen π j ^ c j)) := rfl
  have hΦ_single (j : Fin n) : Φ (.ofAdd (Pi.single j 1)) = ρ.invariantsUOperator (level F m r)
      (hasUnitProOrder_level r) (blockScalar e (gen π j)) := by
    simp [hΦ_apply, Pi.single_apply, pow_ite, Finset.prod_ite_eq']
  have hΦ := Φ.summable_inv_prod_pow_mul_norm_apply_sq
    (d := fun j ↦ (blockScalarModulus F e (gen π j) : ℝ))
    (fun j c hc ↦ norm_sq_lt_of_hasEigenvalue h e hϖ hπ hr j (hΦ_single j ▸ hc)) l v
  refine hΦ.congr fun c ↦ ?_
  have hδ : (blockScalarModulus F e (∏ j, gen π j ^ c j) : ℝ) =
      ∏ j, (blockScalarModulus F e (gen π j) : ℝ) ^ c j := by
    rw [map_prod, ← NNRat.coe_castHom, map_prod]
    simp only [map_pow]
  rw [hδ, hΦ_apply]

/-! ### Square-integrability implies the criterion -/

variable [MeasurableSpace (GL m F)] {μ : Measure (GL m F ⧸ Subgroup.center (GL m F))}
  [μ.IsHaarMeasure] [BorelSpace (GL m F ⧸ Subgroup.center (GL m F))]

/-- Square-integrability modulo the centre implies the criterion. -/
private theorem IsIotaSquareIntegrableMod.satisfiesStrictCasselmanCriterion
    (h : IsIotaSquareIntegrableMod (RingHom.id ℂ) ρ (Subgroup.center (GL m F)) μ) :
    ρ.SatisfiesStrictCasselmanCriterion where
  toIsAdmissible := h.toIsAdmissible
  hasIotaUnitaryCentralCharacter :=
    hasIotaUnitaryCentralCharacter_center_iff.1 h.hasIotaUnitaryCentralCharacter
  norm_sq_lt n b χ hχ a ha ha' := by
    have := h.toIsAdmissible
    obtain ⟨U, hU, hχU⟩ := hχ.exists_isOpen_forall_hasEigenvalue_invariantsUOperator
    obtain ⟨r, hr, hrU⟩ := (hasBasis_nhds_one_map_ker_map_quotientMk m F).mem_iff.1
      (hU.mem_nhds (one_mem U))
    have := finiteDimensional_invariants_level (ρ := ρ) r
    have hpos := blockScalar_mem_positiveSubmonoid (F := F) ha r
    have hf := hasIwahoriFactorization_level (F := F) b hr
    obtain ⟨u, hu⟩ := (hχU _ hrU (hasUnitProOrder_level r) hf a hpos).exists_hasEigenvector
    have hδ : (0 : ℝ) < blockScalarModulus F b a := by exact_mod_cast blockScalarModulus_pos a
    have hδ1 : (blockScalarModulus F b a : ℝ) < 1 := by
      exact_mod_cast blockScalarModulus_lt_one_of_notMem_blockCompactModCenter ha ha'
    have hK := isOpen_map_ker_map_quotientMk (I := m) (F := F) r
    have hvol : 0 < μ.real (QuotientGroup.mk '' (level F m r : Set (GL m F))) :=
      ENNReal.toReal_pos
        ((QuotientGroup.isOpenMap_coe _ hK).measure_pos μ ⟨1, 1, one_mem _, rfl⟩).ne'
        ((isCompact_map_ker_map_quotientMk r).image QuotientGroup.continuous_mk).measure_ne_top
    have hlt := norm_sq_mul_lt_one_of_memLp h.hasIotaUnitaryCentralCharacter hK
      (hasUnitProOrder_level r) hu.2 (fun l hl ↦ h.memLp hl u) (g := blockScalar b a) (c := χ a)
      (q := (blockScalarModulus F b a : ℝ)⁻¹) (fun k ↦ ?_) ((one_lt_inv₀ hδ).2 hδ1) hvol fun k ↦ ?_
    · rwa [← div_eq_mul_inv, div_lt_one hδ] at hlt
    · have hk := ρ.invariantsUOperator_pow_of_mem_positiveSubmonoid (hasUnitProOrder_level r) hf
        hpos (fun _ ↦ inv_leviBlockScalar_mul_mul_mem a) k
      rw [map_pow, Subgroup.subtype_apply, coe_leviBlockScalar] at hk
      exact (LinearMap.congr_fun hk u).symm.trans (hu.pow_apply k)
    · have hk := congrArg ENNReal.toReal
        (μ.blockScalarModulus_mul_measure_image_mk_doubleCoset (pow_mem ha k) hr)
      rw [ENNReal.toReal_mul, map_pow, map_pow, Subgroup.coe_pow] at hk
      simp only [NNRat.cast_pow, ENNReal.coe_pow, ENNReal.toReal_pow, ENNReal.coe_toReal] at hk
      rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero k hδ.ne')]
      exact_mod_cast hk

/-! ### The criterion implies square-integrability -/

/-- The bound `MeasureTheory.Measure.blockScalarModulus_mul_measure_image_mk_doubleCoset_le`, solved
for the volume. -/
private theorem measure_image_mk_doubleCoset_integralGL_le (e : m ≃ Fin (n + 1)) {r : ℕ}
    (hr : r ≠ 0) {a : Fin (n + 1) → Fˣ} (ha : a ∈ blockNegativeCone F e) :
    μ (QuotientGroup.mk '' doubleCoset (blockScalar e a : GL m F)
      (HeckeRing.GLn.integralGL 𝒪[F] F m) (HeckeRing.GLn.integralGL 𝒪[F] F m)) ≤
    ENNReal.ofReal ((level F m r).relIndex (HeckeRing.GLn.integralGL 𝒪[F] F m) *
      μ.real (QuotientGroup.mk '' (HeckeRing.GLn.integralGL 𝒪[F] F m : Set (GL m F))) *
        (blockScalarModulus F e a : ℝ)⁻¹) := by
  have h := μ.blockScalarModulus_mul_measure_image_mk_doubleCoset_le ha hr
  have hfin : μ (QuotientGroup.mk '' (HeckeRing.GLn.integralGL 𝒪[F] F m : Set (GL m F))) ≠ ⊤ :=
    ((HeckeRing.GLn.isCompact_integralGL_integer F m).image
      QuotientGroup.continuous_mk).measure_ne_top
  have hδ : (0 : ℝ) < blockScalarModulus F e a := by exact_mod_cast blockScalarModulus_pos a
  have hδ' : ((blockScalarModulus F e a : NNReal) : ENNReal) =
      ENNReal.ofReal (blockScalarModulus F e a) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    norm_cast
  rw [hδ', mul_comm] at h
  rw [← div_eq_mul_inv, ENNReal.ofReal_div_of_pos hδ, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ofReal_measureReal hfin]
  exact (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hδ).ne')
    (.inl ENNReal.ofReal_ne_top)).2 h

/-- The criterion implies that the matrix coefficients of smooth linear forms are square-integrable
modulo the centre. -/
private theorem SatisfiesStrictCasselmanCriterion.memLp_normCoeffMod [Nonempty m]
    (h : ρ.SatisfiesStrictCasselmanCriterion)
    (hω : HasIotaUnitaryCentralCharacter (RingHom.id ℂ) ρ (Subgroup.center (GL m F)).subtype)
    {l : Dual ℂ V} (hl : l ∈ ρ.dual.smoothVectors) (v : V) :
    MemLp (hω.normCoeffMod l v) 2 μ := by
  have := h.toIsAdmissible
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := m))
  let e : m ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨π, hπ⟩ : ∃ π : Fˣ, algebraMap 𝒪[F] F ϖ = π :=
    ⟨Units.mk0 _ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective 𝒪[F] F)).2 hϖ.ne_zero), rfl⟩
  have hcone := prod_gen_pow_mem_blockNegativeCone e (π := π) <|
    hπ ▸ (normalizedAbsoluteValue_lt_one_iff _).2 (Valuation.integer.v_irreducible_lt_one hϖ)
  obtain ⟨L, W, hL, hW, hLW⟩ := exists_finset_norm_sq_matrixCoefficient_le (RingHom.id ℂ)
    (HeckeRing.GLn.isCompact_integralGL_integer F m) hl (IsSmooth.mem_smoothVectors (ρ := ρ) v)
  obtain ⟨r, hr, hrU⟩ := (hasBasis_nhds_one_map_ker_map_quotientMk m F).mem_iff.1
    ((eventually_forall_apply_eq_of_mem_smoothVectors hL).and
      (eventually_forall_apply_eq_of_mem_smoothVectors hW))
  let t (c : Fin n → ℕ) : GL m F := blockScalar e (∏ j, gen π j ^ c j)
  have hcont := hω.continuous_normCoeffMod l v
  refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 ?_
  refine integrable_of_summable_mul_measure (hcont.pow 2).aestronglyMeasurable
    (S := fun c ↦ QuotientGroup.mk '' doubleCoset (t c) (HeckeRing.GLn.integralGL 𝒪[F] F m)
      (HeckeRing.GLn.integralGL 𝒪[F] F m))
    (B := fun c ↦ ∑ p ∈ L ×ˢ W, ‖ρ.matrixCoefficient p.1 p.2 (t c)‖ ^ 2)
    ?_ (fun c ↦ ?_) (fun c ↦ measure_image_mk_doubleCoset_integralGL_le e hr (hcone c)) ?_
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    induction x using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨c, z, hz, x, hx, rfl⟩ := exists_mem_doubleCoset_diagGL_prod_pow_mul_center e hϖ hπ g
      rw [← coe_blockScalar_prod_gen_pow] at hx
      exact Set.mem_iUnion.2 ⟨c, x, hx, QuotientGroup.eq.2 (by simpa using hz)⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using hLW (t c) x hx
  · simp only [Finset.sum_mul]
    refine summable_sum fun p hp ↦ ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    have hv : p.2 ∈ invariants (ρ.comp (level F m r).subtype) := fun g ↦ (hrU g.property).2 _ hp2
    refine ((summable_norm_sq_apply_invariantsUOperator h e hϖ hπ hcone hr
      (p.1 ∘ₗ Submodule.subtype _) ⟨p.2, hv⟩).mul_left
        ((level F m r).relIndex (HeckeRing.GLn.integralGL 𝒪[F] F m) *
          μ.real (QuotientGroup.mk ''
            (HeckeRing.GLn.integralGL 𝒪[F] F m : Set (GL m F))))).congr fun c ↦ ?_
    rw [ρ.matrixCoefficient_eq_apply_uOperator (level F m r) (hasUnitProOrder_level r)
      (fun g ↦ (hrU g.property).1 _ hp1), LinearMap.comp_apply, Submodule.subtype_apply,
      coe_invariantsUOperator_apply]
    ring

/-- **Casselman's criterion** for `GL m F` over a nonarchimedean local field `F`. A complex
representation is square-integrable modulo the centre, for a Haar measure on the quotient by the
centre, if and only if it is admissible with unitary central character and every exponent `χ` along
every ranking of the indices satisfies `|χ a| < δ_P(a) ^ (1/2)` on the negative cone, away from the
elements which are compact modulo the centre. -/
theorem isIotaSquareIntegrableMod_center_iff_satisfiesStrictCasselmanCriterion :
    IsIotaSquareIntegrableMod (RingHom.id ℂ) ρ (Subgroup.center (GL m F)) μ ↔
      ρ.SatisfiesStrictCasselmanCriterion := by
  refine ⟨fun h ↦ h.satisfiesStrictCasselmanCriterion, fun h ↦ ?_⟩
  have := h.toIsAdmissible
  have hω := hasIotaUnitaryCentralCharacter_center_iff.2 h.hasIotaUnitaryCentralCharacter
  cases isEmpty_or_nonempty m with
  | inl _ => exact isIotaSquareIntegrableMod_iff_of_compactSpace.2 ⟨‹_›, hω⟩
  | inr _ =>
    exact hω.isIotaSquareIntegrableMod_iff.2 fun l hl v ↦ h.memLp_normCoeffMod hω hl v

/-- A representation of `GL m F` which is square-integrable modulo the centre is tempered. -/
theorem IsIotaSquareIntegrableMod.isTempered
    (h : IsIotaSquareIntegrableMod (RingHom.id ℂ) ρ (Subgroup.center (GL m F)) μ) :
    ρ.IsTempered :=
  (isIotaSquareIntegrableMod_center_iff_satisfiesStrictCasselmanCriterion.1 h).isTempered

end Representation
