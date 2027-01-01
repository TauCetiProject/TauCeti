/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.SquareIntegrable.Basic
public import TauCeti.RepresentationTheory.Smooth.Tempered.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Analysis.Normed.Algebra.CommutingPowers
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DoubleCoset
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.NumberTheory.HeckeRing.CosetSystem.Volume
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.LocalField.Haar.CongruenceIndex
import TauCeti.RepresentationTheory.Smooth.Jacquet.ExponentEigenvalue
import TauCeti.RepresentationTheory.Smooth.SquareIntegrable.DoubleCoset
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
  `δ_P(a) ^ (-k)`. If the coefficient is square-integrable, the geometric series with ratio
  `|χ a|² / δ_P(a)` converges.
* Conversely, by the Cartan decomposition `GL m F` is covered modulo the centre by the double cosets
  of `GL m 𝒪[F]` of the products `∏ t_j ^ c_j`, where `t_j = diag(ϖ, …, ϖ, 1, …, 1)` with `j + 1`
  entries `ϖ`. On each of them a matrix coefficient is bounded by finitely many values of
  `l (∏ U_{t_j} ^ c_j v)`. The eigenvalues of `U_{t_j}` are `0` or values of exponents along the
  maximal parabolic subgroup of `t_j`, so the criterion bounds them by `δ(t_j) ^ (1/2)`, and the sum
  over all `c` converges.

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

/-! ### The Cartan decomposition modulo the centre -/

variable {n : ℕ}

/-- The differences of consecutive values of `c` from `k` onwards add up to `c k` minus the last
value. -/
private theorem sum_ite_le_castSucc_sub (c : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    ∑ j : Fin n, (if k ≤ j.castSucc then c j.castSucc - c j.succ else 0) =
      c k - c (Fin.last n) := by
  have h := Fin.sum_filter_castSucc_lt_succ_sub_castSucc (fun i ↦ -c i) k
  have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.castSucc < k)
    fun j ↦ c j.castSucc - c j.succ
  rw [Fin.sum_univ_castSucc_sub_succ] at h1
  simp only [neg_sub_neg, not_lt] at h h1
  rw [← Finset.sum_filter]
  linarith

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
    gen ϖ j k = ϖ ^ (if k ≤ j.castSucc then (1 : ℤ) else 0) := by
  unfold gen step
  split_ifs <;> simp [*]

variable [Fintype m] [DecidableEq m]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **The Cartan decomposition modulo the centre.** Every `g ∈ GL m F` is the product of a central
element and an element of the double coset of `∏ t_j ^ c_j` under `GL m 𝒪[F]`, for some natural
numbers `c_j`, where `t_j` is the block-scalar matrix of `gen π j`. -/
private theorem exists_mem_doubleCoset_mul_center (e : m ≃ Fin (n + 1)) {ϖ : 𝒪[F]}
    (hϖ : Irreducible ϖ) {π : Fˣ} (hπ : algebraMap 𝒪[F] F ϖ = π) (g : GL m F) :
    ∃ c : Fin n → ℕ, ∃ z ∈ Subgroup.center (GL m F), ∃ x ∈ doubleCoset
      (blockScalar e (∏ j, gen π j ^ c j) : GL m F)
      (GeneralLinearGroup.map (n := m) (algebraMap 𝒪[F] F)).range
      (GeneralLinearGroup.map (n := m) (algebraMap 𝒪[F] F)).range, g = x * z := by
  let e' : m ≃ Fin (n + 1) := e.trans Fin.revPerm
  obtain ⟨a, ha, hg⟩ := exists_monotone_mem_doubleCoset_diagGL_zpow hϖ hπ
    (GeneralLinearGroup.reindex F e' g)
  have hg' := GeneralLinearGroup.reindex_mem_doubleCoset_diagonal e'.symm _ hg
  rw [← GeneralLinearGroup.symm_reindex, MulEquiv.symm_apply_apply] at hg'
  let c : Fin (n + 1) → ℤ := fun k ↦ a k.rev
  have hc (j : Fin n) : 0 ≤ c j.castSucc - c j.succ :=
    sub_nonneg.2 (ha (Fin.rev_le_rev.2 (Fin.castSucc_le_succ j)))
  let z := GeneralLinearGroup.scalar m (π ^ c (Fin.last n))
  have hz : z ∈ Subgroup.center (GL m F) :=
    GeneralLinearGroup.center_eq_range_scalar.ge ⟨_, rfl⟩
  have hprod (k : Fin (n + 1)) : (∏ j, gen π j ^ (c j.castSucc - c j.succ).toNat) k *
      π ^ c (Fin.last n) = π ^ c k := by
    rw [Finset.prod_apply]
    simp only [Pi.pow_apply, gen_apply, ← zpow_natCast, ← _root_.zpow_mul,
      Int.toNat_of_nonneg (hc _)]
    rw [Finset.prod_zpow_eq_zpow_sum, ← _root_.zpow_add, ← sub_add_cancel (c k) (c (Fin.last n)),
      ← sum_ite_le_castSucc_sub]
    simp only [ite_mul, one_mul, zero_mul]
  have ht : GeneralLinearGroup.diagonal ((fun i ↦ π ^ a i) ∘ e'.symm.symm) =
      (blockScalar e (∏ j, gen π j ^ (c j.castSucc - c j.succ).toNat) : GL m F) * z := by
    have hz' : z = GeneralLinearGroup.diagonal fun _ ↦ π ^ c (Fin.last n) := (diagGL_const _).symm
    rw [coe_blockScalar, hz', ← map_mul]
    congr 1
    funext i
    -- `e'.symm.symm i` is `(e i).rev`, and `c` is `a` composed with `Fin.rev`.
    exact (hprod (e i)).symm
  obtain ⟨k, hk, k', hk', h⟩ := mem_doubleCoset.1 hg'
  refine ⟨fun j ↦ (c j.castSucc - c j.succ).toNat, z, hz, k * _ * k',
    mem_doubleCoset.2 ⟨k, hk, k', hk', rfl⟩, ?_⟩
  rw [h, ht]
  simp only [mul_assoc]
  rw [Subgroup.mem_center_iff.1 hz]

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

private theorem inv_mul_mul_mem_comap_level {α : Type*} [LinearOrder α] {b : m → α} (r : ℕ)
    (a : α → Fˣ) : ∀ x ∈ (level F m r).comap (leviSubgroup b F).subtype,
      (⟨blockScalar b a, blockScalar_mem_leviSubgroup a⟩ : leviSubgroup b F)⁻¹ * x *
        ⟨blockScalar b a, blockScalar_mem_leviSubgroup a⟩ ∈
          (level F m r).comap (leviSubgroup b F).subtype := fun x hx ↦ by
  have h : Commute (⟨blockScalar b a, blockScalar_mem_leviSubgroup a⟩ : leviSubgroup b F) x :=
    Subtype.ext (commute_blockScalar a x.property).eq
  rwa [mul_assoc, ← h.eq, inv_mul_cancel_left]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL m F) V}

private theorem finiteDimensional_invariants_level [IsAdmissible ρ] (r : ℕ) :
    FiniteDimensional ℂ (invariants (ρ.comp (level F m r).subtype)) :=
  IsAdmissible.finite_invariants (ρ := ρ) ⟨level F m r, isOpen_map_ker_map_quotientMk r⟩
    (isCompact_map_ker_map_quotientMk r)

/-- The modulus is less than `1` on the negative cone, away from the elements which are compact
modulo the centre. -/
private theorem blockScalarModulus_lt_one_of_notMem {α : Type*} [LinearOrder α] {b : m → α}
    {a : α → Fˣ} (ha : a ∈ blockNegativeCone F b) (ha' : a ∉ blockCompactModCenter F b) :
    blockScalarModulus F b a < 1 := by
  rw [mem_blockCompactModCenter_iff] at ha'
  push Not at ha'
  obtain ⟨i, j, hij⟩ := ha'
  rcases lt_trichotomy (b i) (b j) with h | h | h
  · exact blockScalarModulus_lt_one ha h ((mem_blockNegativeCone_iff.1 ha i j h).lt_of_ne hij)
  · exact absurd (by rw [h]) hij
  · exact blockScalarModulus_lt_one ha h ((mem_blockNegativeCone_iff.1 ha j i h).lt_of_ne hij.symm)

/-! ### The generators of the negative cone -/

private theorem normalizedAbsoluteValue_lt_one {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {π : Fˣ}
    (hπ : algebraMap 𝒪[F] F ϖ = π) : normalizedAbsoluteValue F (π : F) < 1 := by
  rw [← hπ, Algebra.algebraMap_ofSubsemiring_apply, normalizedAbsoluteValue_irreducible hϖ]
  exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 Finite.one_lt_card)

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
  have hπ1 := normalizedAbsoluteValue_lt_one hϖ hπ
  -- The generator is the two-block element `(π, 1)` along the coarser ranking `step j ∘ e`.
  have hgen : (blockScalar e (gen π j) : GL m F) = blockScalar (step j ∘ e) ![π, 1] := by
    rw [coe_blockScalar, coe_blockScalar]
    simp only [gen, Function.comp_apply]
  rw [gen, blockScalarModulus_comp_of_monotone (monotone_step j)]
  rcases eq_or_ne c 0 with rfl | hc0
  · simpa using blockScalarModulus_pos (F := F) (b := step j ∘ e) ![π, 1]
  have hstrict : (level F m r).IsStrictlyPositive (unitriangularSubgroup (step j ∘ e) F)
      (unitriangularSubgroup (toDual ∘ step j ∘ e) F) (leviSubgroup (step j ∘ e) F).subtype
      ⟨blockScalar (step j ∘ e) ![π, 1], blockScalar_mem_leviSubgroup _⟩ := by
    have h1 := isStrictlyPositive_blockCocharacter (b := step j ∘ e) hπ0 (ϖ := π) hπ
      (a := ![1, 0]) (fun x _ y _ hxy ↦ by fin_cases x <;> fin_cases y <;> simp at hxy ⊢) r
    have h2 : (![π, 1] : Fin 2 → Fˣ) = fun x ↦ π ^ (![1, 0] : Fin 2 → ℤ) x := by
      ext x
      fin_cases x <;> simp
    simpa only [h2, coe_blockScalar_zpow] using h1
  rw [hgen] at hc
  obtain ⟨χ, hχ, rfl⟩ := exists_isBlockExponent_of_hasEigenvalue_invariantsUOperator
    (isOpen_map_ker_map_quotientMk r) (hasUnitProOrder_level r)
    (hasIwahoriFactorization_level _ hr) hstrict hc0 hc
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
  · rw [ite_eq_right h, zpow_zero, Units.val_one, map_one]
    split_ifs
    · rw [zpow_one]
      exact hπ.le
    · rw [zpow_zero, Units.val_one, map_one]

/-- The criterion implies that the squares of the coefficients `l (U_t v)`, divided by the modulus
of `t`, are summable over the products `t` of powers of the generators. -/
private theorem summable_norm_sq_apply_invariantsUOperator
    (h : ρ.SatisfiesStrictCasselmanCriterion) (e : m ≃ Fin (n + 1)) {ϖ : 𝒪[F]}
    (hϖ : Irreducible ϖ) {π : Fˣ} (hπ : algebraMap 𝒪[F] F ϖ = π) {r : ℕ} (hr : r ≠ 0) [IsSmooth ρ]
    (l : Dual ℂ (invariants (ρ.comp (level F m r).subtype)))
    (v : invariants (ρ.comp (level F m r).subtype)) :
    Summable fun c : Fin n → ℕ ↦ (blockScalarModulus F e (∏ j, gen π j ^ c j) : ℝ)⁻¹ *
      ‖l (ρ.invariantsUOperator (level F m r) (hasUnitProOrder_level r)
        (blockScalar e (∏ j, gen π j ^ c j)) v)‖ ^ 2 := by
  have := h.toIsAdmissible
  have := finiteDimensional_invariants_level (ρ := ρ) r
  have hcone := prod_gen_pow_mem_blockNegativeCone e (normalizedAbsoluteValue_lt_one hϖ hπ)
  have hf := hasIwahoriFactorization_level (F := F) e hr
  let Φ : Multiplicative (Fin n → ℕ) →* End ℂ (invariants (ρ.comp (level F m r).subtype)) :=
    { toFun c := ρ.invariantsUOperator (level F m r) (hasUnitProOrder_level r)
        (blockScalar e (∏ j, gen π j ^ c.toAdd j))
      map_one' := by simp
      map_mul' c c' := by
        have h1 := ρ.invariantsUOperator_mul_of_mem_positiveSubmonoid (hasUnitProOrder_level r) hf
          (blockScalar_mem_positiveSubmonoid (hcone c.toAdd) r)
          (blockScalar_mem_positiveSubmonoid (hcone c'.toAdd) r) (inv_mul_mul_mem_comap_level r _)
        refine Eq.trans ?_ h1.symm
        simp only [toAdd_mul, Pi.add_apply, pow_add, Finset.prod_mul_distrib, map_mul]
        -- The inclusion of the Levi subgroup is multiplicative by definition.
        rfl }
  have hΦ := summable_inv_prod_pow_mul_norm_apply_sq Φ
    (d := fun j ↦ (blockScalarModulus F e (gen π j) : ℝ))
    (fun j c hc ↦
      norm_sq_lt_of_hasEigenvalue h e hϖ hπ hr j (by
        convert hc using 3
        simp [Φ, Pi.single_apply, pow_ite, Finset.prod_ite_eq'])) l v
  refine hΦ.congr fun c ↦ ?_
  have hδ : (blockScalarModulus F e (∏ j, gen π j ^ c j) : ℝ) =
      ∏ j, (blockScalarModulus F e (gen π j) : ℝ) ^ c j := by
    rw [map_prod, ← NNRat.coe_castHom, map_prod]
    simp only [map_pow]
  rw [hδ]
  rfl

/-! ### Square-integrability implies the criterion -/

variable [MeasurableSpace (GL m F)] {μ : Measure (GL m F ⧸ Subgroup.center (GL m F))}
  [μ.IsHaarMeasure]

private theorem measureReal_image_mk_level_pos (r : ℕ) :
    0 < μ.real (QuotientGroup.mk '' (level F m r : Set (GL m F))) := by
  refine ENNReal.toReal_pos ?_ ?_
  · exact ((QuotientGroup.isOpenMap_coe _ (isOpen_map_ker_map_quotientMk r)).measure_pos μ
      ⟨1, 1, one_mem _, rfl⟩).ne'
  · exact ((isCompact_map_ker_map_quotientMk r).image QuotientGroup.continuous_mk).measure_lt_top.ne

variable [BorelSpace (GL m F ⧸ Subgroup.center (GL m F))]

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
      exact_mod_cast blockScalarModulus_lt_one_of_notMem ha ha'
    have hlt := norm_sq_mul_lt_one_of_memLp h.hasIotaUnitaryCentralCharacter
      (fun l hl v ↦ h.memLp hl v) (isOpen_map_ker_map_quotientMk r) (hasUnitProOrder_level r) hu.2
      (g := blockScalar b a) (c := χ a) (q := (blockScalarModulus F b a : ℝ)⁻¹) (fun k ↦ ?_)
      ((one_lt_inv₀ hδ).2 hδ1) (measureReal_image_mk_level_pos r) fun k ↦ ?_
    · rwa [← div_eq_mul_inv, div_lt_one hδ] at hlt
    · have hk := ρ.invariantsUOperator_pow_of_mem_positiveSubmonoid (hasUnitProOrder_level r) hf
        hpos (inv_mul_mul_mem_comap_level r a) k
      rw [map_pow] at hk
      exact (LinearMap.congr_fun hk u).symm.trans (hu.pow_apply k)
    · have hk := congrArg ENNReal.toReal
        (blockScalarModulus_mul_measure_image_mk_doubleCoset μ (pow_mem ha k) hr)
      rw [ENNReal.toReal_mul, map_pow, map_pow, Subgroup.coe_pow] at hk
      simp only [NNRat.cast_pow, ENNReal.coe_pow, ENNReal.toReal_pow, ENNReal.coe_toReal] at hk
      rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero k hδ.ne')]
      exact_mod_cast hk

/-! ### The criterion implies square-integrability -/

/-- Modulo the centre, the volume of the double coset of `t` under `GL m 𝒪[F]` is at most a constant
times the inverse of the modulus of `t`, for `t` in the negative cone. -/
private theorem measure_image_mk_doubleCoset_integralGL_le (e : m ≃ Fin (n + 1)) {r : ℕ}
    (hr : r ≠ 0) {a : Fin (n + 1) → Fˣ} (ha : a ∈ blockNegativeCone F e) :
    μ (QuotientGroup.mk '' doubleCoset (blockScalar e a : GL m F)
      (HeckeRing.GLn.integralGL 𝒪[F] F m) (HeckeRing.GLn.integralGL 𝒪[F] F m)) ≤
    ENNReal.ofReal ((level F m r).relIndex (HeckeRing.GLn.integralGL 𝒪[F] F m) *
      μ.real (QuotientGroup.mk '' (HeckeRing.GLn.integralGL 𝒪[F] F m : Set (GL m F))) *
        (blockScalarModulus F e a : ℝ)⁻¹) := by
  have hK₀ := HeckeRing.GLn.isCompact_integralGL_integer F m
  have hle := Subgroup.relIndex_conjAct_smul_sup_le (Z := Subgroup.center (GL m F))
    (isOpen_map_ker_map_quotientMk (I := m) (F := F) r) (Subgroup.map_le_range _ _) hK₀
    (blockScalar e a : GL m F)
  have hfin : μ (QuotientGroup.mk '' (HeckeRing.GLn.integralGL 𝒪[F] F m : Set (GL m F))) ≠ ⊤ :=
    (hK₀.image QuotientGroup.continuous_mk).measure_lt_top.ne
  have hδ : ((blockScalarModulus F e a : ℝ))⁻¹ =
      (ConjAct.toConjAct (blockScalar e a : GL m F) • level F m r).relIndex (level F m r) :=
    inv_eq_of_mul_eq_one_right (by exact_mod_cast blockScalarModulus_mul_relIndex ha hr)
  rw [QuotientGroup.measure_image_mk_doubleCoset (HeckeRing.GLn.isOpen_integralGL_integer F m) hK₀,
    hδ, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_right_comm, ← Nat.cast_mul, mul_comm (Subgroup.relIndex _ _) (Subgroup.relIndex _ _)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hle) measureReal_nonneg

/-- The criterion implies that the matrix coefficients are square-integrable modulo the centre. -/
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
  have hK₀ := HeckeRing.GLn.isCompact_integralGL_integer F m
  obtain ⟨L, W, hL, hLW⟩ := exists_finset_norm_sq_matrixCoefficient_le hK₀ hl v
  obtain ⟨r, hr, hrU⟩ := (hasBasis_nhds_one_map_ker_map_quotientMk m F).mem_iff.1
    ((eventually_forall_apply_eq_of_mem_smoothVectors hL).and
      (eventually_forall_apply_eq_of_mem_smoothVectors (ρ := ρ) (W := W)
        fun v _ ↦ IsSmooth.mem_smoothVectors v))
  let t (c : Fin n → ℕ) : GL m F := blockScalar e (∏ j, gen π j ^ c j)
  have hcont := hω.continuous_normCoeffMod l v
  refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 ?_
  refine integrable_of_summable_mul_measure (hcont.pow 2).aestronglyMeasurable
    (S := fun c ↦ QuotientGroup.mk '' doubleCoset (t c) (HeckeRing.GLn.integralGL 𝒪[F] F m)
      (HeckeRing.GLn.integralGL 𝒪[F] F m))
    (B := fun c ↦ ∑ p ∈ L ×ˢ W, ‖ρ.matrixCoefficient p.1 p.2 (t c)‖ ^ 2)
    ?_ (fun c ↦ ?_)
    (fun c ↦ measure_image_mk_doubleCoset_integralGL_le e hr
      (prod_gen_pow_mem_blockNegativeCone e (normalizedAbsoluteValue_lt_one hϖ hπ) c)) ?_
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    induction x using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨c, z, hz, x, hx, rfl⟩ := exists_mem_doubleCoset_mul_center e hϖ hπ g
      exact Set.mem_iUnion.2 ⟨c, x, hx, QuotientGroup.eq.2 (by simpa using hz)⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using hLW (t c) x hx
  · simp only [Finset.sum_mul]
    refine summable_sum fun p hp ↦ ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    have hv : p.2 ∈ invariants (ρ.comp (level F m r).subtype) := fun g ↦ (hrU g.property).2 _ hp2
    refine ((summable_norm_sq_apply_invariantsUOperator h e hϖ hπ hr
      (p.1 ∘ₗ Submodule.subtype _) ⟨p.2, hv⟩).mul_left
        ((level F m r).relIndex (HeckeRing.GLn.integralGL 𝒪[F] F m) *
          μ.real (QuotientGroup.mk ''
            (HeckeRing.GLn.integralGL 𝒪[F] F m : Set (GL m F))))).congr fun c ↦ ?_
    rw [matrixCoefficient_eq_apply_uOperator (hasUnitProOrder_level r)
      (fun g hg ↦ (hrU hg).1 _ hp1), LinearMap.comp_apply, Submodule.subtype_apply,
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
