/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.IwahoriFactorization
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.Topology.Algebra.Group.IwahoriFactorization
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.Order.Pi
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# Principal congruence subgroups of `GL_n` over a discretely valued field

Let `F` be a discretely valued field with valuation ring `𝒪[F]`. The images in `GL_m(F)` of the
principal congruence subgroups of `GL_m(𝒪[F])` of level `𝓂[F] ^ r` are open and form a neighbourhood
basis of `1`, and they are compact if `F` is a nonarchimedean local field. For `r ≥ 1` they have
Iwahori factorizations with respect to the standard parabolic subgroups
(`TauCeti.hasIwahoriFactorization_map_ker_map_quotientMk`). If `ϖ ≠ 0` lies in `𝓂[F]`, for
instance if `ϖ` is a uniformizer, and `a` is strictly antitone on the blocks, the block-central
cocharacter `ν_a(ϖ)` is strictly positive for them. So for every standard parabolic subgroup the
centre of the Levi subgroup contains an element that is strictly positive for all of them.

## Main results

* `TauCeti.hasBasis_nhds_one_map_ker_map_quotientMk`: the neighbourhood basis.
* `TauCeti.isOpen_map_ker_map_quotientMk`, `TauCeti.isCompact_map_ker_map_quotientMk`: these
  subgroups are open, and compact over a nonarchimedean local field.
* `TauCeti.exists_blockCocharacter_nsmul_mul_mul_inv_mem_map_ker`: conjugation by multiples of a
  strictly antitone cocharacter contracts block unitriangular matrices.
* `TauCeti.isStrictlyPositive_blockCocharacter`: strictly positive cocharacters.
* `TauCeti.isStrictlyPositive_blockCocharacter_map_iwahori`: these cocharacters are also strictly
  positive for the Iwahori subgroup, if the ranking of the indices is monotone.
* `TauCeti.exists_mem_center_leviSubgroup_forall_isStrictlyPositive`: a strictly positive element in
  the centre of the Levi subgroup, for every ranking of the indices.
* `TauCeti.exists_mem_center_leviSubgroup_isStrictlyPositive_map_iwahori`: such an element of
  determinant `1` for the Iwahori subgroup, for every monotone ranking.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4.
-/

public section

open Filter Matrix OrderDual Topology ValuativeRel

namespace TauCeti

variable {I β F : Type*} [Fintype I] [DecidableEq I] [LinearOrder β] [Field F] [ValuativeRel F]
  [TopologicalSpace F]

section DiscretelyValued

variable [IsValuativeTopology F] [IsDiscreteValuationRing 𝒪[F]]

variable (F I) in
/-- The principal congruence subgroups of level `𝓂[F] ^ r`, for `r ≥ 1`, form a basis of
neighbourhoods of `1` in `GL_m(F)`. -/
theorem hasBasis_nhds_one_map_ker_map_quotientMk :
    (𝓝 (1 : GL I F)).HasBasis (fun r : ℕ ↦ r ≠ 0) fun r ↦
      ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) : Set (GL I F)) := by
  have he : IsOpenEmbedding (GeneralLinearGroup.map (n := I) (algebraMap 𝒪[F] F)) :=
    IsOpenEmbedding.generalLinearGroup_map isOpenEmbedding_ofId_integer
  have h₀ := (isAdic_maximalIdeal F).hasBasis_nhds_zero
  have h := (GeneralLinear.hasBasis_nhds_one_ker_map_quotientMk I h₀).map
    (GeneralLinearGroup.map (algebraMap 𝒪[F] F))
  rw [he.map_nhds_eq, map_one] at h
  simp only [← Subgroup.coe_map] at h
  exact h.to_hasBasis
    (fun r _ ↦ ⟨r + 1, r.succ_ne_zero, SetLike.coe_subset_coe.2 <| Subgroup.map_mono <|
      GeneralLinearGroup.ker_map_quotientMk_mono (Ideal.pow_le_pow_right r.le_succ)⟩)
    fun r _ ↦ ⟨r, trivial, subset_rfl⟩

/-- The principal congruence subgroups of `GL_m(F)` are open. -/
theorem isOpen_map_ker_map_quotientMk (r : ℕ) :
    IsOpen ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) : Set (GL I F)) :=
  Subgroup.isOpen_of_mem_nhds _ <| mem_of_superset
    ((hasBasis_nhds_one_map_ker_map_quotientMk I F).mem_of_mem r.succ_ne_zero)
    (SetLike.coe_subset_coe.2 <| Subgroup.map_mono <|
      GeneralLinearGroup.ker_map_quotientMk_mono (Ideal.pow_le_pow_right r.le_succ))

/-- Let `ϖ ≠ 0` lie in the maximal ideal and let `a` be strictly antitone on the values of `b`. Then
conjugation by `ν_{n a}(ϖ)`, for some `n`, carries a given block unitriangular matrix into the
principal congruence subgroup of level `𝓂[F] ^ r`. -/
theorem exists_blockCocharacter_nsmul_mul_mul_inv_mem_map_ker {b : I → β} {π : 𝒪[F]}
    (hπ : π ∈ 𝓂[F]) {ϖ : Fˣ} (hϖ : (π : F) = ϖ) {a : β → ℤ}
    (ha : StrictAntiOn a (Set.range b)) (r : ℕ) {u : GL I F}
    (hu : u ∈ unitriangularSubgroup b F) :
    ∃ n : ℕ, blockCocharacter b ϖ (n • a) * u * (blockCocharacter b ϖ (n • a))⁻¹ ∈
      (GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) := by
  -- For large `n` all the products `ϖ ^ n * u i j` lie in the image of `𝓂[F] ^ r`.
  have hJ : algebraMap 𝒪[F] F '' ((𝓂[F] ^ r : Ideal 𝒪[F]) : Set 𝒪[F]) ∈ 𝓝 (0 : F) := by
    rw [Algebra.coe_algebraMap_ofSubsemiring]
    exact (hasBasis_nhds_zero_maximalIdeal_pow F).mem_of_mem trivial
  have hev (x : F) : ∀ᶠ k : ℕ in atTop, (ϖ : F) ^ k * x ∈
      algebraMap 𝒪[F] F '' ((𝓂[F] ^ r : Ideal 𝒪[F]) : Set 𝒪[F]) := by
    have hπ₀ : IsTopologicallyNilpotent (π : F) :=
      ((isAdic_maximalIdeal F).isTopologicallyNilpotent_of_mem hπ).map (φ := 𝒪[F].subtype)
        continuous_subtypeVal
    have h : Tendsto (fun k : ℕ ↦ (π : F) ^ k * x) atTop (𝓝 0) := by
      simpa using hπ₀.mul_const x
    rw [← hϖ]
    exact h hJ
  obtain ⟨n, hn⟩ := eventually_atTop.1 <|
    eventually_all.2 fun i : I ↦ eventually_all.2 fun j : I ↦ hev (u i j)
  refine ⟨n, (mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup
    (blockCocharacter_mul_mul_inv_mem_unitriangularSubgroup ϖ _ hu)).2 fun i j hij ↦ ?_⟩
  -- Conjugation multiplies the entry `u i j` by `ϖ ^ k` for some `k ≥ n`.
  have hle := ha.natCast_le_nsmul_sub_nsmul n ⟨i, rfl⟩ ⟨j, rfl⟩ hij
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (n.cast_nonneg.trans hle)
  rw [Units.val_mul, Units.val_mul, blockCocharacter_mul_mul_inv_apply, hk, zpow_natCast,
    Units.val_pow_eq_pow_val]
  exact hn k (Int.ofNat_le.1 (hk ▸ hle)) i j

/-- **Strictly positive elements of `GL_m(F)`.** Let `ϖ ≠ 0` lie in the maximal ideal, for instance
a uniformizer, and let `a` be strictly antitone on the values of `b`. Then the block-central
cocharacter `ν_a(ϖ)` is strictly positive for the principal congruence subgroups. -/
theorem isStrictlyPositive_blockCocharacter {b : I → β} {π : 𝒪[F]}
    (hπ : π ∈ 𝓂[F]) {ϖ : Fˣ} (hϖ : (π : F) = ϖ) {a : β → ℤ}
    (ha : StrictAntiOn a (Set.range b)) (r : ℕ) :
    ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).IsStrictlyPositive (unitriangularSubgroup b F)
        (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype
        ⟨blockCocharacter b ϖ a, blockCocharacter_mem_leviSubgroup ϖ a⟩ where
  mem_positiveSubmonoid := blockCocharacter_mem_positiveSubmonoid
    ((Algebra.algebraMap_ofSubsemiring_apply 𝒪[F] π).trans hϖ) ha.antitoneOn
  exists_pow_mul_mul_inv_mem u hu := by
    obtain ⟨n, hn⟩ := exists_blockCocharacter_nsmul_mul_mul_inv_mem_map_ker hπ hϖ ha r hu
    refine ⟨n, ?_⟩
    rw [Subgroup.subtype_apply, ← blockCocharacter_nsmul]
    exact ⟨hn, blockCocharacter_mul_mul_inv_mem_unitriangularSubgroup ϖ _ hu⟩
  exists_inv_pow_mul_mul_mem V hV := by
    obtain ⟨n, -, hn⟩ := (hasBasis_nhds_one_map_ker_map_quotientMk I F).mem_iff.1 hV
    refine ⟨n, fun u hu ↦ hn ?_⟩
    -- The inverse of `ν_{n a}(ϖ)` raises the level of block lower unitriangular matrices by `n`.
    have hle : Ideal.span {π ^ n} * 𝓂[F] ^ r ≤ 𝓂[F] ^ n :=
      Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_pow hπ n))
    have h := inv_blockCocharacter_mul_mul_mem_map_ker
      ((Algebra.algebraMap_ofSubsemiring_apply 𝒪[F] π).trans hϖ)
      (fun i j ↦ ha.natCast_le_nsmul_sub_nsmul n ⟨i, rfl⟩ ⟨j, rfl⟩) hu.2 hu.1
    rw [blockCocharacter_nsmul] at h
    exact Subgroup.map_mono (GeneralLinearGroup.ker_map_quotientMk_mono hle) h

/-- **Strictly positive elements for the Iwahori subgroup.** Let `b` be monotone, let `ϖ ≠ 0` lie in
the maximal ideal, for instance a uniformizer, and let `a` be strictly antitone on the values of
`b`. Then the block-central cocharacter `ν_a(ϖ)` is strictly positive for the Iwahori subgroup of
`GL_m(F)`. -/
theorem isStrictlyPositive_blockCocharacter_map_iwahori {I : Type*} [Fintype I] [LinearOrder I]
    {b : I → β} (hb : Monotone b) {π : 𝒪[F]} (hπ : π ∈ 𝓂[F]) {ϖ : Fˣ} (hϖ : (π : F) = ϖ) {a : β → ℤ}
    (ha : StrictAntiOn a (Set.range b)) :
    ((iwahori I 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).IsStrictlyPositive
      (unitriangularSubgroup b F) (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype
        ⟨blockCocharacter b ϖ a, blockCocharacter_mem_leviSubgroup ϖ a⟩ := by
  -- On the block upper unitriangular matrices the Iwahori subgroup agrees with the principal
  -- congruence subgroup of level `0`, and on the block lower unitriangular ones with that of
  -- level `1`.
  have h₀ := isStrictlyPositive_blockCocharacter hπ hϖ ha 0
  have h₁ := isStrictlyPositive_blockCocharacter hπ hϖ ha 1
  rw [pow_zero, Ideal.one_eq_top] at h₀
  rw [pow_one] at h₁
  have hN := map_upperTriangularCongruenceSubgroup_inf_unitriangularSubgroup
    (L := F) (J := 𝓂[F]) hb
  have hN' := map_upperTriangularCongruenceSubgroup_inf_unitriangularSubgroup_toDual
    (L := F) (J := 𝓂[F]) hb
  refine ⟨Subgroup.mem_positiveSubmonoid_iff.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [iwahori]
  · rw [hN]
    exact (Subgroup.mem_positiveSubmonoid_iff.1 h₀.mem_positiveSubmonoid).1
  · rw [hN']
    exact (Subgroup.mem_positiveSubmonoid_iff.1 h₁.mem_positiveSubmonoid).2
  · rw [hN]
    exact h₀.exists_pow_mul_mul_inv_mem
  · rw [hN']
    exact h₁.exists_inv_pow_mul_mul_mem

variable (F) in
/-- **Strictly positive central elements.** For every ranking `b` of the indices, the centre of the
block diagonal Levi subgroup of `GL_m(F)` contains an element that is strictly positive for all the
principal congruence subgroups. -/
theorem exists_mem_center_leviSubgroup_forall_isStrictlyPositive (b : I → β) :
    ∃ a ∈ Subgroup.center (leviSubgroup b F), ∀ r : ℕ,
      ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).IsStrictlyPositive (unitriangularSubgroup b F)
          (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype a := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨a, ha, -⟩ := exists_strictAntiOn_range_sum_eq_zero b
  let ϖ : Fˣ := Units.mk0 (π : F) (by simpa using hπ.ne_zero)
  exact ⟨_, blockCocharacter_mem_center_leviSubgroup ϖ a,
    isStrictlyPositive_blockCocharacter ((IsLocalRing.mem_maximalIdeal _).2 hπ.not_isUnit) rfl ha⟩

variable (F) in
/-- **Strictly positive central elements for the Iwahori subgroup.** For every monotone ranking `b`
of the indices, the centre of the block diagonal Levi subgroup of `GL_m(F)` contains an element of
determinant `1` that is strictly positive for the Iwahori subgroup. -/
theorem exists_mem_center_leviSubgroup_isStrictlyPositive_map_iwahori {I : Type*} [Fintype I]
    [LinearOrder I] {b : I → β} (hb : Monotone b) :
    ∃ a ∈ Subgroup.center (leviSubgroup b F), GeneralLinearGroup.det (a : GL I F) = 1 ∧
      ((iwahori I 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).IsStrictlyPositive
        (unitriangularSubgroup b F) (unitriangularSubgroup (toDual ∘ b) F)
        (leviSubgroup b F).subtype a := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨a, ha, hsum⟩ := exists_strictAntiOn_range_sum_eq_zero b
  let ϖ : Fˣ := Units.mk0 (π : F) (by simpa using hπ.ne_zero)
  exact ⟨_, blockCocharacter_mem_center_leviSubgroup ϖ a,
    by rw [det_blockCocharacter, hsum, zpow_zero],
    isStrictlyPositive_blockCocharacter_map_iwahori hb
      ((IsLocalRing.mem_maximalIdeal _).2 hπ.not_isUnit) rfl ha⟩

end DiscretelyValued

/-- Over a nonarchimedean local field, the principal congruence subgroups of `GL_m(F)` are
compact. -/
theorem isCompact_map_ker_map_quotientMk [IsNonarchimedeanLocalField F] (r : ℕ) :
    IsCompact ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) : Set (GL I F)) :=
  have h := isCompact_iff_compactSpace.2 (HeckeRing.GLn.compactSpace_integralGL_integer F I)
  h.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_map_ker_map_quotientMk r))
    (SetLike.coe_subset_coe.2 (Subgroup.map_le_range _ _))

end TauCeti
