/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.IwahoriFactorization
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.Topology.Algebra.Group.IwahoriFactorization
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.Order.Pi
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.Order.Preorder.Finite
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
* `TauCeti.exists_hasUnitProOrder_map_ker_map_quotientMk`: over a nonarchimedean local field,
  there are arbitrarily small principal congruence subgroups whose pro-order is invertible in a
  given semiring, provided that the order of the residue field is invertible there.
* `TauCeti.eventually_blockCocharacter_nsmul_mul_mul_inv_mem_map_ker`: conjugation by large
  multiples of a cocharacter contracts the block unitriangular matrices of a ranking along which its
  exponents strictly decrease.
* `TauCeti.isStrictlyPositive_blockCocharacter`: strictly positive cocharacters.
* `TauCeti.exists_mem_center_leviSubgroup_forall_isStrictlyPositive`: a strictly positive element in
  the centre of the Levi subgroup, for every ranking of the indices.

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

/-- Let `ϖ ≠ 0` lie in the maximal ideal and let the exponents `a ∘ b` satisfy
`a (b j) < a (b i)` whenever `lev i < lev j`. Then conjugation by `ν_{n a}(ϖ)`, for all large `n`,
carries a given matrix that is block unitriangular for `lev` into the principal congruence subgroup
of level `𝓂[F] ^ r`. -/
theorem eventually_blockCocharacter_nsmul_mul_mul_inv_mem_map_ker {α : Type*} {b : I → α}
    {lev : I → β} {π : 𝒪[F]} (hπ : π ∈ 𝓂[F]) {ϖ : Fˣ} (hϖ : (π : F) = ϖ) {a : α → ℤ}
    (ha : ∀ ⦃i j⦄, lev i < lev j → a (b j) < a (b i)) (r : ℕ) {u : GL I F}
    (hu : u ∈ unitriangularSubgroup lev F) :
    ∀ᶠ n : ℕ in atTop, blockCocharacter b ϖ (n • a) * u * (blockCocharacter b ϖ (n • a))⁻¹ ∈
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
  filter_upwards [eventually_ge_atTop n] with l hl
  refine (mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup
    (blockCocharacter_mul_mul_inv_mem_unitriangularSubgroup ϖ _ hu)).2 fun i j hij ↦ ?_
  -- Conjugation multiplies the entry `u i j` by `ϖ ^ k` for some `k ≥ l`.
  have hle : (l : ℤ) ≤ (l • a) (b i) - (l • a) (b j) := by
    simp only [Pi.smul_apply, nsmul_eq_mul, ← mul_sub]
    exact le_mul_of_one_le_right l.cast_nonneg (by have := ha hij; omega)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (l.cast_nonneg.trans hle)
  rw [Units.val_mul, Units.val_mul, blockCocharacter_mul_mul_inv_apply, hk, zpow_natCast,
    Units.val_pow_eq_pow_val]
  exact hn k (hl.trans (Int.ofNat_le.1 (hk ▸ hle))) i j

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
    obtain ⟨n, hn⟩ := (eventually_blockCocharacter_nsmul_mul_mul_inv_mem_map_ker hπ hϖ
      (fun i j hij ↦ ha ⟨i, rfl⟩ ⟨j, rfl⟩ hij) r hu).exists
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

variable (F) in
/-- **Strictly positive central elements.** For every ranking `b` of the indices, the centre of the
block diagonal Levi subgroup of `GL_m(F)` contains an element that is strictly positive for all the
principal congruence subgroups. -/
theorem exists_mem_center_leviSubgroup_forall_isStrictlyPositive (b : I → β) :
    ∃ a ∈ Subgroup.center (leviSubgroup b F), ∀ r : ℕ,
      ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).IsStrictlyPositive (unitriangularSubgroup b F)
          (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype a := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let ϖ : Fˣ := Units.mk0 (π : F) (by simpa using hπ.ne_zero)
  -- The exponent of a block is minus the number of indices in the preceding blocks.
  let a : β → ℤ := fun x ↦ -((Finset.univ.filter fun i ↦ b i < x).card : ℤ)
  have ha : StrictAntiOn a (Set.range b) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have h := strictRank_lt_strictRank_of_lt hij
    rw [strictRank_def, strictRank_def] at h
    exact neg_lt_neg (Nat.cast_lt.2 h)
  exact ⟨⟨blockCocharacter b ϖ a, blockCocharacter_mem_leviSubgroup ϖ a⟩,
    Subgroup.mem_center_iff.2 fun g ↦
      Subtype.ext (commute_blockCocharacter g.property ϖ a).eq.symm,
    isStrictlyPositive_blockCocharacter ((IsLocalRing.mem_maximalIdeal _).2 hπ.not_isUnit) rfl ha⟩

end DiscretelyValued

/-- Over a nonarchimedean local field, the principal congruence subgroups of `GL_m(F)` are
compact. -/
theorem isCompact_map_ker_map_quotientMk [IsNonarchimedeanLocalField F] (r : ℕ) :
    IsCompact ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) : Set (GL I F)) :=
  have h := isCompact_iff_compactSpace.2 (HeckeRing.GLn.compactSpace_integralGL_integer F I)
  h.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_map_ker_map_quotientMk r))
    (SetLike.coe_subset_coe.2 (Subgroup.map_le_range _ _))

/-- Let `F` be a nonarchimedean local field and let the order of its residue field be invertible in
`A`. Then every neighbourhood of `1` in `GL_m(F)` contains a principal congruence subgroup of
positive level whose pro-order is invertible in `A`. -/
theorem exists_hasUnitProOrder_map_ker_map_quotientMk [IsNonarchimedeanLocalField F] {A : Type*}
    [Semiring A] (hq : IsUnit (Nat.card 𝓀[F] : A)) {s : Set (GL I F)} (hs : s ∈ 𝓝 1) :
    ∃ r ≠ 0, HasUnitProOrder A ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk
        (𝓂[F] ^ r))).ker.map (GeneralLinearGroup.map (algebraMap 𝒪[F] F))) ∧
      ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) : Set (GL I F)) ⊆ s := by
  obtain ⟨U, hUc, hU, hUs⟩ :=
    (GeneralLinear.hasCofinalUnitProOrder F I hq).exists_openSubgroup_subset hs
  obtain ⟨r, hr, hrU⟩ := (hasBasis_nhds_one_map_ker_map_quotientMk I F).mem_iff.1 U.mem_nhds_one
  exact ⟨r, hr, hU.mono_openSubgroup (H := ⟨_, isOpen_map_ker_map_quotientMk r⟩) hUc hrU,
    hrU.trans hUs⟩

end TauCeti
