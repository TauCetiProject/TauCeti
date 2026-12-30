/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.Topology.Algebra.Group.IwahoriFactorization
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# Iwahori factorizations of the principal congruence subgroups of `GL_n`

Let `O → L` be a homomorphism of commutative rings and `J` an ideal of `O` contained in the Jacobson
radical. The image `K_J` in `GL_m(L)` of the principal congruence subgroup of level `J` of
`GL_m(O)` has an Iwahori factorization with respect to every standard parabolic subgroup: with
unique block upper unitriangular, block diagonal and block lower unitriangular factors for a ranking
`b` of the indices.

If `ϖ` is the image of an element of `O`, the block-central cocharacters `ν_a(ϖ)` with `a` antitone
are positive for `K_J`. Over a nonarchimedean local field, with `ϖ` a uniformizer and `J` a power of
the maximal ideal, `ν_a(ϖ)` is strictly positive if `a` is strictly antitone on the blocks.

## Main results

* `TauCeti.hasIwahoriFactorization_map_ker_map_quotientMk`: the factorization, with unique factors.
* `TauCeti.isStrictlyPositive_blockCocharacter`: strictly positive elements over a local field.
* `TauCeti.hasBasis_nhds_one_map_ker_map_quotientMk`: over a local field these subgroups form a
  neighbourhood basis of `1`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4.
-/

public section

open Filter Matrix OrderDual Topology ValuativeRel

namespace TauCeti

variable {I β γ : Type*} [Fintype I] [DecidableEq I] [LinearOrder β] [LinearOrder γ]

section Ring

variable {O L : Type*} [CommRing O] [CommRing L] [Algebra O L] {b : I → β} {lev : I → γ}
  {J : Ideal O}

/-- The image of the principal congruence subgroup of level `J` grows with `J`. -/
theorem map_ker_map_quotientMk_mono {J' : Ideal O} (h : J ≤ J') :
    (GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
        (GeneralLinearGroup.map (algebraMap O L)) ≤
      (GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J')).ker.map
        (GeneralLinearGroup.map (algebraMap O L)) :=
  Subgroup.map_mono (GeneralLinearGroup.ker_map_quotientMk_mono h)

/-- A block unitriangular matrix over `L` lies in the image of the principal congruence subgroup of
level `J` if and only if its entries off the diagonal blocks lie in the image of `J`. -/
theorem mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup {u : GL I L}
    (hu : u ∈ unitriangularSubgroup lev L) :
    u ∈ (GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
        (GeneralLinearGroup.map (algebraMap O L)) ↔
      ∀ ⦃i j⦄, lev i < lev j → u i j ∈ algebraMap O L '' J := by
  rw [mem_unitriangularSubgroup] at hu
  constructor
  · rintro ⟨g, hg, rfl⟩ i j hij
    have h := (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).1 hg i j
    rw [one_apply_ne (ne_of_apply_ne lev hij.ne), sub_zero] at h
    exact ⟨_, h, rfl⟩
  · intro h
    choose! x hxJ hx using fun i j ↦ @h i j
    set X : Matrix I I O := of fun i j ↦ if lev i < lev j then x i j else (1 : Matrix I I O) i j
    have hX : X.BlockUnitriangular lev := blockUnitriangular_iff.2
      ⟨fun i j h ↦ by simp [X, h.not_gt, one_apply_ne (ne_of_apply_ne lev h.ne')],
        fun i j h ↦ by simp [X, h]⟩
    refine ⟨GeneralLinearGroup.mk'' X hX.isUnit_det, ?_, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
    · refine (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).2 fun i j ↦ ?_
      rw [GeneralLinearGroup.val_mk'']
      by_cases h : lev i < lev j
      · simpa [X, h, one_apply_ne (ne_of_apply_ne lev h.ne)] using hxJ i j h
      · simp [X, h]
    · rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.val_mk'']
      by_cases h : lev i < lev j
      · simp [X, h, hx i j h]
      · have h₁ := blockUnitriangular_iff_forall_le.1 hu i j (not_lt.1 h)
        obtain rfl | hij := eq_or_ne i j
        · simp [X, h₁]
        · simp [X, h, h₁, hij]

omit [LinearOrder β] in
/-- Conjugation by a block-central cocharacter preserves the block unitriangular matrices. -/
theorem blockCocharacter_mul_mul_inv_mem_unitriangularSubgroup (ϖ : Lˣ) (a : β → ℤ) {u : GL I L}
    (hu : u ∈ unitriangularSubgroup lev L) :
    blockCocharacter b ϖ a * u * (blockCocharacter b ϖ a)⁻¹ ∈ unitriangularSubgroup lev L := by
  rw [mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le] at hu ⊢
  intro i j h
  rw [Units.val_mul, Units.val_mul, blockCocharacter_mul_mul_inv_apply, hu i j h]
  obtain rfl | hij := eq_or_ne i j
  · simp
  · simp [hij]

omit [LinearOrder β] in
/-- Let `ϖ` be the image of `π`, and suppose that `a` drops by at least `k` between any two blocks
of `lev`. Then conjugation by `ν_a(ϖ)` maps the block unitriangular matrices of level `J` to
matrices of level `π ^ k J`. -/
theorem blockCocharacter_mul_mul_inv_mem_map_ker {π : O} {ϖ : Lˣ} (hπ : algebraMap O L π = ϖ)
    {a : β → ℤ} {k : ℕ} (hk : ∀ ⦃i j⦄, lev i < lev j → (k : ℤ) ≤ a (b i) - a (b j)) {u : GL I L}
    (hu : u ∈ unitriangularSubgroup lev L)
    (huJ : u ∈ (GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
      (GeneralLinearGroup.map (algebraMap O L))) :
    blockCocharacter b ϖ a * u * (blockCocharacter b ϖ a)⁻¹ ∈
      (GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (Ideal.span {π ^ k} * J))).ker.map
        (GeneralLinearGroup.map (algebraMap O L)) := by
  rw [mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup hu] at huJ
  rw [mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup
    (blockCocharacter_mul_mul_inv_mem_unitriangularSubgroup ϖ a hu)]
  intro i j hij
  obtain ⟨x, hx, hxu⟩ := huJ hij
  obtain ⟨n, hn⟩ := Int.le.dest (hk hij)
  refine ⟨π ^ k * (π ^ n * x),
    Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (J.mul_mem_left _ hx), ?_⟩
  rw [Units.val_mul, Units.val_mul, blockCocharacter_mul_mul_inv_apply, ← hxu, ← hn, ← mul_assoc,
    ← pow_add, map_mul, map_pow, hπ, ← Nat.cast_add, zpow_natCast, Units.val_pow_eq_pow_val]

/-- **The block-central cocharacters with antitone exponents are positive** for the principal
congruence subgroups. -/
theorem blockCocharacter_mem_positiveSubmonoid {π : O} {ϖ : Lˣ} (hπ : algebraMap O L π = ϖ)
    {a : β → ℤ} (ha : Antitone a) :
    (⟨blockCocharacter b ϖ a, blockCocharacter_mem_leviSubgroup ϖ a⟩ : leviSubgroup b L) ∈
      ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
        (GeneralLinearGroup.map (algebraMap O L))).positiveSubmonoid (unitriangularSubgroup b L)
          (unitriangularSubgroup (toDual ∘ b) L) (leviSubgroup b L).subtype := by
  refine Subgroup.mem_positiveSubmonoid_iff.2 ⟨fun u hu ↦ ⟨?_, ?_⟩, fun u hu ↦ ⟨?_, ?_⟩⟩
  · exact map_ker_map_quotientMk_mono Ideal.mul_le_right <|
      blockCocharacter_mul_mul_inv_mem_map_ker (k := 0) hπ
        (fun i j h ↦ by simpa using ha h.le) hu.2 hu.1
  · exact blockCocharacter_mul_mul_inv_mem_unitriangularSubgroup ϖ a hu.2
  · have h := map_ker_map_quotientMk_mono Ideal.mul_le_right <|
      blockCocharacter_mul_mul_inv_mem_map_ker (b := b) (a := -a) (k := 0) hπ
        (fun i j h ↦ by simpa using ha (toDual_lt_toDual.1 h).le) hu.2 hu.1
    rwa [blockCocharacter_neg, inv_inv] at h
  · simpa using blockCocharacter_mul_mul_inv_mem_unitriangularSubgroup (b := b) ϖ (-a) hu.2

/-- **The Iwahori factorization of a principal congruence subgroup.** If `J` lies in the Jacobson
radical of `O`, then every matrix over `O` congruent to `1` modulo `J` is the product of a block
upper unitriangular, a block diagonal and a block lower unitriangular matrix congruent to `1`
modulo `J`, and these factors are unique. This is stated for the images of these matrices in
`GL_m(L)`. -/
theorem hasIwahoriFactorization_map_ker_map_quotientMk (hJ : J ≤ Ring.jacobson O) :
    ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
      (GeneralLinearGroup.map (algebraMap O L))).HasIwahoriFactorization
        (unitriangularSubgroup b L) (unitriangularSubgroup (toDual ∘ b) L)
        (leviSubgroup b L).subtype := by
  refine (Subgroup.hasIwahoriFactorization_iff_of_disjoint Subtype.val_injective ?_ ?_).2 ?_
  · refine Subgroup.disjoint_def.2 fun hx hx' ↦ Units.ext <| Matrix.ext fun i j ↦ ?_
    rw [Subgroup.range_subtype] at hx
    by_cases hij : b i = b j
    · exact ((mem_unitriangularSubgroup _).1 hx').apply_of_eq (congrArg toDual hij)
    · rw [(mem_leviSubgroup b).1 hx i j hij, Units.val_one, one_apply_ne (ne_of_apply_ne b hij)]
  · rw [Subgroup.range_subtype, ← leviSubgroup_toDual]
    refine .mono_right (sup_le leviSubgroup_le_blockTriangularGroup
      (unitriangularSubgroup_le_blockTriangularGroup _)) <| Subgroup.disjoint_def.2 fun hx hx' ↦
        Units.ext <| Matrix.ext fun i j ↦ (le_or_gt (b j) (b i)).elim
          (blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 hx) i j) fun hij ↦ ?_
    simpa [one_apply_ne (ne_of_apply_ne b hij.ne)] using
      mem_blockTriangularGroup_iff.1 hx' (toDual_lt_toDual.2 hij)
  rintro _ ⟨q, hq, rfl⟩
  have hq' := (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).1 hq
  obtain ⟨U, D, N, hU, hD, hD', hN, hNJ, hDdet, h⟩ :=
    BlockCongruenceSubgroup.exists_blockUDL hJ (q := q) (lev := b) <|
      (mem_blockCongruenceSubgroup_iff_of_le le_top).2 ⟨fun i j hij ↦ by
        simpa [one_apply_ne (ne_of_apply_ne b hij.ne')] using hq' i j, fun _ _ _ ↦ trivial⟩
  let u := GeneralLinearGroup.mk'' U hU.isUnit_det
  let d := GeneralLinearGroup.mk'' D hDdet
  let n := GeneralLinearGroup.mk'' N hN.isUnit_det
  have hudn : q = u * d * n := Units.ext h
  let f := GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)
  -- Modulo `J` we have `n = 1`, so `d = u⁻¹` is block unitriangular as well as block diagonal.
  have hn : f n = 1 := MonoidHom.mem_ker.1 <|
    (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).2 fun i j ↦ by
      rw [GeneralLinearGroup.val_mk'']
      by_cases hij : b j < b i
      · simpa [one_apply_ne (ne_of_apply_ne b hij.ne')] using hNJ hij
      · simp [blockUnitriangular_iff_forall_le.1 hN i j (toDual_le_toDual.2 (not_lt.1 hij))]
  have hud : f u * f d = 1 := by
    simpa only [hudn, map_mul, hn, mul_one] using (MonoidHom.mem_ker.1 hq : f q = 1)
  have hfd : f d ∈ unitriangularSubgroup b (O ⧸ J) :=
    eq_inv_of_mul_eq_one_right hud ▸
      inv_mem ((mem_unitriangularSubgroup _).2 (hU.map (Ideal.Quotient.mk J)))
  have hd : f d = 1 := Units.ext <| Matrix.ext fun i j ↦ by
    rcases le_or_gt (b j) (b i) with hij | hij
    · exact blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 hfd) i j hij
    · simp [f, d, hD' (toDual_lt_toDual.2 hij), one_apply_ne (ne_of_apply_ne b hij.ne)]
  have hu : f u = 1 := by rwa [hd, mul_one] at hud
  refine ⟨GeneralLinearGroup.map (algebraMap O L) u, ⟨⟨u, hu, rfl⟩, ?_⟩,
    ⟨GeneralLinearGroup.map (algebraMap O L) d, ?_⟩, ⟨d, hd, rfl⟩,
    GeneralLinearGroup.map (algebraMap O L) n, ⟨⟨n, hn, rfl⟩, ?_⟩, ?_⟩
  · exact (mem_unitriangularSubgroup _).2 (hU.map (algebraMap O L))
  · refine (mem_leviSubgroup b).2 fun i j hij ↦ ?_
    have h₀ : D i j = 0 := hij.lt_or_gt.elim (fun h ↦ hD' (toDual_lt_toDual.2 h)) fun h ↦ hD h
    simp [d, h₀]
  · exact (mem_unitriangularSubgroup _).2 (hN.map (algebraMap O L))
  · rw [hudn, map_mul, map_mul, Subgroup.subtype_apply]

end Ring

section LocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

variable (F I) in
/-- The principal congruence subgroups of level `𝓂[F] ^ r`, for `r ≥ 1`, form a basis of
neighbourhoods of `1` in `GL_m(F)`. -/
theorem hasBasis_nhds_one_map_ker_map_quotientMk :
    (𝓝 (1 : GL I F)).HasBasis (fun r : ℕ ↦ r ≠ 0) fun r ↦
      ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) : Set (GL I F)) := by
  have he : IsOpenEmbedding (GeneralLinearGroup.map (n := I) (algebraMap 𝒪[F] F)) :=
    (valuation F).isOpen_integer.isOpenEmbedding_subtypeVal.generalLinearGroup_map
  have h₀ := (isAdic_maximalIdeal F).hasBasis_nhds_zero
  have h := (GeneralLinear.hasBasis_nhds_one_ker_map_quotientMk I h₀).map
    (GeneralLinearGroup.map (algebraMap 𝒪[F] F))
  rw [he.map_nhds_eq, map_one] at h
  exact h.to_hasBasis (fun r _ ↦ ⟨r + 1, r.succ_ne_zero,
    map_ker_map_quotientMk_mono (Ideal.pow_le_pow_right r.le_succ)⟩) fun r _ ↦
      ⟨r, trivial, subset_rfl⟩

/-- The principal congruence subgroups of `GL_m(F)` are open. -/
theorem isOpen_map_ker_map_quotientMk (r : ℕ) :
    IsOpen ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) : Set (GL I F)) :=
  Subgroup.isOpen_of_mem_nhds _ <| mem_of_superset
    ((hasBasis_nhds_one_map_ker_map_quotientMk I F).mem_of_mem r.succ_ne_zero)
    (map_ker_map_quotientMk_mono (Ideal.pow_le_pow_right r.le_succ))

/-- The principal congruence subgroups of `GL_m(F)` are compact. -/
theorem isCompact_map_ker_map_quotientMk (r : ℕ) :
    IsCompact ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) : Set (GL I F)) :=
  have h := isCompact_iff_compactSpace.2 (HeckeRing.GLn.compactSpace_integralGL_integer F I)
  h.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_map_ker_map_quotientMk r))
    (Subgroup.map_le_range _ _)

/-- **Strictly positive elements of `GL_m(F)`.** Let `ϖ` be a uniformizer of `F` and let `a` be
antitone, and strictly antitone on the values of `b`. Then the block-central cocharacter `ν_a(ϖ)` is
strictly positive for the principal congruence subgroups. -/
theorem isStrictlyPositive_blockCocharacter {b : I → β} {π : 𝒪[F]} (hπ : Irreducible π) {ϖ : Fˣ}
    (hϖ : (π : F) = ϖ) {a : β → ℤ} (ha : Antitone a) (hab : StrictAntiOn a (Set.range b)) (r : ℕ) :
    ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).IsStrictlyPositive (unitriangularSubgroup b F)
        (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype
        ⟨blockCocharacter b ϖ a, blockCocharacter_mem_leviSubgroup ϖ a⟩ where
  mem_positiveSubmonoid := blockCocharacter_mem_positiveSubmonoid hϖ ha
  exists_pow_mul_mul_inv_mem u hu := by
    have hJ : algebraMap 𝒪[F] F '' ((𝓂[F] ^ r : Ideal 𝒪[F]) : Set 𝒪[F]) ∈ 𝓝 (0 : F) :=
      (hasBasis_nhds_zero_maximalIdeal_pow F).mem_of_mem trivial
    have hev (x : F) : ∀ᶠ k : ℕ in atTop, (ϖ : F) ^ k * x ∈
        algebraMap 𝒪[F] F '' ((𝓂[F] ^ r : Ideal 𝒪[F]) : Set 𝒪[F]) := by
      have h : Tendsto (fun k : ℕ ↦ (π : F) ^ k * x) atTop (𝓝 0) := by
        simpa using hπ.isTopologicallyNilpotent_coe.mul_const x
      rw [← hϖ]
      exact h hJ
    obtain ⟨n, hn⟩ := eventually_atTop.1 <|
      eventually_all.2 fun i : I ↦ eventually_all.2 fun j : I ↦ hev (u i j)
    have hmem : blockCocharacter b ϖ (n • a) * u * (blockCocharacter b ϖ (n • a))⁻¹ ∈
        unitriangularSubgroup b F := blockCocharacter_mul_mul_inv_mem_unitriangularSubgroup ϖ _ hu
    refine ⟨n, ?_⟩
    rw [Subgroup.subtype_apply, ← blockCocharacter_nsmul]
    refine ⟨(mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup hmem).2 fun i j hij ↦ ?_,
      hmem⟩
    have hd : 1 ≤ a (b i) - a (b j) := by
      have := hab ⟨i, rfl⟩ ⟨j, rfl⟩ hij
      omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans hd)
    have hnk : n ≤ n * k := Nat.le_mul_of_pos_right n (by omega)
    rw [Units.val_mul, Units.val_mul, blockCocharacter_mul_mul_inv_apply]
    have he : (n • a) (b i) - (n • a) (b j) = ((n * k : ℕ) : ℤ) := by
      rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, hk, Nat.cast_mul, nsmul_eq_mul]
    rw [he, zpow_natCast, Units.val_pow_eq_pow_val]
    exact hn _ hnk i j
  exists_inv_pow_mul_mul_mem V hV := by
    obtain ⟨n, -, hn⟩ := (hasBasis_nhds_one_map_ker_map_quotientMk I F).mem_iff.1 hV
    refine ⟨n, fun u hu ↦ hn ?_⟩
    have hle : Ideal.span {π ^ n} * 𝓂[F] ^ r ≤ 𝓂[F] ^ n := by
      rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq]
      exact Ideal.mul_le_left
    have h := blockCocharacter_mul_mul_inv_mem_map_ker (b := b) (a := -(n • a)) (k := n) hϖ
      (fun i j hij ↦ by
        have hd := hab ⟨j, rfl⟩ ⟨i, rfl⟩ (toDual_lt_toDual.1 hij)
        have he : (-(n • a)) (b i) - (-(n • a)) (b j) = n * (a (b j) - a (b i)) := by
          rw [Pi.neg_apply, Pi.neg_apply, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
          ring
        rw [he]
        exact le_mul_of_one_le_right n.cast_nonneg (by omega)) hu.2 hu.1
    rw [blockCocharacter_neg, inv_inv, blockCocharacter_nsmul] at h
    exact map_ker_map_quotientMk_mono hle h

end LocalField

end TauCeti
