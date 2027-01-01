/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Length
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.SimpleModule.Rank
import TauCeti.Algebra.Module.Submodule.Quotient.Ioo
import TauCeti.LinearAlgebra.Dimension.ProperSubspace
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.Order.Height
import TauCeti.Order.Hom.Set
import TauCeti.Order.Interval.Set.OrdConnected
import TauCeti.RingTheory.Length

/-!
# Submodules between `𝔪 L` and `L` over a local ring

Let `R` be a local ring with maximal ideal `𝔪` and residue field `κ`, and let `L` be a submodule of
an `R`-module. The submodules between `𝔪 L` and `L` are the subspaces of the residue space
`κ ⊗[R] L ≅ L ⧸ 𝔪 L`. Those covering `𝔪 L` are its lines, that is, the points of its
projectivization.

If the residue space is a plane, then the submodules `N` strictly between `𝔪 L` and `L` are exactly
those with `𝔪 L ⋖ N ⋖ L`, and they correspond to the points of a projective line over `κ`. For a
lattice `L` in a plane over the fraction field of a discrete valuation ring, these are the
neighbours of the class of `L` in the tree of lattice classes.

## Main definitions

* `Submodule.iccOrderIsoResidueSubmodule`: the submodules between `𝔪 L` and `L` are the subspaces
  of `κ ⊗[R] L`.
* `Submodule.iooOrderIsoResidueSubmodule`: those strictly between `𝔪 L` and `L` are the proper
  nonzero subspaces.
* `Submodule.covByEquivProjectivization`: the submodules of `L` covering `𝔪 L` correspond to the
  lines of `κ ⊗[R] L`.
* `Submodule.covByCovByEquivProjectivization`: if `κ ⊗[R] L` is a plane, the submodules `N` with
  `𝔪 L ⋖ N ⋖ L` correspond to its lines.

## Main results

* `IsChain.finite_and_ncard_inter_Ioc_maximalIdeal_smul_le_finrank_residueField`:
  a chain of submodules meets `(𝔪 L, L]` in a finite set of size at most the dimension of
  `κ ⊗[R] L`, if that dimension is finite.
* `LinearEquiv.iccOrderIsoResidueSubmodule_map`: a linear equivalence taking `L` to `L'` transports
  the subspaces of the residue space by its induced equivalence on reductions.
* `Submodule.maximalIdeal_smul_le_of_covBy`: if `N ⋖ L`, then `𝔪 L ≤ N`.
* `Submodule.eq_sup_maximalIdeal_smul_of_covBy_of_covBy`: if `M ⋖ N ⋖ L` and `M` does not contain
  `𝔪 L`, then `N = M + 𝔪 L`.
* `Submodule.maximalIdeal_smul_covBy_iff_finrank_eq_one`: a submodule `N` between `𝔪 L` and `L`
  covers `𝔪 L` exactly when its subspace is a line.
* `Submodule.length_quotient_eq_length_residue_quotient`: for `𝔪 L ≤ N ≤ L`, the length of
  `L ⧸ N` is the colength of the corresponding residue subspace.
* `Submodule.length_quotient_maximalIdeal_smul_eq_length_residue`: for `𝔪 L ≤ N ≤ L`, the length
  of `N ⧸ 𝔪 L` is the length of the corresponding residue subspace.
* `Submodule.range_baseChange_le_iccOrderIsoResidueSubmodule_iff`: a linear map to `L` has image in
  `N` exactly when the residue subspace of `N` contains the range of its reduction.
* `Submodule.maximalIdeal_smul_covBy_and_covBy_iff`: if `κ ⊗[R] L` is a plane, then
  `𝔪 L ⋖ N ⋖ L` means `𝔪 L < N < L`.
-/

public section

open IsLocalRing Module TauCeti
open scoped LinearAlgebra.Projectivization TensorProduct

namespace Submodule

variable {R V : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup V] [Module R V]

/-- Over a local ring with maximal ideal `𝔪`, the quotient of two successive submodules `N ⋖ L` is
simple, so it is killed by `𝔪`: the submodule `N` contains `𝔪 L`. -/
theorem maximalIdeal_smul_le_of_covBy {L N : Submodule R V} (h : N ⋖ L) :
    maximalIdeal R • L ≤ N := by
  have := (covBy_iff_quot_is_simple h.le).1 h
  have hann : Module.annihilator R (L ⧸ N.comap L.subtype) = maximalIdeal R :=
    eq_maximalIdeal IsSimpleModule.annihilator_isMaximal
  refine smul_le.2 fun r hr x hx ↦ ?_
  have h₀ := Module.mem_annihilator.1 (hann ▸ hr) (Submodule.Quotient.mk ⟨x, hx⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_comap] at h₀
  simpa using h₀

/-- Over a local ring with maximal ideal `𝔪`, if `M ⋖ N ⋖ L` and `M` does not contain `𝔪 L`, then
`N = M + 𝔪 L`. -/
theorem eq_sup_maximalIdeal_smul_of_covBy_of_covBy {L M N : Submodule R V} (hMN : M ⋖ N)
    (hNL : N ⋖ L) (h : ¬ maximalIdeal R • L ≤ M) : N = M ⊔ maximalIdeal R • L :=
  ((hMN.eq_or_eq le_sup_left (sup_le hMN.le (maximalIdeal_smul_le_of_covBy hNL))).resolve_left
    fun h₀ ↦ h (h₀ ▸ le_sup_right)).symm

/-- The submodules between `𝔪 L` and `L` are the subspaces of the residue space
`κ ⊗[R] L ≅ L ⧸ 𝔪 L`. -/
noncomputable def iccOrderIsoResidueSubmodule (L : Submodule R V) :
    Set.Icc (maximalIdeal R • L) L ≃o Submodule (ResidueField R) (ResidueField R ⊗[R] L) :=
  -- `ResidueField R` is by definition `R ⧸ maximalIdeal R`.
  (iccOrderIsoQuotientOfMapEq (maximalIdeal R • (⊤ : Submodule R L)) (by simp)).trans
    (submoduleQuotSMulOrderIso L (maximalIdeal R))

/-- For `x ∈ L`, the vector `1 ⊗ x` lies in the subspace corresponding to `N` exactly when `x` lies
in `N`. -/
@[simp]
theorem one_tmul_mem_iccOrderIsoResidueSubmodule_iff {L : Submodule R V}
    (N : Set.Icc (maximalIdeal R • L) L) (x : L) :
    (1 : ResidueField R) ⊗ₜ[R] x ∈ iccOrderIsoResidueSubmodule L N ↔ (x : V) ∈ N.val :=
  -- `(1 : ResidueField R)` is by definition `(1 : R ⧸ maximalIdeal R)`.
  (one_tmul_mem_submoduleQuotSMulOrderIso_iff L (maximalIdeal R) _ x).trans
    (mk_mem_iccOrderIsoQuotientOfMapEq_iff _ (by simp) N x)

/-- A vector `x ∈ L` lies in the submodule corresponding to a subspace `W` exactly when `1 ⊗ x` lies
in `W`. -/
@[simp]
theorem mem_iccOrderIsoResidueSubmodule_symm_apply_iff {L : Submodule R V}
    (W : Submodule (ResidueField R) (ResidueField R ⊗[R] L)) (x : L) :
    (x : V) ∈ ((iccOrderIsoResidueSubmodule L).symm W).val ↔
      (1 : ResidueField R) ⊗ₜ[R] x ∈ W := by
  rw [← one_tmul_mem_iccOrderIsoResidueSubmodule_iff, OrderIso.apply_symm_apply]

/-- If a linear equivalence maps `L` to `L'` and `N` between `𝔪 L` and `L` to `N'`, its induced
equivalence on reductions maps the subspace corresponding to `N` onto that of `N'`. -/
theorem _root_.LinearEquiv.iccOrderIsoResidueSubmodule_map {V' : Type*}
    [AddCommGroup V'] [Module R V']
    {L : Submodule R V} {L' : Submodule R V'} (e : V ≃ₗ[R] V') (h : L.map e.toLinearMap = L')
    (N : Set.Icc (maximalIdeal R • L) L) (N' : Set.Icc (maximalIdeal R • L') L')
    (hN : N'.val = N.val.map e.toLinearMap) :
    iccOrderIsoResidueSubmodule L' N' = (iccOrderIsoResidueSubmodule L N).map
      ((e.ofSubmodules L L' h).baseChange R (ResidueField R) _ _).toLinearMap := by
  ext z
  obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective R L' (ResidueField R) residue_surjective z
  rw [mem_map_equiv]
  simp [hN]

/-- The submodule `𝔪 L` corresponds to the zero subspace. -/
@[simp]
theorem iccOrderIsoResidueSubmodule_left (L : Submodule R V)
    (h : maximalIdeal R • L ∈ Set.Icc (maximalIdeal R • L) L) :
    iccOrderIsoResidueSubmodule L ⟨maximalIdeal R • L, h⟩ = ⊥ :=
  (iccOrderIsoResidueSubmodule L).map_bot' (fun N ↦ N.property.1) fun _ ↦ bot_le

/-- The submodule `L` corresponds to the whole residue space. -/
@[simp]
theorem iccOrderIsoResidueSubmodule_right (L : Submodule R V)
    (h : L ∈ Set.Icc (maximalIdeal R • L) L) : iccOrderIsoResidueSubmodule L ⟨L, h⟩ = ⊤ :=
  (iccOrderIsoResidueSubmodule L).map_top' (fun N ↦ N.property.2) fun _ ↦ le_top

/-- For `𝔪 L ≤ N ≤ L`, the submodule `N` of `L` is the preimage of its residue subspace under
`x ↦ 1 ⊗ x`. -/
private theorem comap_subtype_eq_comap_mk {L : Submodule R V}
    (N : Set.Icc (maximalIdeal R • L) L) :
    N.val.comap L.subtype = ((iccOrderIsoResidueSubmodule L N).restrictScalars R).comap
      (TensorProduct.mk R (ResidueField R) L 1) := by
  ext x
  simp only [mem_comap, subtype_apply, restrictScalars_mem, TensorProduct.mk_apply,
    one_tmul_mem_iccOrderIsoResidueSubmodule_iff]

/-- For `𝔪 L ≤ N ≤ L`, the length of `L ⧸ N` over the local ring is the length of the
quotient of the reduction of `L` by the subspace corresponding to `N` over the residue field. -/
theorem length_quotient_eq_length_residue_quotient {L : Submodule R V}
    (N : Set.Icc (maximalIdeal R • L) L) :
    Module.length R (L ⧸ N.val.comap L.subtype) =
      Module.length (ResidueField R)
        ((ResidueField R ⊗[R] L) ⧸ iccOrderIsoResidueSubmodule L N) := by
  rw [comap_subtype_eq_comap_mk, LinearMap.length_quotient_comap_of_surjective _
      (TensorProduct.mk_surjective R L (ResidueField R) residue_surjective),
    (Submodule.Quotient.restrictScalarsEquiv R _).length_eq]
  exact Module.length_eq_of_surjective residue_surjective

/-- For `𝔪 L ≤ N ≤ L`, a linear map to `L` has image in `N` exactly when its reduction has image
in the residue subspace of `N`. -/
theorem range_baseChange_le_iccOrderIsoResidueSubmodule_iff {M : Type*} [AddCommGroup M]
    [Module R M] {L : Submodule R V} (f : M →ₗ[R] L)
    (N : Set.Icc (maximalIdeal R • L) L) :
    LinearMap.range (f.baseChange (ResidueField R)) ≤ iccOrderIsoResidueSubmodule L N ↔
      LinearMap.range (L.subtype ∘ₗ f) ≤ N.val := by
  rw [LinearMap.range_baseChange, baseChange_le_iff_le_comap, ← comap_subtype_eq_comap_mk,
    LinearMap.range_comp, map_le_iff_le_comap]

/-- For `𝔪 L ≤ N ≤ L`, the length of `N ⧸ 𝔪 L` over the local ring is the length of the residue
subspace of `N` over the residue field. -/
theorem length_quotient_maximalIdeal_smul_eq_length_residue {L : Submodule R V}
    (N : Set.Icc (maximalIdeal R • L) L) :
    Module.length R (N.val ⧸ (maximalIdeal R • L).comap N.val.subtype) =
      Module.length (ResidueField R) (iccOrderIsoResidueSubmodule L N) := by
  let π := TensorProduct.mk R (ResidueField R) L 1
  have hrange : LinearMap.range (π ∘ₗ inclusion N.property.2) =
      (iccOrderIsoResidueSubmodule L N).restrictScalars R := by
    rw [LinearMap.range_comp, range_inclusion, comap_subtype_eq_comap_mk]
    exact map_comap_eq_of_surjective
      (TensorProduct.mk_surjective R L (ResidueField R) residue_surjective) _
  have hker : (maximalIdeal R • L).comap L.subtype = LinearMap.ker π := by
    have h := comap_subtype_eq_comap_mk (L := L) ⟨maximalIdeal R • L, le_rfl, smul_le_right⟩
    rwa [iccOrderIsoResidueSubmodule_left, restrictScalars_bot, comap_bot] at h
  have hlen : Module.length R (N.val ⧸ LinearMap.ker (π ∘ₗ inclusion N.property.2)) =
      Module.length R (LinearMap.range (π ∘ₗ inclusion N.property.2)) :=
    (LinearMap.quotKerEquivRange _).length_eq
  rw [hrange, LinearMap.ker_comp, ← hker, ← comap_comp, subtype_comp_inclusion] at hlen
  rw [hlen, ← Module.length_eq_of_surjective (S := R) (R := ResidueField R)
    (M := iccOrderIsoResidueSubmodule L N) residue_surjective]
  exact LinearEquiv.length_eq
    (((iccOrderIsoResidueSubmodule L N).restrictScalarsEquiv R (ResidueField R) _).restrictScalars
      R)

/-- For a chain `C` of submodules over a local ring and a submodule `L` with finite-dimensional
reduction, the members in `(maximalIdeal R • L, L]` form a finite set of size at most the
residue dimension. The size is positive if the dimension is positive and `L` belongs to `C`. -/
theorem _root_.IsChain.finite_and_ncard_inter_Ioc_maximalIdeal_smul_le_finrank_residueField
    {C : Set (Submodule R V)} (hC : IsChain (· ≤ ·) C) (L : Submodule R V)
    [FiniteDimensional (ResidueField R) (ResidueField R ⊗[R] L)] :
    (C ∩ Set.Ioc (maximalIdeal R • L) L).Finite ∧
      (C ∩ Set.Ioc (maximalIdeal R • L) L).ncard ≤
        finrank (ResidueField R) (ResidueField R ⊗[R] L) ∧
      (L ∈ C → 0 < finrank (ResidueField R) (ResidueField R ⊗[R] L) →
        0 < (C ∩ Set.Ioc (maximalIdeal R • L) L).ncard) := by
  -- One dimension map gives both counting assertions and the endpoint comparison.
  let S := C ∩ Set.Ioc (maximalIdeal R • L) L
  let e := iccOrderIsoResidueSubmodule L
  let j : S ↪o Set.Icc (maximalIdeal R • L) L :=
    Subtype.orderEmbedding fun _ h ↦ Set.Ioc_subset_Icc_self h.2
  let f (N : S) := finrank (ResidueField R) (e (j N))
  have hle : maximalIdeal R • L ≤ L := smul_le_right
  have hleft : e ⟨maximalIdeal R • L, le_rfl, hle⟩ = ⊥ := iccOrderIsoResidueSubmodule_left L _
  have hmaps : Set.MapsTo f Set.univ
      (Set.Ioc 0 (finrank (ResidueField R) (ResidueField R ⊗[R] L))) := by
    intro N _
    refine ⟨?_, Submodule.finrank_le _⟩
    rw [← finrank_bot (ResidueField R) (ResidueField R ⊗[R] L), ← hleft]
    have hlt : (⟨maximalIdeal R • L, le_rfl, hle⟩ : Set.Icc (maximalIdeal R • L) L) < j N :=
      N.property.2.1
    exact Submodule.finrank_strictMono (e.strictMono hlt)
  have hmono : StrictMono f := Submodule.finrank_strictMono.comp (e.strictMono.comp j.strictMono)
  have hs : IsChain (· ≤ ·) S := hC.mono Set.inter_subset_left
  have hcard : S.encard ≤ finrank (ResidueField R) (ResidueField R ⊗[R] L) := by
    have h := (Set.encard_le_chainHeight_of_isChain Set.univ Set.univ subset_rfl
      (isChain_coe_univ_iff.mpr hs)).trans <|
      Set.chainHeight_le_card_of_strictMonoOn
        (s := Finset.Ioc 0 (finrank (ResidueField R) (ResidueField R ⊗[R] L))) Set.univ f
        (hmono.strictMonoOn _) (by simpa only [Finset.coe_Ioc] using hmaps)
    rwa [Set.encard_univ, Nat.card_Ioc, Nat.sub_zero] at h
  obtain ⟨hfinite, hncard⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp hcard
  refine ⟨hfinite, hncard, fun hL hn ↦ (Set.ncard_pos hfinite).mpr ⟨L, hL, ?_, le_rfl⟩⟩
  have := Module.nontrivial_of_finrank_pos hn
  have h : e ⟨maximalIdeal R • L, le_rfl, hle⟩ < e ⟨L, hle, le_rfl⟩ := by
    rw [hleft, iccOrderIsoResidueSubmodule_right]
    exact bot_lt_top
  exact e.lt_iff_lt.mp h

/-- The submodules strictly between `𝔪 L` and `L` are the proper nonzero subspaces of the residue
space `κ ⊗[R] L ≅ L ⧸ 𝔪 L`. -/
noncomputable def iooOrderIsoResidueSubmodule (L : Submodule R V) :
    Set.Ioo (maximalIdeal R • L) L ≃o
      {W : Submodule (ResidueField R) (ResidueField R ⊗[R] L) // W ≠ ⊥ ∧ W ≠ ⊤} :=
  let e := submoduleQuotSMulOrderIso L (maximalIdeal R)
  (iooOrderIsoQuotientOfMapEq (maximalIdeal R • (⊤ : Submodule R L)) (by simp)).trans
    (e.subtypeEquiv fun W ↦
      -- `ResidueField R` is by definition `R ⧸ maximalIdeal R`.
      ((map_eq_bot_iff e).not.and (map_eq_top_iff e).not).symm)

/-- The correspondence for submodules strictly between `𝔪 L` and `L` is the restriction of
`Submodule.iccOrderIsoResidueSubmodule`. -/
@[simp]
theorem coe_iooOrderIsoResidueSubmodule_apply {L : Submodule R V}
    (N : Set.Ioo (maximalIdeal R • L) L) :
    (iooOrderIsoResidueSubmodule L N).val =
      iccOrderIsoResidueSubmodule L ⟨N, Set.Ioo_subset_Icc_self N.property⟩ :=
  -- By definition, both sides are the images of submodules of `L ⧸ 𝔪 L`, and these agree.
  (OrderIso.subtypeEquiv_apply_coe _ _ _).trans <|
    congrArg (submoduleQuotSMulOrderIso L (maximalIdeal R))
      (coe_iooOrderIsoQuotientOfMapEq_apply _ (by simp) N)

/-- The inverse of the correspondence for submodules strictly between `𝔪 L` and `L` is the
restriction of the inverse of `Submodule.iccOrderIsoResidueSubmodule`. -/
@[simp]
theorem coe_iooOrderIsoResidueSubmodule_symm_apply {L : Submodule R V}
    (W : {W : Submodule (ResidueField R) (ResidueField R ⊗[R] L) // W ≠ ⊥ ∧ W ≠ ⊤}) :
    ((iooOrderIsoResidueSubmodule L).symm W).val =
      ((iccOrderIsoResidueSubmodule L).symm W.val).val := by
  obtain ⟨N, rfl⟩ := (iooOrderIsoResidueSubmodule L).surjective W
  simp

/-- A submodule `N` between `𝔪 L` and `L` covers `𝔪 L` exactly when the corresponding subspace of
the residue space is a line. -/
theorem maximalIdeal_smul_covBy_iff_finrank_eq_one {L : Submodule R V}
    (N : Set.Icc (maximalIdeal R • L) L) :
    maximalIdeal R • L ⋖ N.val ↔
      finrank (ResidueField R) (iccOrderIsoResidueSubmodule L N) = 1 := by
  have h : maximalIdeal R • L ∈ Set.Icc (maximalIdeal R • L) L :=
    ⟨le_rfl, N.property.1.trans N.property.2⟩
  rw [← isAtom_iff_finrank_eq_one, ← bot_covBy_iff, ← iccOrderIsoResidueSubmodule_left L h,
    apply_covBy_apply_iff, ← Set.OrdConnected.coe_covBy_coe]

/-- The submodules of `L` covering `𝔪 L` correspond to the lines of the residue space
`κ ⊗[R] L ≅ L ⧸ 𝔪 L`. -/
noncomputable def covByEquivProjectivization (L : Submodule R V) :
    {N : Submodule R V // maximalIdeal R • L ⋖ N ∧ N ≤ L} ≃
      ℙ (ResidueField R) (ResidueField R ⊗[R] L) where
  toFun N := .mk'' (iccOrderIsoResidueSubmodule L ⟨N.val, N.property.1.le, N.property.2⟩)
    ((maximalIdeal_smul_covBy_iff_finrank_eq_one _).1 N.property.1)
  invFun p := ⟨(iccOrderIsoResidueSubmodule L).symm p.submodule,
    (maximalIdeal_smul_covBy_iff_finrank_eq_one _).2
      (((iccOrderIsoResidueSubmodule L).apply_symm_apply p.submodule).symm ▸ p.finrank_submodule),
    ((iccOrderIsoResidueSubmodule L).symm p.submodule).property.2⟩
  left_inv N := by simp
  right_inv p := by simp

/-- The line corresponding to `N` is the subspace corresponding to `N` under
`Submodule.iccOrderIsoResidueSubmodule`. -/
@[simp]
theorem submodule_covByEquivProjectivization {L : Submodule R V}
    (N : {N : Submodule R V // maximalIdeal R • L ⋖ N ∧ N ≤ L}) :
    (covByEquivProjectivization L N).submodule =
      iccOrderIsoResidueSubmodule L ⟨N.val, N.property.1.le, N.property.2⟩ := by
  rw [covByEquivProjectivization, Equiv.coe_fn_mk, Projectivization.submodule_mk'']

/-- For `x ∈ L`, the vector `1 ⊗ x` lies in the line corresponding to `N` exactly when `x` lies
in `N`. -/
theorem one_tmul_mem_submodule_covByEquivProjectivization_iff {L : Submodule R V}
    (N : {N : Submodule R V // maximalIdeal R • L ⋖ N ∧ N ≤ L}) (x : L) :
    (1 : ResidueField R) ⊗ₜ[R] x ∈ (covByEquivProjectivization L N).submodule ↔
      (x : V) ∈ N.val := by
  rw [submodule_covByEquivProjectivization, one_tmul_mem_iccOrderIsoResidueSubmodule_iff]

/-- A vector `x ∈ L` lies in the submodule corresponding to a point `p` exactly when `1 ⊗ x` lies in
the line `p`. -/
@[simp]
theorem mem_covByEquivProjectivization_symm_apply_iff {L : Submodule R V}
    (p : ℙ (ResidueField R) (ResidueField R ⊗[R] L)) (x : L) :
    (x : V) ∈ ((covByEquivProjectivization L).symm p).val ↔
      (1 : ResidueField R) ⊗ₜ[R] x ∈ p.submodule := by
  rw [← one_tmul_mem_submodule_covByEquivProjectivization_iff, Equiv.apply_symm_apply]

section Plane

variable {L N : Submodule R V}

/-- If the residue space of `L` is a plane, then every submodule strictly between `𝔪 L` and `L`
covers `𝔪 L`. -/
private theorem maximalIdeal_smul_covBy_of_lt_of_lt
    (hL : finrank (ResidueField R) (ResidueField R ⊗[R] L) = 2)
    (h₁ : maximalIdeal R • L < N) (h₂ : N < L) : maximalIdeal R • L ⋖ N := by
  have h := (iooOrderIsoResidueSubmodule L ⟨N, h₁, h₂⟩).property
  rw [coe_iooOrderIsoResidueSubmodule_apply,
    Submodule.ne_bot_and_ne_top_iff_finrank_eq_one_of_finrank_eq_two _ hL] at h
  exact (maximalIdeal_smul_covBy_iff_finrank_eq_one _).2 h

/-- If the residue space `κ ⊗[R] L ≅ L ⧸ 𝔪 L` is a plane, then `𝔪 L ⋖ N ⋖ L` holds for every
submodule `N` strictly between `𝔪 L` and `L`. -/
theorem maximalIdeal_smul_covBy_and_covBy_iff
    (hL : finrank (ResidueField R) (ResidueField R ⊗[R] L) = 2) :
    maximalIdeal R • L ⋖ N ∧ N ⋖ L ↔ maximalIdeal R • L < N ∧ N < L :=
  ⟨fun h ↦ ⟨h.1.lt, h.2.lt⟩, fun ⟨h₁, h₂⟩ ↦
    ⟨maximalIdeal_smul_covBy_of_lt_of_lt hL h₁ h₂, h₂, fun _ h h' ↦
      (maximalIdeal_smul_covBy_of_lt_of_lt hL (h₁.trans h) h').2 h₁ h⟩⟩

/-- If the residue space `κ ⊗[R] L ≅ L ⧸ 𝔪 L` is a plane, then a submodule `N` of `L` covering
`𝔪 L` is covered by `L`. -/
theorem covBy_of_maximalIdeal_smul_covBy
    (hL : finrank (ResidueField R) (ResidueField R ⊗[R] L) = 2)
    (h : maximalIdeal R • L ⋖ N) (hNL : N ≤ L) : N ⋖ L := by
  refine ((maximalIdeal_smul_covBy_and_covBy_iff hL).2 ⟨h.lt, hNL.lt_of_ne ?_⟩).2
  rintro rfl
  have h₁ := (maximalIdeal_smul_covBy_iff_finrank_eq_one ⟨N, h.le, le_rfl⟩).1 h
  rw [iccOrderIsoResidueSubmodule_right, finrank_top, hL] at h₁
  omega

variable (L) in
/-- **The fibre over `𝔪 L`.** If the residue space `κ ⊗[R] L ≅ L ⧸ 𝔪 L` is a plane, then the
submodules `N` with `𝔪 L ⋖ N ⋖ L` correspond to the points of its projective line. -/
noncomputable def covByCovByEquivProjectivization
    (hL : finrank (ResidueField R) (ResidueField R ⊗[R] L) = 2) :
    {N : Submodule R V // maximalIdeal R • L ⋖ N ∧ N ⋖ L} ≃
      ℙ (ResidueField R) (ResidueField R ⊗[R] L) :=
  (Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun h ↦
    ⟨CovBy.le, covBy_of_maximalIdeal_smul_covBy hL h⟩).trans (covByEquivProjectivization L)

/-- The line corresponding to `N` is the subspace corresponding to `N` under
`Submodule.iccOrderIsoResidueSubmodule`. -/
@[simp]
theorem submodule_covByCovByEquivProjectivization
    (hL : finrank (ResidueField R) (ResidueField R ⊗[R] L) = 2)
    (N : {N : Submodule R V // maximalIdeal R • L ⋖ N ∧ N ⋖ L}) :
    (covByCovByEquivProjectivization L hL N).submodule =
      iccOrderIsoResidueSubmodule L ⟨N.val, N.property.1.le, N.property.2.le⟩ := by
  simp [covByCovByEquivProjectivization]

/-- For `x ∈ L`, the vector `1 ⊗ x` lies in the line corresponding to `N` exactly when `x` lies
in `N`. -/
theorem one_tmul_mem_submodule_covByCovByEquivProjectivization_iff
    (hL : finrank (ResidueField R) (ResidueField R ⊗[R] L) = 2)
    (N : {N : Submodule R V // maximalIdeal R • L ⋖ N ∧ N ⋖ L}) (x : L) :
    (1 : ResidueField R) ⊗ₜ[R] x ∈ (covByCovByEquivProjectivization L hL N).submodule ↔
      (x : V) ∈ N.val := by
  rw [submodule_covByCovByEquivProjectivization, one_tmul_mem_iccOrderIsoResidueSubmodule_iff]

/-- A vector `x ∈ L` lies in the submodule corresponding to a point `p` exactly when `1 ⊗ x` lies in
the line `p`. -/
@[simp]
theorem mem_covByCovByEquivProjectivization_symm_apply_iff
    (hL : finrank (ResidueField R) (ResidueField R ⊗[R] L) = 2)
    (p : ℙ (ResidueField R) (ResidueField R ⊗[R] L)) (x : L) :
    (x : V) ∈ ((covByCovByEquivProjectivization L hL).symm p).val ↔
      (1 : ResidueField R) ⊗ₜ[R] x ∈ p.submodule := by
  rw [← one_tmul_mem_submodule_covByCovByEquivProjectivization_iff hL, Equiv.apply_symm_apply]

end Plane

end Submodule
