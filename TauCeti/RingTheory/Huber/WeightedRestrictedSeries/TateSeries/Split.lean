/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Basic

import TauCeti.RingTheory.MvPowerSeries.Equiv

/-!
# Splitting the variables of `A⟨X₁, …, X_N, Y₁, …, Y_M⟩`

For a nonarchimedean ring `A`, a restricted power series in `N + M` variables is a restricted
power series in the last `M` variables whose coefficients are restricted power series in the first
`N` variables. This file gives the ring isomorphism

```text
A⟨X₁, …, X_N, Y₁, …, Y_M⟩ ≃ A⟨X₁, …, X_N⟩⟨Y₁, …, Y_M⟩
```

by its coefficients, and shows that it is a homeomorphism. No completion is taken and `A` is
neither complete nor Hausdorff. It serves to compose presentations of topological algebras by
restricted power series.

## Main definitions

* `TauCeti.Huber.tateSeries.splitRingEquiv`: the isomorphism.

## Main results

* `TauCeti.Huber.tateSeries.coeff_coeff_splitRingEquiv`: its coefficients.
* `TauCeti.Huber.tateSeries.continuous_splitRingEquiv` and
  `TauCeti.Huber.tateSeries.continuous_splitRingEquiv_symm`: it is a homeomorphism.
* `TauCeti.Huber.tateSeries.splitRingEquiv_renameAlgHom_castAddEmb`: a series in the first `N`
  variables goes to a constant series.
* `TauCeti.Huber.tateSeries.splitRingEquiv_pderiv_natAdd`: it commutes with the partial derivatives
  in the last `M` variables.
* `TauCeti.Huber.tateSeries.splitRingEquiv_mem_tateSeriesPlus_iff`: it respects the subrings of
  series with coefficients in a subring of `A`.
* `TauCeti.Huber.tateSeries.jacobian_append_renameAlgHom`: the Jacobian determinant of a family of
  series in the first block, followed by a family of series in all variables.

## References

* R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*, Vieweg (1996), §1.7.
-/

public section

open Filter Topology

namespace TauCeti.Huber.tateSeries

variable {N M : ℕ}

/-- The exponent of the monomial `Xᵃ Yᵇ` in the variables `X₁, …, X_N, Y₁, …, Y_M`. -/
noncomputable def blockExponent (b : Fin M →₀ ℕ) (a : Fin N →₀ ℕ) : Fin (N + M) →₀ ℕ :=
  a.embDomain (Fin.castAddEmb M) + b.embDomain (Fin.natAddEmb N)

@[simp]
theorem blockExponent_castAdd (b : Fin M →₀ ℕ) (a : Fin N →₀ ℕ) (i : Fin N) :
    blockExponent b a (Fin.castAdd M i) = a i := by
  have h : b.embDomain (Fin.natAddEmb N) (Fin.castAdd M i) = 0 :=
    Finsupp.embDomain_of_notMem_range _ _ _ (by
      rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp at this
      omega)
  have h' : a.embDomain (Fin.castAddEmb M) (Fin.castAdd M i) = a i :=
    Finsupp.embDomain_apply_self (Fin.castAddEmb M) a i
  rw [blockExponent, add_apply, h, h', add_zero]

@[simp]
theorem blockExponent_natAdd (b : Fin M →₀ ℕ) (a : Fin N →₀ ℕ) (j : Fin M) :
    blockExponent b a (Fin.natAdd N j) = b j := by
  have h : a.embDomain (Fin.castAddEmb M) (Fin.natAdd N j) = 0 :=
    Finsupp.embDomain_of_notMem_range _ _ _ (by
      rintro ⟨i, hi⟩
      have := congrArg Fin.val hi
      simp at this
      omega)
  have h' : b.embDomain (Fin.natAddEmb N) (Fin.natAdd N j) = b j :=
    Finsupp.embDomain_apply_self (Fin.natAddEmb N) b j
  rw [blockExponent, add_apply, h, h', zero_add]

/-- Every exponent in `N + M` variables splits uniquely into its two blocks. -/
theorem bijective_blockExponent :
    Function.Bijective fun p : (Fin M →₀ ℕ) × (Fin N →₀ ℕ) ↦ blockExponent p.1 p.2 := by
  refine ⟨fun p q h ↦ Prod.ext (Finsupp.ext fun j ↦ ?_) (Finsupp.ext fun i ↦ ?_), fun ν ↦
    ⟨(ν.comapDomain (Fin.natAdd N) (Fin.natAdd_injective M N).injOn,
      ν.comapDomain (Fin.castAdd M) (Fin.castAdd_injective N M).injOn), Finsupp.ext fun l ↦ ?_⟩⟩
  · simpa using DFunLike.congr_fun h (Fin.natAdd N j)
  · simpa using DFunLike.congr_fun h (Fin.castAdd M i)
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l <;> simp

theorem blockExponent_add_single (b : Fin M →₀ ℕ) (a : Fin N →₀ ℕ) (j : Fin M) :
    blockExponent (b + Finsupp.single j 1) a =
      blockExponent b a + Finsupp.single (Fin.natAdd N j) 1 := by
  simp [blockExponent, Finsupp.embDomain_add, add_assoc]

variable {A : Type*} [CommRing A]

/-- The splitting of the variables on formal power series. -/
private noncomputable def formalSplit :
    MvPowerSeries (Fin (N + M)) A ≃+* MvPowerSeries (Fin M) (MvPowerSeries (Fin N) A) :=
  (MvPowerSeries.renameEquiv A
    (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin N) (Fin M)))).toRingEquiv.trans
    (MvPowerSeries.sumAlgEquiv A A (Fin M) (Fin N)).toRingEquiv

private theorem coeff_coeff_formalSplit (f : MvPowerSeries (Fin (N + M)) A) (b : Fin M →₀ ℕ)
    (a : Fin N →₀ ℕ) :
    MvPowerSeries.coeff a (MvPowerSeries.coeff b (formalSplit f)) =
      MvPowerSeries.coeff (blockExponent b a) f := by
  let e : Fin (N + M) ≃ Fin M ⊕ Fin N := finSumFinEquiv.symm.trans (Equiv.sumComm (Fin N) (Fin M))
  have hexp : b.sumElim a = Finsupp.embDomain e.toEmbedding (blockExponent b a) := by
    ext x
    obtain ⟨l, rfl⟩ := e.surjective x
    -- `embDomain_apply_self` needs the embedding, and the coercions of `e` agree by definition.
    rw [show e l = e.toEmbedding l from rfl, Finsupp.embDomain_apply_self]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l <;> simp [e]
  have h := MvPowerSeries.coeff_coeff_sumAlgEquiv (R := A) (MvPowerSeries.renameEquiv A e f) b a
  refine h.trans ?_
  rw [hexp]
  exact MvPowerSeries.coeff_embDomain_rename e.toEmbedding f (blockExponent b a)

variable [TopologicalSpace A] [NonarchimedeanRing A]

private theorem isWeightedRestricted_coeff_formalSplit (f : tateSeries (N + M) A)
    (b : Fin M →₀ ℕ) :
    IsWeightedRestricted (fun _ : Fin N ↦ ({1} : Set A))
      (MvPowerSeries.coeff b (formalSplit (f : MvPowerSeries (Fin (N + M)) A))) := by
  have hf := mem_weightedRestrictedSubring.mp f.property
  rw [isWeightedRestricted_iff] at hf ⊢
  intro U
  have hinj : Function.Injective (blockExponent b : (Fin N →₀ ℕ) → Fin (N + M) →₀ ℕ) :=
    fun a a' h ↦ congrArg Prod.snd (bijective_blockExponent.injective (a₁ := (b, a))
      (a₂ := (b, a')) h)
  filter_upwards [hinj.tendsto_cofinite.eventually (hf U)] with a ha
  rw [weightMul_one_weight] at ha ⊢
  rwa [coeff_coeff_formalSplit]

/-- The inclusion of the restricted series into the formal power series. It is an abbreviation, so
that the lemmas about `Subring.subtype` apply to it in this file. -/
private noncomputable abbrev toFormal : tateSeries N A →+* MvPowerSeries (Fin N) A :=
  (weightedRestrictedSubring (fun _ : Fin N ↦ ({1} : Set A)) isWeightFamily_one_weight).subtype

private theorem toFormal_apply (g : tateSeries N A) :
    toFormal g = (g : MvPowerSeries (Fin N) A) := rfl

/-- The coefficients of the splitting of `f`, as restricted series in the first block. -/
private noncomputable def slices (f : tateSeries (N + M) A) :
    MvPowerSeries (Fin M) (tateSeries N A) :=
  fun b ↦ ⟨MvPowerSeries.coeff b (formalSplit (f : MvPowerSeries (Fin (N + M)) A)),
    mem_weightedRestrictedSubring.mpr (isWeightedRestricted_coeff_formalSplit f b)⟩

private theorem map_slices (f : tateSeries (N + M) A) :
    MvPowerSeries.map toFormal (slices f) =
      formalSplit (f : MvPowerSeries (Fin (N + M)) A) :=
  MvPowerSeries.ext fun _ ↦ rfl

private theorem isWeightedRestricted_slices (f : tateSeries (N + M) A) :
    IsWeightedRestricted (fun _ : Fin M ↦ ({1} : Set (tateSeries N A))) (slices f) := by
  rw [isWeightedRestricted_one_weight_iff,
    (hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).tendsto_right_iff]
  intro U _
  have hf := (mem_weightedRestrictedSubring.mp f.property).finite_coeff_notMem U
  refine ((hf.preimage bijective_blockExponent.injective.injOn).image Prod.fst).subset
    fun b hb ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, SetLike.mem_coe, mem_weightedNhd,
    not_forall] at hb
  obtain ⟨a, ha⟩ := hb
  refine ⟨(b, a), ?_, rfl⟩
  rw [weightMul_one_weight] at ha
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, weightMul_one_weight]
  rwa [← coeff_coeff_formalSplit]

private theorem isWeightedRestricted_formalSplit_symm (g : tateSeries M (tateSeries N A)) :
    IsWeightedRestricted (fun _ : Fin (N + M) ↦ ({1} : Set A)) (formalSplit.symm
      (MvPowerSeries.map toFormal
        (g : MvPowerSeries (Fin M) (tateSeries N A)))) := by
  rw [isWeightedRestricted_iff]
  intro U
  have hg := (isWeightedRestricted_one_weight_iff.mp
    (mem_weightedRestrictedSubring.mp g.property)).eventually
      ((hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).mem_of_mem (i := U) trivial)
  have hfin := hg.biUnion fun b _ ↦ ((mem_weightedRestrictedSubring.mp
    (MvPowerSeries.coeff b (g : MvPowerSeries (Fin M)
      (tateSeries N A))).property).finite_coeff_notMem U).image (blockExponent b)
  refine hfin.subset fun ν hν ↦ ?_
  obtain ⟨⟨b, a⟩, rfl⟩ := bijective_blockExponent.surjective ν
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, weightMul_one_weight] at hν
  rw [← coeff_coeff_formalSplit, RingEquiv.apply_symm_apply, MvPowerSeries.coeff_map,
    toFormal_apply] at hν
  simp only [Set.mem_iUnion]
  refine ⟨b, fun hb ↦ hν ?_, a, ?_, rfl⟩
  · simpa only [weightMul_one_weight] using mem_weightedNhd.mp hb a
  · simpa only [Set.mem_ofPred_eq, weightMul_one_weight] using hν

private theorem map_subtype_injective : Function.Injective
    (MvPowerSeries.map (σ := Fin M) (toFormal (N := N) (A := A))) :=
  fun p q h ↦ MvPowerSeries.ext fun b ↦ Subtype.ext <| by
    simpa only [MvPowerSeries.coeff_map, toFormal_apply] using congrArg (MvPowerSeries.coeff b) h

/-- **Splitting the variables**: `A⟨X₁, …, X_N, Y₁, …, Y_M⟩ ≃+* A⟨X₁, …, X_N⟩⟨Y₁, …, Y_M⟩`. -/
noncomputable def splitRingEquiv : tateSeries (N + M) A ≃+* tateSeries M (tateSeries N A) where
  toFun f := ⟨slices f, mem_weightedRestrictedSubring.mpr (isWeightedRestricted_slices f)⟩
  invFun g := ⟨formalSplit.symm (MvPowerSeries.map toFormal g),
    mem_weightedRestrictedSubring.mpr (isWeightedRestricted_formalSplit_symm g)⟩
  left_inv f := Subtype.ext <| by simp [map_slices]
  right_inv g := Subtype.ext <| map_subtype_injective <| by simp [map_slices]
  map_mul' f g := Subtype.ext <| map_subtype_injective <| by simp [map_slices]
  map_add' f g := Subtype.ext <| map_subtype_injective <| by simp [map_slices]

/-- The coefficient of `Xᵃ` in the coefficient of `Yᵇ` is the coefficient of `Xᵃ Yᵇ`. -/
@[simp]
theorem coeff_coeff_splitRingEquiv (f : tateSeries (N + M) A) (b : Fin M →₀ ℕ)
    (a : Fin N →₀ ℕ) :
    MvPowerSeries.coeff a ((MvPowerSeries.coeff b (splitRingEquiv f :
      MvPowerSeries (Fin M) (tateSeries N A)) : tateSeries N A) : MvPowerSeries (Fin N) A) =
      MvPowerSeries.coeff (blockExponent b a) (f : MvPowerSeries (Fin (N + M)) A) :=
  coeff_coeff_formalSplit _ b a

/-- The coefficient of `Xᵃ Yᵇ` in the joined series. -/
@[simp]
theorem coeff_blockExponent_splitRingEquiv_symm (g : tateSeries M (tateSeries N A))
    (b : Fin M →₀ ℕ) (a : Fin N →₀ ℕ) :
    MvPowerSeries.coeff (blockExponent b a)
      (splitRingEquiv.symm g : MvPowerSeries (Fin (N + M)) A) =
      MvPowerSeries.coeff a ((MvPowerSeries.coeff b (g : MvPowerSeries (Fin M) (tateSeries N A)) :
        tateSeries N A) : MvPowerSeries (Fin N) A) := by
  rw [← coeff_coeff_splitRingEquiv, RingEquiv.apply_symm_apply]

/-- The splitting respects the condition that all coefficients lie in an additive subgroup. -/
theorem splitRingEquiv_mem_weightedNhd_iff {U : AddSubgroup A} {f : tateSeries (N + M) A} :
    splitRingEquiv f ∈ weightedNhd (fun _ : Fin M ↦ ({1} : Set (tateSeries N A)))
        isWeightFamily_one_weight
        (weightedNhd (fun _ : Fin N ↦ ({1} : Set A)) isWeightFamily_one_weight U) ↔
      f ∈ weightedNhd (fun _ : Fin (N + M) ↦ ({1} : Set A)) isWeightFamily_one_weight U := by
  simp only [mem_weightedNhd, weightMul_one_weight, coeff_coeff_splitRingEquiv]
  exact ⟨fun h ν ↦ by
    obtain ⟨p, rfl⟩ := bijective_blockExponent.surjective ν
    exact h p.1 p.2, fun h b a ↦ h _⟩

/-- The splitting identifies `R⟨X, Y⟩` with `R⟨X⟩⟨Y⟩` for a subring `R` of `A`. -/
theorem splitRingEquiv_mem_tateSeriesPlus_iff {R : Subring A} {f : tateSeries (N + M) A} :
    splitRingEquiv f ∈ tateSeriesPlus M (tateSeries N A) (tateSeriesPlus N A R) ↔
      f ∈ tateSeriesPlus (N + M) A R := by
  simp only [mem_tateSeriesPlus_iff, coeff_coeff_splitRingEquiv]
  exact ⟨fun h ν ↦ by
    obtain ⟨p, rfl⟩ := bijective_blockExponent.surjective ν
    exact h p.1 p.2, fun h b a ↦ h _⟩

/-- The splitting of the variables is continuous. -/
theorem continuous_splitRingEquiv :
    Continuous (splitRingEquiv : tateSeries (N + M) A ≃+* tateSeries M (tateSeries N A)) := by
  refine continuous_of_continuousAt_zero splitRingEquiv ?_
  rw [ContinuousAt, map_zero,
    (hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).tendsto_right_iff]
  intro V _
  obtain ⟨U, -, hU⟩ := (hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).mem_iff.mp
    (V.isOpen.mem_nhds V.zero_mem)
  filter_upwards [(hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).mem_of_mem
    (i := U) trivial] with f hf
  exact weightedNhd_mono hU (splitRingEquiv_mem_weightedNhd_iff.mpr hf)

/-- Joining the two blocks of variables is continuous. -/
theorem continuous_splitRingEquiv_symm : Continuous
    (splitRingEquiv : tateSeries (N + M) A ≃+* tateSeries M (tateSeries N A)).symm := by
  refine continuous_of_continuousAt_zero
    (splitRingEquiv : tateSeries (N + M) A ≃+* tateSeries M (tateSeries N A)).symm ?_
  rw [ContinuousAt, map_zero,
    (hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).tendsto_right_iff]
  intro U _
  filter_upwards [(isOpen_weightedNhd isWeightFamily_one_weight
    (isOpen_weightedNhd isWeightFamily_one_weight U.isOpen)).mem_nhds (zero_mem _)] with g hg
  exact splitRingEquiv_mem_weightedNhd_iff.mp (by rwa [RingEquiv.apply_symm_apply])

/-- A series in the first block of variables splits to a constant series. -/
@[simp]
theorem splitRingEquiv_renameAlgHom_castAddEmb (f : tateSeries N A) :
    splitRingEquiv (renameAlgHom (Fin.castAddEmb M) f) =
      algebraMap (tateSeries N A) (tateSeries M (tateSeries N A)) f := by
  refine Subtype.ext <| MvPowerSeries.ext fun b ↦ Subtype.ext <| MvPowerSeries.ext fun a ↦ ?_
  rw [coeff_coeff_splitRingEquiv, coe_renameAlgHom, coe_algebraMap, MvPowerSeries.coeff_C]
  split_ifs with hb
  · subst hb
    simpa [blockExponent] using MvPowerSeries.coeff_embDomain_rename (Fin.castAddEmb M)
      (f : MvPowerSeries (Fin N) A) a
  · obtain ⟨j, hj⟩ := DFunLike.ne_iff.mp hb
    refine MvPowerSeries.coeff_rename_eq_zero _ _ ?_
    rintro ⟨c, hc⟩
    refine hj ?_
    rw [← blockExponent_natAdd b a j, ← hc]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨i, hi⟩
      have := congrArg Fin.val hi
      simp at this
      omega)

/-- The splitting commutes with the partial derivatives in the last block of variables. -/
theorem splitRingEquiv_pderiv_natAdd (j : Fin M) (f : tateSeries (N + M) A) :
    splitRingEquiv (pderiv (Fin.natAdd N j) f) = pderiv j (splitRingEquiv f) := by
  refine Subtype.ext <| MvPowerSeries.ext fun b ↦ Subtype.ext <| MvPowerSeries.ext fun a ↦ ?_
  rw [coeff_coeff_splitRingEquiv, coe_pderiv, coe_pderiv, MvPowerSeries.coeff_pderiv,
    MvPowerSeries.coeff_pderiv, ← blockExponent_add_single, blockExponent_natAdd,
    ← coeff_coeff_splitRingEquiv]
  simp only [← Nat.cast_succ, mul_comm _ ((_ : ℕ) : A), mul_comm _ ((_ : ℕ) : tateSeries N A),
    ← nsmul_eq_mul, AddSubmonoidClass.coe_nsmul, map_nsmul]

/-- The Jacobian matrix of `N` series in the first block of variables and `M` arbitrary series is
block triangular, so its determinant is the product of the two diagonal determinants. -/
theorem jacobian_append_renameAlgHom (F : Fin N → tateSeries N A)
    (H : Fin M → tateSeries (N + M) A) :
    jacobian (Fin.append (fun i ↦ renameAlgHom (Fin.castAddEmb M) (F i)) H) =
      renameAlgHom (Fin.castAddEmb M) (jacobian F) *
        (Matrix.of fun i j ↦ pderiv (Fin.natAdd N j) (H i)).det := by
  rw [jacobian_def, ← Matrix.det_submatrix_equiv_self finSumFinEquiv, jacobian_def,
    AlgHom.map_det, ← Matrix.det_fromBlocks_zero₁₂ _
      (Matrix.of fun i j ↦ pderiv (Fin.castAdd M j) (H i))]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  rcases i with i | i <;> rcases j with j | j
  · simpa using pderiv_renameAlgHom_apply (Fin.castAddEmb M) j (F i)
  · have hj : Fin.natAdd N j ∉ Set.range (Fin.castAddEmb M) := by
      rintro ⟨l, hl⟩
      have := congrArg Fin.val hl
      simp at this
      omega
    simpa using pderiv_renameAlgHom_of_notMem_range (Fin.castAddEmb M) hj (F i)
  · simp
  · simp

end TauCeti.Huber.tateSeries
