/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Basic
public import TauCeti.RingTheory.MvPowerSeries.Equiv

import TauCeti.Data.Fin.Basic
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Splitting the variables of `A⟨X₁, …, X_N, Y₁, …, Y_M⟩`

For a nonarchimedean ring `A`, a restricted power series in `N + M` variables is a restricted
power series in the last `M` variables whose coefficients are restricted power series in the first
`N` variables. This file gives the ring isomorphism

```text
A⟨X₁, …, X_N, Y₁, …, Y_M⟩ ≃ A⟨X₁, …, X_N⟩⟨Y₁, …, Y_M⟩
```

by its coefficients, and shows that it is a homeomorphism. No completion is taken, and `A`
need not be complete or Hausdorff. It serves to compose presentations of topological algebras by
restricted power series.

## Main definitions

* `TauCeti.Huber.tateSeries.splitRingEquiv`: the isomorphism.

## Main results

* `TauCeti.Huber.tateSeries.coeff_coeff_splitRingEquiv`: its coefficients.
* `TauCeti.Huber.tateSeries.continuous_splitRingEquiv` and
  `TauCeti.Huber.tateSeries.continuous_splitRingEquiv_symm`: it is a homeomorphism.
* `TauCeti.Huber.tateSeries.splitRingEquiv_renameAlgHom_castAddEmb`: a series in the first `N`
  variables goes to a constant series.
* `TauCeti.Huber.tateSeries.splitRingEquiv_X_castAdd` and
  `TauCeti.Huber.tateSeries.splitRingEquiv_X_natAdd`: its values on the variables.
* `TauCeti.Huber.tateSeries.splitRingEquiv_pderiv_natAdd`: it commutes with the partial derivatives
  in the last `M` variables.
* `TauCeti.Huber.tateSeries.splitRingEquiv_mem_tateSeriesPlus_iff`: it respects the subrings of
  series with coefficients in a subring of `A`, and
  `TauCeti.Huber.tateSeries.map_splitRingEquiv_tateSeriesPlus` states this for the image.
* `TauCeti.Huber.tateSeries.jacobian_append_renameAlgHom`: the Jacobian determinant of a family of
  series in the first block, followed by a family of series in all variables.

## References

* R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*, Vieweg (1996), §1.7.
-/

public section

open Filter Topology
open Finsupp (blockExponent blockExponent_natAdd blockExponent_zero_left blockExponent_zero_right)
open MvPowerSeries (coeff_coeff_finAddAlgEquiv finAddAlgEquiv)

namespace TauCeti.Huber.tateSeries

variable {N M : ℕ} {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]

private theorem isWeightedRestricted_coeff_finAddAlgEquiv (f : tateSeries (N + M) A)
    (b : Fin M →₀ ℕ) :
    IsWeightedRestricted (fun _ : Fin N ↦ ({1} : Set A))
      (MvPowerSeries.coeff b (finAddAlgEquiv A N M (f : MvPowerSeries (Fin (N + M)) A))) := by
  have hf := mem_weightedRestrictedSubring.mp f.property
  rw [isWeightedRestricted_iff] at hf ⊢
  intro U
  have hinj : Function.Injective fun a : Fin N →₀ ℕ ↦ blockExponent (a, b) :=
    blockExponent.injective.comp (Prod.mk_left_injective b)
  filter_upwards [hinj.tendsto_cofinite.eventually (hf U)] with a ha
  rw [weightMul_one_weight] at ha ⊢
  rwa [coeff_coeff_finAddAlgEquiv]

/-- The inclusion of the restricted series into the formal power series. It is an abbreviation, so
that the lemmas about `Subring.subtype` apply to it in this file. -/
private noncomputable abbrev toFormal : tateSeries N A →+* MvPowerSeries (Fin N) A :=
  (weightedRestrictedSubring (fun _ : Fin N ↦ ({1} : Set A)) isWeightFamily_one_weight).subtype

private theorem toFormal_apply (g : tateSeries N A) :
    toFormal g = (g : MvPowerSeries (Fin N) A) := rfl

/-- The coefficients of the splitting of `f`, as restricted series in the first block. -/
private noncomputable def slices (f : tateSeries (N + M) A) :
    MvPowerSeries (Fin M) (tateSeries N A) :=
  fun b ↦ ⟨MvPowerSeries.coeff b (finAddAlgEquiv A N M (f : MvPowerSeries (Fin (N + M)) A)),
    mem_weightedRestrictedSubring.mpr (isWeightedRestricted_coeff_finAddAlgEquiv f b)⟩

private theorem map_slices (f : tateSeries (N + M) A) :
    MvPowerSeries.map toFormal (slices f) =
      finAddAlgEquiv A N M (f : MvPowerSeries (Fin (N + M)) A) :=
  MvPowerSeries.ext fun _ ↦ rfl

private theorem isWeightedRestricted_slices (f : tateSeries (N + M) A) :
    IsWeightedRestricted (fun _ : Fin M ↦ ({1} : Set (tateSeries N A))) (slices f) := by
  rw [isWeightedRestricted_one_weight_iff,
    (hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).tendsto_right_iff]
  intro U _
  have hf := (mem_weightedRestrictedSubring.mp f.property).finite_coeff_notMem U
  refine ((hf.preimage blockExponent.injective.injOn).image Prod.snd).subset fun b hb ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, SetLike.mem_coe, mem_weightedNhd,
    not_forall] at hb
  obtain ⟨a, ha⟩ := hb
  refine ⟨(a, b), ?_, rfl⟩
  rw [weightMul_one_weight] at ha
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, weightMul_one_weight]
  rwa [← coeff_coeff_finAddAlgEquiv]

private theorem isWeightedRestricted_finAddAlgEquiv_symm (g : tateSeries M (tateSeries N A)) :
    IsWeightedRestricted (fun _ : Fin (N + M) ↦ ({1} : Set A)) ((finAddAlgEquiv A N M).symm
      (MvPowerSeries.map toFormal
        (g : MvPowerSeries (Fin M) (tateSeries N A)))) := by
  rw [isWeightedRestricted_iff]
  intro U
  have hg := (isWeightedRestricted_one_weight_iff.mp
    (mem_weightedRestrictedSubring.mp g.property)).eventually
      ((hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).mem_of_mem (i := U) trivial)
  have hfin := hg.biUnion fun b _ ↦ ((mem_weightedRestrictedSubring.mp
    (MvPowerSeries.coeff b (g : MvPowerSeries (Fin M)
      (tateSeries N A))).property).finite_coeff_notMem U).image fun a ↦ blockExponent (a, b)
  refine hfin.subset fun ν hν ↦ ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := blockExponent.surjective ν
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, weightMul_one_weight] at hν
  rw [← coeff_coeff_finAddAlgEquiv, AlgEquiv.apply_symm_apply, MvPowerSeries.coeff_map,
    toFormal_apply] at hν
  simp only [Set.mem_iUnion]
  refine ⟨b, fun hb ↦ hν ?_, a, ?_, rfl⟩
  · simpa only [weightMul_one_weight] using mem_weightedNhd.mp hb a
  · simpa only [Set.mem_ofPred_eq, weightMul_one_weight] using hν

private theorem map_subtype_injective : Function.Injective
    (MvPowerSeries.map (σ := Fin M) (toFormal (N := N) (A := A))) :=
  MvPowerSeries.map_injective toFormal Subtype.val_injective

/-- **Splitting the variables**: `A⟨X₁, …, X_N, Y₁, …, Y_M⟩ ≃+* A⟨X₁, …, X_N⟩⟨Y₁, …, Y_M⟩`. -/
noncomputable def splitRingEquiv : tateSeries (N + M) A ≃+* tateSeries M (tateSeries N A) where
  toFun f := ⟨slices f, mem_weightedRestrictedSubring.mpr (isWeightedRestricted_slices f)⟩
  invFun g := ⟨(finAddAlgEquiv A N M).symm (MvPowerSeries.map toFormal g),
    mem_weightedRestrictedSubring.mpr (isWeightedRestricted_finAddAlgEquiv_symm g)⟩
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
      MvPowerSeries.coeff (blockExponent (a, b)) (f : MvPowerSeries (Fin (N + M)) A) :=
  coeff_coeff_finAddAlgEquiv _ a b

/-- The coefficient of `Xᵃ Yᵇ` in the joined series. -/
@[simp]
theorem coeff_blockExponent_splitRingEquiv_symm (g : tateSeries M (tateSeries N A))
    (b : Fin M →₀ ℕ) (a : Fin N →₀ ℕ) :
    MvPowerSeries.coeff (blockExponent (a, b))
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
    obtain ⟨p, rfl⟩ := blockExponent.surjective ν
    exact h p.2 p.1, fun h b a ↦ h _⟩

/-- The splitting identifies `R⟨X, Y⟩` with `R⟨X⟩⟨Y⟩` for a subring `R` of `A`. -/
theorem splitRingEquiv_mem_tateSeriesPlus_iff {R : Subring A} {f : tateSeries (N + M) A} :
    splitRingEquiv f ∈ tateSeriesPlus M (tateSeries N A) (tateSeriesPlus N A R) ↔
      f ∈ tateSeriesPlus (N + M) A R := by
  simp only [mem_tateSeriesPlus_iff, coeff_coeff_splitRingEquiv]
  exact ⟨fun h ν ↦ by
    obtain ⟨p, rfl⟩ := blockExponent.surjective ν
    exact h p.2 p.1, fun h b a ↦ h _⟩

/-- The splitting maps the subring `R⟨X, Y⟩` onto `R⟨X⟩⟨Y⟩` for a subring `R` of `A`. -/
theorem map_splitRingEquiv_tateSeriesPlus (R : Subring A) :
    (tateSeriesPlus (N + M) A R).map ((splitRingEquiv :
        tateSeries (N + M) A ≃+* tateSeries M (tateSeries N A)) : _ →+* _) =
      tateSeriesPlus M (tateSeries N A) (tateSeriesPlus N A R) := by
  ext g
  rw [Subring.map_equiv_eq_comap_symm, Subring.mem_comap, ← splitRingEquiv_mem_tateSeriesPlus_iff,
    RingHom.coe_coe, RingEquiv.apply_symm_apply]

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
    simpa [blockExponent_zero_right] using MvPowerSeries.coeff_embDomain_rename (Fin.castAddEmb M)
      (f : MvPowerSeries (Fin N) A) a
  · obtain ⟨j, hj⟩ := DFunLike.ne_iff.mp hb
    exact MvPowerSeries.coeff_rename_eq_zero_of_apply_ne_zero (Fin.castAddEmb M)
      (f : MvPowerSeries (Fin N) A) (j := Fin.natAdd N j)
      (fun ⟨i, h⟩ ↦ Fin.castAdd_ne_natAdd i j h) (by simpa using hj)

/-- Joining a constant series gives the same series in the first block of variables. -/
theorem splitRingEquiv_symm_algebraMap (f : tateSeries N A) :
    (splitRingEquiv : tateSeries (N + M) A ≃+* tateSeries M (tateSeries N A)).symm
        (algebraMap (tateSeries N A) (tateSeries M (tateSeries N A)) f) =
      renameAlgHom (Fin.castAddEmb M) f := by
  rw [← splitRingEquiv_renameAlgHom_castAddEmb, RingEquiv.symm_apply_apply]

/-- The splitting respects the `A`-algebra structures: a constant of `A` splits to the constant
series at that constant. -/
theorem splitRingEquiv_algebraMap (a : A) :
    splitRingEquiv (algebraMap A (tateSeries (N + M) A) a) =
      algebraMap (tateSeries N A) (tateSeries M (tateSeries N A))
        (algebraMap A (tateSeries N A) a) := by
  rw [← AlgHom.commutes (renameAlgHom (Fin.castAddEmb M)) a,
    splitRingEquiv_renameAlgHom_castAddEmb]

/-- A constant of `A` splits to the constant series at that constant. -/
@[simp]
theorem splitRingEquiv_weightedC (a : A) :
    splitRingEquiv (weightedC (fun _ : Fin (N + M) ↦ ({1} : Set A)) isWeightFamily_one_weight a) =
      weightedC (fun _ : Fin M ↦ ({1} : Set (tateSeries N A))) isWeightFamily_one_weight
        (weightedC (fun _ : Fin N ↦ ({1} : Set A)) isWeightFamily_one_weight a) := by
  simpa only [algebraMap_weightedRestrictedSubring] using splitRingEquiv_algebraMap (M := M) a

/-- Joining a constant series gives the same series in the first block of variables. -/
@[simp]
theorem splitRingEquiv_symm_weightedC (f : tateSeries N A) :
    (splitRingEquiv : tateSeries (N + M) A ≃+* tateSeries M (tateSeries N A)).symm
        (weightedC (fun _ : Fin M ↦ ({1} : Set (tateSeries N A))) isWeightFamily_one_weight f) =
      renameAlgHom (Fin.castAddEmb M) f := by
  simpa only [algebraMap_weightedRestrictedSubring] using splitRingEquiv_symm_algebraMap (M := M) f

/-- A variable of the first block splits to the constant series at that variable. -/
@[simp]
theorem splitRingEquiv_X_castAdd (i : Fin N) :
    splitRingEquiv (X (N + M) A (Fin.castAdd M i)) =
      algebraMap (tateSeries N A) (tateSeries M (tateSeries N A)) (X N A i) := by
  rw [← splitRingEquiv_renameAlgHom_castAddEmb, renameAlgHom_X, Fin.castAddEmb_apply]

/-- Joining the constant series at a variable gives that variable of the first block. This is not a
`simp` lemma, because `simp` already rewrites `algebraMap` on its left-hand side. -/
theorem splitRingEquiv_symm_algebraMap_X (i : Fin N) :
    (splitRingEquiv : tateSeries (N + M) A ≃+* tateSeries M (tateSeries N A)).symm
        (algebraMap (tateSeries N A) (tateSeries M (tateSeries N A)) (X N A i)) =
      X (N + M) A (Fin.castAdd M i) := by
  rw [← splitRingEquiv_X_castAdd, RingEquiv.symm_apply_apply]

/-- A variable of the last block splits to the corresponding variable over `A⟨X₁, …, X_N⟩`. -/
@[simp]
theorem splitRingEquiv_X_natAdd (j : Fin M) :
    splitRingEquiv (X (N + M) A (Fin.natAdd N j)) = X M (tateSeries N A) j := by
  refine Subtype.ext <| MvPowerSeries.ext fun b ↦ Subtype.ext <| MvPowerSeries.ext fun a ↦ ?_
  have h : blockExponent ((0 : Fin N →₀ ℕ), Finsupp.single j 1) =
      Finsupp.single (Fin.natAdd N j) 1 := by
    simp [blockExponent_zero_left, Finsupp.embDomain_single]
  simp only [coeff_coeff_splitRingEquiv, coe_X, MvPowerSeries.coeff_X]
  simp only [← h, blockExponent.injective.eq_iff]
  by_cases hb : b = Finsupp.single j 1 <;> simp [hb, MvPowerSeries.coeff_one]

/-- Joining a variable over `A⟨X₁, …, X_N⟩` gives the corresponding variable of the last block. -/
@[simp]
theorem splitRingEquiv_symm_X (j : Fin M) :
    (splitRingEquiv : tateSeries (N + M) A ≃+* tateSeries M (tateSeries N A)).symm
        (X M (tateSeries N A) j) = X (N + M) A (Fin.natAdd N j) := by
  rw [← splitRingEquiv_X_natAdd, RingEquiv.symm_apply_apply]

/-- The splitting commutes with the partial derivatives in the last block of variables. -/
theorem splitRingEquiv_pderiv_natAdd (j : Fin M) (f : tateSeries (N + M) A) :
    splitRingEquiv (pderiv (Fin.natAdd N j) f) = pderiv j (splitRingEquiv f) := by
  refine Subtype.ext <| MvPowerSeries.ext fun b ↦ Subtype.ext <| MvPowerSeries.ext fun a ↦ ?_
  have h : blockExponent (a, b + Finsupp.single j 1) =
      blockExponent (a, b) + Finsupp.single (Fin.natAdd N j) 1 := by
    simpa [blockExponent_zero_left, Finsupp.embDomain_single] using
      map_add blockExponent (a, b) (0, Finsupp.single j 1)
  rw [coeff_coeff_splitRingEquiv, coe_pderiv, coe_pderiv, MvPowerSeries.coeff_pderiv,
    MvPowerSeries.coeff_pderiv, ← h, blockExponent_natAdd,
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
  · have hj : Fin.natAdd N j ∉ Set.range (Fin.castAddEmb M) := fun ⟨l, hl⟩ ↦
      Fin.castAdd_ne_natAdd l j hl
    simpa using pderiv_renameAlgHom_of_notMem_range (Fin.castAddEmb M) hj (F i)
  · simp
  · simp

end TauCeti.Huber.tateSeries
