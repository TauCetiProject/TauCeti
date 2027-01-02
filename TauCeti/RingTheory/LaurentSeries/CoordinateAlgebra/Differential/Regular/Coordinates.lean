/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Differential.Regular.Sequence
public import TauCeti.Topology.Algebra.Module.ContinuousDualBasis
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import TauCeti.RingTheory.Derivation.Basic

/-!
# Coordinates on the conormal and normal modules of the regular tuples

Let `A` be the coordinate algebra of the `ι`-tuples of Laurent series, with the coordinates
`q_(i,j)`, `i ∈ ι`, `j ∈ ℤ`, and `I` the ideal of the tuples of power series
(`TauCeti.LaurentCoordinateAlgebra.regularIdeal`). In Drinfeld–Sokolov coordinates these are the
functions on opers on the punctured disc, and the ideal of the opers on the disc.

The negative coordinates `q_(i,j)`, `j < 0`, lie in `I`. Their classes form a topological basis of
the conormal module `I ⧸ closure (I ^ 2)`: the class of `f` is the sum of the convergent series

`[f] = ∑_(i ∈ ι, j < 0) (∂f/∂q_(i,j) mod I) [q_(i,j)]`

over all pairs `(i,j)` with `i ∈ ι` and `j < 0`, and the coefficients are unique. So `f ∈ I` lies in
the closure of `I ^ 2` exactly when its derivatives in the negative coordinates vanish on the
regular tuples (`TauCeti.LaurentCoordinateAlgebra.mem_closure_regularIdeal_sq_iff`).

The **normal module** is the module of the continuous linear functionals on the conormal module with
values in the discrete ring `A ⧸ I`. For finite `ι` the coefficients in the expansion above form a
basis of it (`TauCeti.LaurentCoordinateAlgebra.normalBasis`). So the normal module is free, in
particular projective, on the negative coordinates. If `k` is nontrivial, finiteness of `ι` is
necessary for this basis: for infinite `ι` the sum of the coefficients at the `q_(i,-1)` over all
`i` is a continuous functional, but not a finite combination of the coefficients.

## Main definitions

* `TauCeti.LaurentCoordinateAlgebra.conormalCoord`: the class of `q_(i,j)`, `j < 0`.
* `TauCeti.LaurentCoordinateAlgebra.conormalCoeff`: the coefficient at `q_(i,j)`.
* `TauCeti.LaurentCoordinateAlgebra.normalBasis`: the basis of the normal module.

## Main results

* `TauCeti.LaurentCoordinateAlgebra.hasSum_conormalCoeff_smul_conormalCoord`: the expansion of an
  element of the conormal module.
* `TauCeti.LaurentCoordinateAlgebra.mem_closure_regularIdeal_sq_iff`: the closure of `I ^ 2`.

## References

* E. Frenkel, D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4.4, for the conormal module of `Op(D)` in `Op(D×)`.
-/

public section

noncomputable section

open Filter (Tendsto cofinite eventually_cofinite tendsto_atBot tendsto_comap_iff)
open Topology
open scoped KaehlerDifferential

namespace TauCeti.LaurentCoordinateAlgebra

open CompletedDifferential
open Ideal (toHausdorffReduction toHausdorffReduction_surjective)

variable {ι k : Type*} [CommRing k]

local notation "𝒜" => LaurentCoordinateAlgebra ι k
local notation "𝒜₀" => LaurentCoordinateAlgebra ι k ⧸ regularIdeal ι k
local notation "Ω" => CompletedDifferential ι k

/-! ### The conormal module -/

variable (k) in
/-- The class of the coordinate `q_(i,j)`, `j < 0`, in the conormal module of the regular tuples. -/
def conormalCoord (p : {p : ι × ℤ // p.2 < 0}) : (regularIdeal ι k).HausdorffConormal :=
  toHausdorffReduction _ ⟨coord p.val.1 p.val.2, coord_mem_regularIdeal _ p.property⟩

/-- The definition of the classes of the negative coordinates. -/
theorem conormalCoord_def (p : {p : ι × ℤ // p.2 < 0}) :
    conormalCoord k p =
      toHausdorffReduction _ ⟨coord p.val.1 p.val.2, coord_mem_regularIdeal _ p.property⟩ :=
  (rfl)

/-- The first map of the conormal sequence sends the class of `q_(i,j)` to the class of
`dq_(i,j)`. -/
@[simp]
theorem conormalToDifferential_conormalCoord (p : {p : ι × ℤ // p.2 < 0}) :
    (regularIdeal ι k).conormalToDifferential (d ι k) continuous_d (conormalCoord k p) =
      toHausdorffReduction _ (d ι k (coord p.val.1 p.val.2)) := by
  rw [conormalCoord_def, Ideal.conormalToDifferential_toHausdorffReduction]

private theorem linearMap_comp_coeff_compDer_apply (p : ι × ℤ) (f : 𝒜) :
    (Algebra.linearMap 𝒜 𝒜₀ ∘ₗ coeff p).compDer (d ι k) f =
      Ideal.Quotient.mk (regularIdeal ι k) (coeff p (d ι k f)) := by
  rw [LinearMap.compDer_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
    Ideal.Quotient.algebraMap_eq]

variable (k) in
/-- The coefficient at `q_(i,j)` of an element of the conormal module of the regular tuples: the
functional which sends the class of `f` to the restriction of `∂f/∂q_(i,j)` to the regular tuples.
It is zero for `j ≥ 0` (`TauCeti.LaurentCoordinateAlgebra.conormalCoeff_of_nonneg`). -/
def conormalCoeff (p : ι × ℤ) : (regularIdeal ι k).HausdorffConormal →L[𝒜₀] 𝒜₀ :=
  have h : Continuous fun f ↦ Ideal.Quotient.mk (regularIdeal ι k) (coeff p (d ι k f)) :=
    (QuotientRing.isOpenQuotientMap_mk _).continuous.comp ((continuous_coeff p).comp continuous_d)
  Derivation.liftHausdorffConormal ((Algebra.linearMap 𝒜 𝒜₀ ∘ₗ coeff p).compDer (d ι k)) <|
    h.congr fun f ↦ (linearMap_comp_coeff_compDer_apply p f).symm

/-- The coefficient at `q_(i,j)` of the class of `f` is the restriction of `∂f/∂q_(i,j)`. -/
@[simp]
theorem conormalCoeff_toHausdorffReduction (p : ι × ℤ) (f : regularIdeal ι k) :
    conormalCoeff k p (toHausdorffReduction _ f) =
      Ideal.Quotient.mk _ (coeff p (d ι k (f : 𝒜))) := by
  rw [conormalCoeff, Derivation.liftHausdorffConormal_toHausdorffReduction,
    linearMap_comp_coeff_compDer_apply]

/-- The coefficient at `q_(i,j)` with `j ≥ 0` is zero, since the derivative in the direction of
`q_(i,j)` of a function in the ideal of regular tuples then lies in the ideal. -/
@[simp]
theorem conormalCoeff_of_nonneg {p : ι × ℤ} (hp : 0 ≤ p.2) : conormalCoeff k p = 0 := by
  ext f
  rw [conormalCoeff_toHausdorffReduction, zero_apply, Ideal.Quotient.eq_zero_iff_mem,
    mem_regularIdeal_iff, proj_coeff_d (N := 0) ⟨p, by simpa using hp⟩,
    mem_regularIdeal_iff.1 f.property, map_zero]

/-- The coefficients of the classes of the coordinates. -/
@[simp]
theorem conormalCoeff_conormalCoord [DecidableEq ι] (p : ι × ℤ) (q : {p : ι × ℤ // p.2 < 0}) :
    conormalCoeff k p (conormalCoord k q) = if p = q then 1 else 0 := by
  rw [conormalCoord_def, conormalCoeff_toHausdorffReduction, coeff_d_coord]
  split_ifs <;> simp

/-- **The expansion of an element of the conormal module** in the classes of the negative
coordinates: `c = ∑ c_(i,j) [q_(i,j)]`, where the sum is over all pairs `(i,j)` with `i ∈ ι` and
`j < 0`. -/
theorem hasSum_conormalCoeff_smul_conormalCoord (c : (regularIdeal ι k).HausdorffConormal) :
    HasSum (fun p : {p : ι × ℤ // p.2 < 0} ↦ conormalCoeff k p.val c • conormalCoord k p) c := by
  obtain ⟨f, rfl⟩ := toHausdorffReduction_surjective _ c
  let ρ : Ω →L[𝒜] (regularIdeal ι k).HausdorffConormal :=
    ((regularRetraction ι k).restrictScalars 𝒜).comp (toHausdorffReduction _)
  have hρ (ξ : Ω) : ρ ξ = regularRetraction ι k (toHausdorffReduction _ ξ) := by simp [ρ]
  have h : HasSum (fun p : ι × ℤ ↦ coeff p (d ι k (f : 𝒜)) •
      regularRetraction ι k (toHausdorffReduction _ (d ι k (coord p.1 p.2)))) (ρ (d ι k (f : 𝒜))) :=
    ((hasSum_coeff_smul_d_coord _).mapL ρ).congr_fun fun p ↦ by rw [map_smul, hρ]
  rw [hρ, regularRetraction_d, AlgHom.sectionDerivation_coe] at h
  refine ((hasSum_subtype_iff_of_support_subset (s := {p : ι × ℤ | p.2 < 0}) fun p hp ↦
    by_contra fun h0 ↦ hp ?_).2 h).congr_fun fun p ↦ ?_
  · rw [regularRetraction_d_coord_of_nonneg p.1 (not_lt.1 h0), smul_zero]
  · rw [Function.comp_apply, conormalCoeff_toHausdorffReduction, quotient_mk_smul_of_isScalarTower,
      regularRetraction_d_coord_of_neg p.val.1 p.property, conormalCoord_def]

/-- An element of the conormal module is determined by its coefficients at the negative
coordinates. -/
theorem conormal_ext {c c' : (regularIdeal ι k).HausdorffConormal}
    (h : ∀ p : ι × ℤ, p.2 < 0 → conormalCoeff k p c = conormalCoeff k p c') : c = c' :=
  (hasSum_conormalCoeff_smul_conormalCoord c).unique <|
    (hasSum_conormalCoeff_smul_conormalCoord c').congr_fun fun p ↦ by rw [h _ p.property]

/-- **The closure of the square of the ideal of regular tuples** consists of the functions which
vanish on the regular tuples together with their derivatives in the negative coordinates. -/
theorem mem_closure_regularIdeal_sq_iff {f : 𝒜} :
    f ∈ closure ((regularIdeal ι k ^ 2 : Ideal 𝒜) : Set 𝒜) ↔
      f ∈ regularIdeal ι k ∧ ∀ p : ι × ℤ, p.2 < 0 → coeff p (d ι k f) ∈ regularIdeal ι k := by
  have key (hf : f ∈ regularIdeal ι k) (p : ι × ℤ) :
      conormalCoeff k p (toHausdorffReduction (regularIdeal ι k) ⟨f, hf⟩) = 0 ↔
        coeff p (d ι k f) ∈ regularIdeal ι k := by
    rw [conormalCoeff_toHausdorffReduction, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨fun h ↦ ?_, fun ⟨hf, h⟩ ↦ ?_⟩
  · have hf : f ∈ regularIdeal ι k :=
      closure_minimal (Ideal.pow_le_self two_ne_zero) (isClosed_regularIdeal ι k) h
    refine ⟨hf, fun p _ ↦ (key hf p).1 ?_⟩
    rw [Ideal.toHausdorffReduction_eq_zero_iff_mem_closure_sq.2 h]
    exact map_zero _
  · refine Ideal.toHausdorffReduction_eq_zero_iff_mem_closure_sq (x := ⟨f, hf⟩).1 ?_
    exact conormal_ext fun p hp ↦ ((key hf p).2 (h p hp)).trans (map_zero _).symm

/-! ### The normal module -/

section Finite

variable [Finite ι]

/-- For finite `ι`, the classes of the negative coordinates tend to zero in the conormal module. -/
theorem tendsto_conormalCoord :
    Tendsto (conormalCoord (ι := ι) k) cofinite (𝓝 0) := by
  suffices Tendsto (fun p : {p : ι × ℤ // p.2 < 0} ↦ (⟨coord p.val.1 p.val.2,
      coord_mem_regularIdeal _ p.property⟩ : regularIdeal ι k)) cofinite (𝓝 0) from
    (((toHausdorffReduction (regularIdeal ι k)).continuous.tendsto' 0 0 (map_zero _)).comp
      this).congr fun p ↦ (conormalCoord_def p).symm
  rw [tendsto_subtype_rng]
  refine tendsto_coord.comp (tendsto_comap_iff.2 <| tendsto_atBot.2 fun N ↦ ?_)
  rw [eventually_cofinite]
  refine .of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
  refine (Set.finite_univ.prod (Set.finite_Ioo N 0)).subset ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨trivial, not_le.1 hp, p.property⟩

variable (ι k) in
/-- **The basis of the normal module of the regular tuples** for finite `ι`. The normal module
consists of the continuous functionals on the conormal module with values in the functions on
regular tuples. The members of the basis are the coefficients at the negative coordinates, and the
coordinates of a functional are its values on the classes of the negative coordinates. -/
def normalBasis : Module.Basis {p : ι × ℤ // p.2 < 0} 𝒜₀
    ((regularIdeal ι k).HausdorffConormal →L[𝒜₀] 𝒜₀) :=
  continuousDualBasis (f := fun p ↦ conormalCoeff k p.val) (tendsto_conormalCoord (ι := ι) (k := k))
    (fun p ↦ by classical rw [conormalCoeff_conormalCoord, ite_eq_left rfl])
    (fun p q h ↦ by classical rw [conormalCoeff_conormalCoord, ite_eq_right (h ∘ Subtype.ext)])
    hasSum_conormalCoeff_smul_conormalCoord

/-- The coordinates of a functional are its values on the classes of the negative coordinates. -/
@[simp]
theorem normalBasis_repr_apply (φ : (regularIdeal ι k).HausdorffConormal →L[𝒜₀] 𝒜₀)
    (p : {p : ι × ℤ // p.2 < 0}) : (normalBasis ι k).repr φ p = φ (conormalCoord k p) :=
  continuousDualBasis_repr_apply ..

/-- The members of the basis of the normal module are the coefficients. -/
@[simp]
theorem normalBasis_apply (p : {p : ι × ℤ // p.2 < 0}) :
    normalBasis ι k p = conormalCoeff k p.val :=
  continuousDualBasis_apply ..

/-- The normal module of the regular tuples is free for finite `ι`, in particular projective. -/
instance : Module.Free 𝒜₀ ((regularIdeal ι k).HausdorffConormal →L[𝒜₀] 𝒜₀) :=
  .of_basis (normalBasis ι k)

end Finite

end TauCeti.LaurentCoordinateAlgebra
