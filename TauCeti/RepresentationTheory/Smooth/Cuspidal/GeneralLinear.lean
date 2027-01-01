/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.Cuspidal.Basic
import Mathlib.Algebra.Order.Group.Indicator
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Unipotent.Radical
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Borel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing
import TauCeti.LinearAlgebra.Matrix.LDU
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.RepresentationTheory.Coinvariants.Restriction
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.ModCenter
import TauCeti.RepresentationTheory.Smooth.Jacquet.CartanDecomposition
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical.Contraction
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# Quasi-cuspidal representations of `GLₙ` are compact modulo the centre

Let `F` be a nonarchimedean local field, `A` a commutative ring, and `V` a quasi-cuspidal
representation of `GLₙ(F)` over `A`: a smooth representation all of whose proper Jacquet modules are
zero. This file proves that `V` is compact modulo the centre: the matrix coefficients of `V` for
smooth linear forms are supported in sets that are compact modulo the centre. More precisely, let
`K` be an open subgroup and `V(K)` the span of the vectors `k w - w` with `k ∈ K`. Then for every
vector `v` the vector `ρ(g) v` lies in `V(K)` for all `g` outside a set that is compact modulo the
centre. If `K` is compact of pro-order invertible in `A`, then `V(K)` is the kernel of the averaging
projector `e_K` onto `V^K`, so the function `g ↦ e_K (ρ(g) v)` is supported in a set that is compact
modulo the centre.

This is the forward implication of Harish-Chandra's theorem for the group `GLₙ`. The proof applies
`Representation.exists_isCompact_forall_apply_mem_coinvariantsKer` to the Cartan decomposition of
`GLₙ(F)` with antitone exponents and to the fundamental cocharacters `diag(ϖ, …, ϖ, 1, …, 1)`. It
uses only the vanishing of the Jacquet modules for the maximal standard parabolic subgroups, and no
condition on the residue characteristic of `F`.

## Main results

In the namespace `Representation`:

* `exists_isCompact_forall_apply_mem_coinvariantsKer_generalLinearGroup`: the statement on the
  vectors `ρ(g) v` for a representation of the group of invertible matrices and a smooth vector `v`
  whose translates by integral matrices with integral inverse vanish in the Jacquet modules for the
  maximal standard parabolic subgroups.
* `IsQuasiCuspidal.coinvariantsKer_unitriangularSubgroup_eq_top`: for a quasi-cuspidal
  representation, the coinvariants of the block unitriangular matrices are zero, for any ranking of
  the indices with at least two values.
* `IsQuasiCuspidal.exists_isCompact_forall_apply_mem_coinvariantsKer_generalLinear`: the statement
  on the vectors `ρ(g) v` for a quasi-cuspidal representation.
* `IsQuasiCuspidal.isCompact_closure_image_support_smoothAverage_generalLinear`: the statement on
  the averages `e_K (ρ(g) v)`.
* `IsQuasiCuspidal.hasCompactMatrixCoefficientsModCenter_generalLinear`: quasi-cuspidal
  representations of `GLₙ` are compact modulo the centre.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter II, §1.3, Theorem 11, pp. 34–37.
-/

public section

open Filter Function Matrix Set TauCeti TauCeti.GeneralLinear Topology ValuativeRel
open scoped Pointwise TauCeti.PointTopology

universe u

namespace Representation

/-! ### Representations of `GLₙ(F)` -/

section LocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]

/-- **Forward implication of Harish-Chandra's theorem for `GLₙ(F)`, by coordinates.** Let `F` be a
nonarchimedean local field with ring of integers `𝒪` and `ρ` a representation of `GLₙ(F)`. Let `v`
be a smooth vector such that all the vectors `ρ(g) v` with `g ∈ GLₙ(𝒪)` are zero in `V_N` for the
unipotent radical `N` of each maximal standard parabolic subgroup, the block upper triangular
matrices with two blocks `{j | j < i}` and `{j | i ≤ j}` for some `i ≠ 0`. Then for every open
subgroup `K` the vector `ρ(g) v` lies in the span of the vectors `k w - w` with `k ∈ K` for all `g`
outside the product of a compact set and the centre. -/
theorem exists_isCompact_forall_apply_mem_coinvariantsKer_generalLinearGroup
    {ρ : Representation A (GL (Fin n) F) V} {v : V} (hv : v ∈ ρ.smoothVectors)
    (h : ∀ i : Fin n, 0 < (i : ℕ) →
      ∀ g ∈ (GeneralLinearGroup.map (n := Fin n) (algebraMap 𝒪[F] F)).range, ρ g v ∈
        Coinvariants.ker (ρ.comp (unitriangularSubgroup (fun j ↦ decide (i ≤ j)) F).subtype))
    (K : OpenSubgroup (GL (Fin n) F)) :
    ∃ C : Set (GL (Fin n) F), IsCompact C ∧
      ∀ g ∉ C * (Subgroup.center (GL (Fin n) F) : Set (GL (Fin n) F)),
        ρ g v ∈ Coinvariants.ker (ρ.comp K.toSubgroup.subtype) := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit 𝒪[F] F
  refine exists_isCompact_forall_apply_mem_coinvariantsKer
    (K₀ := (GeneralLinearGroup.map (n := Fin n) (algebraMap 𝒪[F] F)).range)
    (T := positiveCocharacterSubmonoid (id : Fin n → Fin n) π)
    (a := fun i : {i : Fin n // 0 < (i : ℕ)} ↦ blockCocharacter id π ((Iio i.val).indicator 1))
    (HeckeRing.GLn.isCompact_integralGL_integer F (Fin n))
    (eq_univ_of_forall fun g ↦ ?_) (fun i _ hu U hU ↦ ?_) (fun k ↦ ?_)
    hv (fun i ↦ h i.val i.property) K
  · obtain ⟨a, ha, hg⟩ := exists_antitone_mem_doubleCoset_diagGL_zpow hϖ hπ g
    obtain ⟨x, hx, y, hy, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hg
    exact mul_mem_mul (mul_mem_mul hx
      (mem_positiveCocharacterSubmonoid_iff.2 ⟨a, ha, blockCocharacter_def ..⟩)) hy
  · have hnil : IsTopologicallyNilpotent (π : F) := by
      simpa [← hπ, Algebra.algebraMap_ofSubsemiring_apply] using hϖ.isTopologicallyNilpotent_coe
    filter_upwards [eventually_prod_principal_iff.1
      ((hnil.tendsto_blockCocharacter_mul_pow_mul_mul_inv_of_mem_unitriangularSubgroup id i.val
        hu).eventually hU)] with k hk t ht
    obtain ⟨a, ha, rfl⟩ := mem_positiveCocharacterSubmonoid_iff.1 ht
    exact hk a ha
  · obtain ⟨C, hC, h⟩ :=
      exists_finite_forall_blockCocharacter_mem_mul_center (id : Fin n → Fin n) π k
    refine ⟨C, hC.isCompact, fun t ht hne ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_positiveCocharacterSubmonoid_iff.1 ht
    refine h a ha fun i hi hs ↦
      hne ⟨i, hi⟩ _ (π.blockCocharacter_mem_positiveCocharacterSubmonoid hs) ?_
    rw [← blockCocharacter_nsmul, ← blockCocharacter_add, sub_add_cancel]

end LocalField

/-! ### Quasi-cuspidal representations of `GLₙ` -/

section Points

variable {F : Type u} [Field F] [TopologicalSpace F] {n : ℕ} {A V : Type*} [CommRing A]
  [AddCommGroup V] [Module A V] {ρ : Representation A
    (WithConv (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F n) →ₐ[F] F)) V}

/-- For a quasi-cuspidal representation of `GLₙ`, read as a representation of the group of
invertible matrices, the vectors `u v - v` with `u` block unitriangular span the whole space, for
the blocks given by any ranking `b` of the indices that takes at least two values. These matrices
form the unipotent radical of the parabolic subgroup of block upper triangular matrices. Conversely,
the two-block rankings `j ↦ decide (i ≤ j)` suffice to test quasi-cuspidality
(`Representation.isQuasiCuspidal_comp_pointsMulEquiv_iff`). -/
theorem IsQuasiCuspidal.coinvariantsKer_unitriangularSubgroup_eq_top [IsQuasiCuspidal ρ]
    {β : Type*} [LinearOrder β] {b : Fin n → β} {r s : Fin n} (hrs : b r < b s) :
    Coinvariants.ker ((ρ.comp (pointsMulEquiv (R := F) (A := F) n).symm.toMonoidHom).comp
      (unitriangularSubgroup b F).subtype) = ⊤ := by
  -- The subgroup contains the unipotent radical of the parabolic subgroup attached to the weights
  -- `1` for the indices `j` with `b j < b s` and `0` for the others.
  let w : Fin n → ℤ := (b ⁻¹' Iio (b s)).indicator 1
  have hw : weightParabolicDefiningHopfIdeal F w ≠ ⊥ := fun h ↦ by
    simpa [w, hrs] using (weightParabolicDefiningHopfIdeal_eq_bot_iff F).1 h r s
  -- The rational points of the unipotent radical are, as matrices, the block unitriangular ones for
  -- the ranking by decreasing `w`, and these are block unitriangular for `b`.
  have hle : unitriangularSubgroup (OrderDual.toDual ∘ w) F ≤ unitriangularSubgroup b F := by
    refine fun g hg ↦ (mem_unitriangularSubgroup _).2 <|
      blockUnitriangular_iff_forall_le.2 fun j j' hj ↦
        blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 hg) j j'
          (OrderDual.toDual_le_toDual.2 ?_)
    by_cases h₁ : b j < b s
    · simp [w, h₁, hj.trans_lt h₁]
    · simpa [w, h₁] using indicator_nonneg (f := (1 : Fin n → ℤ)) (fun _ _ ↦ zero_le_one) j'
  refine top_le_iff.1 (le_trans ?_ (coinvariantsKer_comp_le _ (Subgroup.inclusion hle)))
  rw [← IsQuasiCuspidal.coinvariantsKer_eq_top (ρ := ρ)
      (isParabolic_weightParabolicDefiningHopfIdeal F w) hw, MonoidHom.comp_assoc,
    Subgroup.subtype_comp_inclusion, ← map_unipotentRadicalPoints_weightParabolicDefiningHopfIdeal]
  refine le_of_eq (.trans ?_ (coinvariantsKer_comp_comp_subtype _ _ _))
  congr 2
  ext g v
  simp

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

/-- **Forward implication of Harish-Chandra's theorem for `GLₙ`.** Let `F` be a nonarchimedean local
field and `ρ` a quasi-cuspidal representation of `GLₙ(F)`. Then for every open subgroup `K` and
every vector `v`, the vector `ρ(g) v` lies in the span of the vectors `k w - w` with `k ∈ K` for all
`g` outside the product of a compact set and the centre. -/
theorem IsQuasiCuspidal.exists_isCompact_forall_apply_mem_coinvariantsKer_generalLinear
    [IsQuasiCuspidal ρ]
    (K : OpenSubgroup
      (WithConv (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F n) →ₐ[F] F))) (v : V) :
    ∃ C : Set (WithConv (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F n) →ₐ[F] F)),
      IsCompact C ∧ ∀ g ∉ C * (Subgroup.center
        (WithConv (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F n) →ₐ[F] F)) : Set _),
        ρ g v ∈ Coinvariants.ker (ρ.comp K.toSubgroup.subtype) := by
  let e := pointsContinuousMulEquiv (k := F) (R := F) n
  have he : Continuous (pointsMulEquiv (R := F) (A := F) n).symm.toMonoidHom :=
    e.symm.continuous.congr fun M ↦ by simp [e]
  -- The representation of the matrix group, and the subgroup of that group corresponding to `K`.
  obtain ⟨σ, hσ⟩ : ∃ σ : Representation A (GL (Fin n) F) V,
      σ = ρ.comp (pointsMulEquiv n).symm.toMonoidHom := ⟨_, rfl⟩
  have hσe (g) : σ (e g) = ρ g := by simp [hσ, e]
  have : IsSmooth σ := hσ ▸ .comp he
  let K' : OpenSubgroup (GL (Fin n) F) := K.comap _ he
  have hker : Coinvariants.ker (ρ.comp K.toSubgroup.subtype) =
      Coinvariants.ker (σ.comp K'.toSubgroup.subtype) := by
    rw [hσ, coinvariantsKer_comp_comp_subtype, OpenSubgroup.toSubgroup_comap,
      Subgroup.map_comap_eq_self_of_surjective (pointsMulEquiv n).symm.surjective]
  obtain ⟨C, hC, h⟩ := exists_isCompact_forall_apply_mem_coinvariantsKer_generalLinearGroup
    (ρ := σ) (IsSmooth.mem_smoothVectors v) (fun i hi _ _ ↦ by
      rw [hσ, coinvariantsKer_unitriangularSubgroup_eq_top (r := ⟨0, hi.trans i.isLt⟩) (s := i)
        (by simpa [Bool.lt_iff, Fin.lt_def] using hi)]
      exact Submodule.mem_top) K'
  refine ⟨e.symm '' C, hC.image e.symm.continuous, fun g hg ↦ ?_⟩
  rw [hker, ← hσe]
  refine h _ fun ⟨c, hc, z, hz, hcz⟩ ↦ hg ⟨e.symm c, mem_image_of_mem _ hc, e.symm z,
    MulEquivClass.apply_mem_center e.symm hz, e.injective ?_⟩
  simpa using hcz

/-- **Averages of quasi-cuspidal representations of `GLₙ`.** Let `F` be a nonarchimedean local field
and `ρ` a quasi-cuspidal representation of `GLₙ(F)`. For every compact open subgroup `K` of
invertible pro-order and every vector `v`, the function `g ↦ e_K (ρ(g) v)` is supported in a set
that is relatively compact modulo the centre. -/
theorem IsQuasiCuspidal.isCompact_closure_image_support_smoothAverage_generalLinear
    [IsQuasiCuspidal ρ]
    (K : OpenSubgroup
      (WithConv (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F n) →ₐ[F] F)))
    [CompactSpace K] (hK : HasUnitProOrder A K) (v : V) :
    IsCompact (closure ((QuotientGroup.mk : _ → _ ⧸ Subgroup.center
      (WithConv (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F n) →ₐ[F] F))) ''
        support fun g ↦ smoothAverage (ρ.comp K.toSubgroup.subtype) hK (ρ g v))) := by
  obtain ⟨C, hC, h⟩ :=
    IsQuasiCuspidal.exists_isCompact_forall_apply_mem_coinvariantsKer_generalLinear (ρ := ρ) K v
  exact isCompact_closure_image_support_smoothAverage_of_forall_apply_mem_coinvariantsKer K hK hC h

/-- **Quasi-cuspidal representations of `GLₙ` are compact modulo the centre**: over a nonarchimedean
local field, the matrix coefficients of a quasi-cuspidal representation for smooth linear forms are
supported in sets that are compact modulo the centre. -/
instance IsQuasiCuspidal.hasCompactMatrixCoefficientsModCenter_generalLinear
    [IsQuasiCuspidal ρ] : HasCompactMatrixCoefficientsModCenter ρ :=
  .of_forall_apply_mem_coinvariantsKer
    IsQuasiCuspidal.exists_isCompact_forall_apply_mem_coinvariantsKer_generalLinear

end Points

end Representation
