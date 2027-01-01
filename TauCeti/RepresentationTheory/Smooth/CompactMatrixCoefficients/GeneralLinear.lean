/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.Algebra.Group.Semiconj
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.IwahoriFactorization
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Coinvariants
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.CompactInduction
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence

/-!
# Representations of `GL_m` over a local field that are compact modulo the centre

Let `F` be a nonarchimedean local field and `V` a smooth representation of `GL_m(F)` over a field in
which the order of the residue field of `F` is invertible. If the matrix coefficients of `V` are
compactly supported modulo the centre, then the Jacquet module `V_N` is zero for the unipotent
radical `N` of every proper standard parabolic subgroup. The standard parabolic subgroups are given
by rankings `b` of the indices, and `N` consists of the block upper unitriangular matrices for `b`.
The centre of the Levi subgroup contains an element that is strictly positive for all principal
congruence subgroups, which have Iwahori factorizations, so the general statement about contracted
subgroups in `TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Coinvariants` applies.

In particular this holds for admissible representations that are compactly induced from a subgroup
which is compact modulo the centre, or that embed into such a representation. For `m = 2` and the
identity ranking, `N` is the group of the upper unitriangular matrices, so an irreducible admissible
representation of this form is cuspidal in the sense of Bushnell and Henniart, that is, `V_N = 0`.

## Main results

* `Representation.HasCompactMatrixCoefficientsModCenter.coinvariantsKer_unitriangularSubgroup_eq_top`:
  `V(N) = V` if `V` is compact modulo the centre.
* `Representation.coinvariantsKer_unitriangularSubgroup_eq_top_of_injective_compactInduction`: the
  case of an admissible representation that embeds into a compactly induced one.
* `Representation.subsingleton_coinvariants_unitriangularSubgroup_compactInduction`: the Jacquet
  modules of an admissible compactly induced representation are zero.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §10.1 and §11.4.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorem 5.3.1.
-/

public section

open Filter Matrix TauCeti Topology ValuativeRel

namespace Representation

variable {k F I β V W : Type*} [Field k] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype I] [DecidableEq I] [LinearOrder β] [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W] {ρ : Representation k (GL I F) V}

/-- **A representation of `GL_m(F)` that is compact modulo the centre has no nonzero Jacquet
modules**: `V(N) = V` for the unipotent radical `N` of the standard parabolic subgroup attached to a
ranking `b` of the indices, unless `b` is constant. In the coefficient field the order of the
residue field of `F` is assumed to be nonzero. -/
theorem HasCompactMatrixCoefficientsModCenter.coinvariantsKer_unitriangularSubgroup_eq_top
    [HasCompactMatrixCoefficientsModCenter ρ]
    (hF : IsUnit (Nat.card 𝓀[F] : k)) {b : I → β} {i j : I} (hij : b i < b j) :
    Coinvariants.ker (ρ.comp (unitriangularSubgroup b F).subtype) = ⊤ := by
  obtain ⟨a, haM, ha⟩ := exists_mem_center_leviSubgroup_forall_isStrictlyPositive F b
  have hbasis := hasBasis_nhds_one_map_ker_map_quotientMk I F
  have hne : i ≠ j := fun h ↦ hij.ne (congrArg b h)
  have hu : GeneralLinearGroup.transvection i j hne (1 : F) ∈ unitriangularSubgroup b F :=
    transvection_mem_unitriangularSubgroup hij hne 1
  refine coinvariantsKer_comp_subtype_eq_top (a := (a : GL I F))
    (u := GeneralLinearGroup.transvection i j hne 1) (GeneralLinear.hasCofinalUnitProOrder F I hF)
    (leviSubgroup_le_normalizer_unitriangularSubgroup F b a.property) (fun h ↦ ?_) ?_ fun W hW ↦ ?_
  · have := congrArg (fun g : GL I F ↦ (g : Matrix I I F) i j) h
    simp [transvection, hne] at this
  · refine hbasis.tendsto_right_iff.2 fun r _ ↦ ?_
    obtain ⟨n₀, h₀⟩ := (ha r).exists_pow_mul_mul_inv_mem _ hu
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact (Set.pow_mul_mul_inv_mem_of_le
      (Subgroup.mem_positiveSubmonoid_iff.1 (ha r).mem_positiveSubmonoid).1 hn h₀).1
  · obtain ⟨r, hr, hrW⟩ := hbasis.mem_iff.1 hW
    have hJ : 𝓂[F] ^ r ≤ Ring.jacobson 𝒪[F] :=
      (Ideal.pow_le_self hr).trans (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge
    filter_upwards [hbasis.mem_of_mem hr] with g hg
    obtain ⟨n, hn, y, hgy, hy⟩ :=
      (hasIwahoriFactorization_map_ker_map_quotientMk hJ).exists_eq_mul_forall_inv_pow_mul_mul_mem
        (ha r).mem_positiveSubmonoid
        (fun m ↦ (Subgroup.mem_normalizer_iff''.1 (Subgroup.center_le_normalizer _ haM) m).1) hg
    exact ⟨n, hn.2, y, hgy, fun j ↦ hrW (hy j)⟩

section CompactInduction

variable {H : Subgroup (GL I F)} [CompactSpace (H ⧸ (Subgroup.center (GL I F)).subgroupOf H)]
  {σ : Representation k H W}

/-- Let `H` be a subgroup of `GL_m(F)` that is compact modulo the centre. An admissible
representation `V` of `GL_m(F)` that embeds into `c-Ind_H σ` satisfies `V(N) = V` for the unipotent
radical `N` of every proper standard parabolic subgroup. In the coefficient field the order of the
residue field of `F` is assumed to be nonzero. -/
theorem coinvariantsKer_unitriangularSubgroup_eq_top_of_injective_compactInduction
    [IsAdmissible ρ] (hF : IsUnit (Nat.card 𝓀[F] : k))
    (j : IntertwiningMap ρ σ.compactInduction.toRepresentation) (hj : Function.Injective j)
    {b : I → β} {i i' : I} (hi : b i < b i') :
    Coinvariants.ker (ρ.comp (unitriangularSubgroup b F).subtype) = ⊤ :=
  have := HasCompactMatrixCoefficientsModCenter.of_injective_compactInduction
    (GeneralLinear.hasCofinalUnitProOrder F I hF) j hj
  HasCompactMatrixCoefficientsModCenter.coinvariantsKer_unitriangularSubgroup_eq_top hF hi

/-- **The Jacquet modules of an admissible compactly induced representation are zero.** Let `H` be a
subgroup of `GL_m(F)` that is compact modulo the centre, such that `c-Ind_H σ` is admissible. Then
its coinvariants for the unipotent radical of every proper standard parabolic subgroup are zero. In
the coefficient field the order of the residue field of `F` is assumed to be nonzero. For `GL_2(F)`
and an irreducible `c-Ind_H σ` this is cuspidality in the sense of Bushnell and Henniart, that is,
`V_N = 0` for the group `N` of the upper unitriangular matrices. It is not a statement about
`Representation.IsCuspidal`, which refers to all parabolic subgroups of an algebraic group. -/
theorem subsingleton_coinvariants_unitriangularSubgroup_compactInduction
    [IsAdmissible (V := σ.compactInduction.toSubmodule) σ.compactInduction.toRepresentation]
    (hF : IsUnit (Nat.card 𝓀[F] : k)) {b : I → β} {i i' : I} (hi : b i < b i') :
    Subsingleton (Coinvariants (V := σ.compactInduction.toSubmodule)
      (σ.compactInduction.toRepresentation.comp (unitriangularSubgroup b F).subtype)) :=
  (Coinvariants.subsingleton_iff _).2 <|
    coinvariantsKer_unitriangularSubgroup_eq_top_of_injective_compactInduction
      (V := σ.compactInduction.toSubmodule) hF (IntertwiningMap.id _) Function.injective_id hi

end CompactInduction

end Representation
