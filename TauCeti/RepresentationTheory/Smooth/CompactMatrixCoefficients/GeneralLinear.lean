/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.Algebra.Group.Semiconj
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Block
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Coinvariants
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

For `m = 2` and the identity ranking, `N` is the group of the upper unitriangular matrices. The
application to compactly induced representations is in
`TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.CompactInduction.GeneralLinear`.

## Main results

* `Representation.HasCompactMatrixCoefficientsModCenter.coinvariantsKer_unitriangularSubgroup_eq_top`:
  `V(N) = V` if `V` is compact modulo the centre.
* `coinvariantsKer_upperUnitriangularGroup_eq_top` in the same namespace: the case of the group of
  all upper unitriangular matrices.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §10.1 and §10.2, for `GL₂(F)`; the passage from compact matrix coefficients to
  `V_N = 0` is in §10.2.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorem 5.3.1.
-/

public section

open Filter Matrix TauCeti Topology ValuativeRel

namespace Representation

variable {k F I β V : Type*} [Field k] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype I] [DecidableEq I] [LinearOrder β] [AddCommGroup V]
  [Module k V] {ρ : Representation k (GL I F) V}

/-- **A representation of `GL_m(F)` that is compact modulo the centre has no nonzero Jacquet
modules**: `V(N) = V` for the unipotent radical `N` of the standard parabolic subgroup attached to a
ranking `b` of the indices, if `N` is nontrivial, that is, if `b` is not constant
(`TauCeti.unitriangularSubgroup_ne_bot_iff`). In the coefficient field the order of the
residue field of `F` is assumed to be nonzero. -/
theorem HasCompactMatrixCoefficientsModCenter.coinvariantsKer_unitriangularSubgroup_eq_top
    [HasCompactMatrixCoefficientsModCenter ρ]
    (hF : IsUnit (Nat.card 𝓀[F] : k)) {b : I → β} (hb : unitriangularSubgroup b F ≠ ⊥) :
    Coinvariants.ker (ρ.comp (unitriangularSubgroup b F).subtype) = ⊤ := by
  obtain ⟨a, haM, ha⟩ := exists_mem_center_leviSubgroup_forall_isStrictlyPositive F b
  have hbasis := hasBasis_nhds_one_map_ker_map_quotientMk I F
  obtain ⟨⟨u, hu⟩, hu1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hb
  refine coinvariantsKer_comp_subtype_eq_top (a := (a : GL I F)) (u := u)
    (GeneralLinear.hasCofinalUnitProOrder F I hF)
    (leviSubgroup_le_normalizer_unitriangularSubgroup F b a.property)
    (fun h ↦ hu1 (Subtype.ext h)) ?_ fun W hW ↦ ?_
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

/-- **A representation of `GL_m(F)` with `m ≥ 2` that is compact modulo the centre has no nonzero
coinvariants under the group `N` of upper unitriangular matrices**: `V(N) = V`. In the coefficient
field the order of the residue field of `F` is assumed to be nonzero. -/
theorem HasCompactMatrixCoefficientsModCenter.coinvariantsKer_upperUnitriangularGroup_eq_top
    {I : Type*} [Fintype I] [LinearOrder I] [Nontrivial I] {ρ : Representation k (GL I F) V}
    [HasCompactMatrixCoefficientsModCenter ρ] (hF : IsUnit (Nat.card 𝓀[F] : k)) :
    Coinvariants.ker (ρ.comp (upperUnitriangularGroup I F).subtype) = ⊤ := by
  rw [upperUnitriangularGroup_eq_unitriangularSubgroup_id]
  exact coinvariantsKer_unitriangularSubgroup_eq_top hF
    (unitriangularSubgroup_ne_bot_iff.2 (exists_pair_lt I))

end Representation
