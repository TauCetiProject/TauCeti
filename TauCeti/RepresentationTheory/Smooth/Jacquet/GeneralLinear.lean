/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.RepresentationTheory.Jacquet
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.RepresentationTheory.Smooth.Jacquet.StableRange
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence

/-!
# Admissibility of Jacquet modules for `GL_n` over a local field

Let `F` be a nonarchimedean local field, and let `P = M N` be the standard parabolic subgroup of
`GL_m(F)` of the block upper triangular matrices for a ranking `b` of the indices, with block
diagonal Levi subgroup `M` and unipotent radical `N`. This file applies Jacquet's lemma to show that
the Jacquet module `V_N` of an admissible representation `V` of `GL_m(F)` is an admissible
representation of `M`. The coefficients are an artinian ring in which the pro-orders of small
compact open subgroups are invertible, for instance a field of characteristic zero.

## Main results

* `Representation.IsAdmissible.of_surjective_of_coinvariantsKer_unitriangularSubgroup_le`: every
  `M`-equivariant quotient of an admissible representation `V` of `GL_m(F)` on which `V(N)` vanishes
  is admissible.
* `Representation.IsAdmissible.toCoinvariants_unitriangularSubgroup`: the Jacquet module `V_N` is
  admissible.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.3, Theorems 3.3.3 and 3.3.4.
-/

public section

open Matrix OrderDual TauCeti Topology ValuativeRel

namespace Representation

variable {A F I β V W : Type*} [CommRing A] [IsArtinianRing A] [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype I] [DecidableEq I] [LinearOrder β]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] {ρ : Representation A (GL I F) V}

/-- **The Jacquet module of an admissible representation of `GL_m(F)` is admissible**, for every
standard parabolic subgroup `P = M N` with Levi subgroup `M`, over an artinian ring `A` in which the
pro-orders of small compact open subgroups are invertible: if `pr : V → W` is a surjective
`M`-equivariant map that kills `V(N)`, then `W` is an admissible representation of `M`. The case of
the quotient `V_N` is `Representation.IsAdmissible.toCoinvariants_unitriangularSubgroup`. -/
theorem IsAdmissible.of_surjective_of_coinvariantsKer_unitriangularSubgroup_le
    [IsAdmissible ρ] (hA : HasCofinalUnitProOrder A (GL I F)) {b : I → β}
    {J : Representation A (leviSubgroup b F) W}
    (pr : IntertwiningMap (ρ.comp (leviSubgroup b F).subtype) J) (hsurj : Function.Surjective pr)
    (hN : Coinvariants.ker (ρ.comp (unitriangularSubgroup b F).subtype) ≤
      LinearMap.ker pr.toLinearMap) :
    IsAdmissible J := by
  obtain ⟨a, haM, ha⟩ := exists_mem_center_leviSubgroup_forall_isStrictlyPositive F b
  refine IsAdmissible.of_surjective_of_coinvariantsKer_le continuous_subtypeVal pr hsurj hN
    fun U _ ↦ ?_
  obtain ⟨s, hs, hsU⟩ := mem_nhds_induced _ _ _ |>.1 (U.isOpen.mem_nhds U.one_mem)
  obtain ⟨K₀, hK₀c, hK₀, hK₀s⟩ := hA.exists_openSubgroup_subset hs
  obtain ⟨r, hr, hrK⟩ := (hasBasis_nhds_one_map_ker_map_quotientMk I F).mem_iff.1
    (K₀.isOpen.mem_nhds K₀.one_mem)
  have hKo := isOpen_map_ker_map_quotientMk (I := I) (F := F) r
  have hJ : 𝓂[F] ^ r ≤ Ring.jacobson 𝒪[F] :=
    (Ideal.pow_le_self hr).trans (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge
  exact ⟨_, _, a, isCompact_map_ker_map_quotientMk r, hKo,
    HasUnitProOrder.mono_openSubgroup (H := ⟨_, hKo⟩) hK₀ hK₀c hrK,
    fun c hc ↦
      let ⟨n, hn, h⟩ := (hasIwahoriFactorization_map_ker_map_quotientMk hJ).exists_eq_mul c hc
      ⟨n, hn.2, h⟩,
    fun m ↦ (Subgroup.mem_normalizer_iff''.1 (Subgroup.center_le_normalizer _ haM) m).1,
    fun l hl ↦ ((Subgroup.mem_positiveSubmonoid_iff.1 (ha r).mem_positiveSubmonoid).2 l hl).1,
    (ha r).exists_inv_pow_mul_mul_mem, fun x hx ↦ hsU (hK₀s (hrK hx))⟩

/-- **The Jacquet module `V_N` of an admissible representation `V` of `GL_m(F)` is admissible** as a
representation of the block diagonal Levi subgroup `M`, for every standard parabolic subgroup
`P = M N` and every artinian ring `A` in which the pro-orders of small compact open subgroups are
invertible. -/
theorem IsAdmissible.toCoinvariants_unitriangularSubgroup [IsAdmissible ρ]
    (hA : HasCofinalUnitProOrder A (GL I F)) (b : I → β) :
    IsAdmissible ((toCoinvariants (ρ.comp (blockTriangularGroup F b).subtype)
      ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b))).comp
        (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup)) := by
  refine IsAdmissible.of_surjective_of_coinvariantsKer_unitriangularSubgroup_le hA
    (ρ.jacquetMk _ (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup))
    (ρ.jacquetMk_surjective _ _) ?_
  rw [ker_jacquetMk, Subgroup.subgroupOf_map_subtype,
    inf_of_le_left (unitriangularSubgroup_le_blockTriangularGroup b)]

end Representation
