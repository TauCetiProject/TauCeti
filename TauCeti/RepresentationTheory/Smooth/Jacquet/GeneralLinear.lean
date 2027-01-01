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
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LeviProjection
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.RepresentationTheory.Smooth.Admissible.IntertwiningMap
import TauCeti.RepresentationTheory.Smooth.FinitelyGenerated
import TauCeti.RepresentationTheory.Smooth.Jacquet.StableRange
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.LeviProjection
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence

/-!
# Jacquet modules for `GL_n` over a local field

Let `F` be a nonarchimedean local field, and let `P = M N` be the standard parabolic subgroup of
`GL_m(F)` of the block upper triangular matrices for a ranking `b` of the indices, with block
diagonal Levi subgroup `M` and unipotent radical `N`. This file applies Jacquet's lemma to show that
the Jacquet module `V_N` of an admissible representation `V` of `GL_m(F)` is an admissible
representation of `M`. The coefficients are an artinian ring in which the pro-orders of small
compact open subgroups are invertible, for instance a field of characteristic zero. If `V` is also
finitely generated, then so is `V_N`, and every central element of `M` satisfies a monic polynomial
equation on `V_N`. This is the finiteness behind the asymptotic behaviour of matrix coefficients and
of Whittaker functions along the centre of `M`.

## Main results

* `Representation.IsAdmissible.of_surjective_of_coinvariantsKer_unitriangularSubgroup_le`: every
  `M`-equivariant quotient of an admissible representation `V` of `GL_m(F)` on which `V(N)` vanishes
  is admissible.
* `Representation.IsAdmissible.toCoinvariants_unitriangularSubgroup`: the Jacquet module `V_N` is
  admissible.
* `Representation.finite_asModule_toCoinvariants_unitriangularSubgroup`: the Jacquet module of a
  finitely generated smooth representation is finitely generated.
* `Representation.IsAdmissible.exists_monic_aeval_mem_coinvariantsKer`: for `V` admissible and
  finitely generated and `z` in the centre of `M`, a monic polynomial in `z` maps `V` into `V(N)`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.3, Theorems 3.3.3 and 3.3.4.
-/

public section

open HeckeRing.GLn Matrix OrderDual TauCeti Topology ValuativeRel
open scoped MonoidAlgebra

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

omit [IsArtinianRing A] in
/-- **The Jacquet module `V_N` of a finitely generated smooth representation `V` of `GL_m(F)` is
finitely generated** as a representation of the block diagonal Levi subgroup `M`, for every standard
parabolic subgroup `P = M N`, because `GL_m(F) = P GL_m(𝒪[F])`. -/
theorem finite_asModule_toCoinvariants_unitriangularSubgroup [IsSmooth ρ]
    [Module.Finite A[GL I F] ρ.asModule] (b : I → β) :
    Module.Finite A[leviSubgroup b F]
      (asModule ((toCoinvariants (ρ.comp (blockTriangularGroup F b).subtype)
        ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b))).comp
          (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup))) := by
  have : Module.Finite A[blockTriangularGroup F b]
      (asModule (ρ.comp (blockTriangularGroup F b).subtype)) :=
    ρ.finite_asModule_comp_subtype_of_isCompact (isCompact_integralGL_integer F I) <|
      Set.eq_univ_of_forall fun g ↦ by
        obtain ⟨k, hk, p, hp, h⟩ := exists_mem_integralGL_mul_mem_blockTriangularGroup 𝒪[F] b g⁻¹
        exact ⟨p⁻¹, inv_mem hp, k⁻¹, inv_mem hk, by
          simp only [← _root_.mul_inv_rev, ← h, inv_inv]⟩
  refine finite_asModule_toCoinvariants_comp _ (eq_top_iff.2 fun p _ ↦ ?_)
  rw [← ker_leviProjection]
  refine Subgroup.mem_sup_of_normal_right.2 ⟨_, ⟨leviProjection b F p, rfl⟩, _, ?_,
    mul_inv_cancel_left _ p⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, leviProjection_inclusion, inv_mul_cancel]

/-- **Central elements of the Levi subgroup are algebraic modulo `V(N)`.** Let `V` be a finitely
generated admissible representation of `GL_m(F)` over an artinian ring `A` in which the pro-orders
of small compact open subgroups are invertible, and `P = M N` a standard parabolic subgroup. For a
central element `z` of `M` there is a monic polynomial `Q` such that `Q(ρ z)` maps `V` into `V(N)`,
since `V_N` is a finitely generated admissible representation of `M`. -/
theorem IsAdmissible.exists_monic_aeval_mem_coinvariantsKer [IsAdmissible ρ]
    [Module.Finite A[GL I F] ρ.asModule] (hA : HasCofinalUnitProOrder A (GL I F)) (b : I → β)
    {z : leviSubgroup b F} (hz : z ∈ Subgroup.center (leviSubgroup b F)) :
    ∃ Q : Polynomial A, Q.Monic ∧ ∀ v, Polynomial.aeval (ρ z) Q v ∈
      Coinvariants.ker (ρ.comp (unitriangularSubgroup b F).subtype) := by
  have := IsAdmissible.toCoinvariants_unitriangularSubgroup (ρ := ρ) hA b
  have := finite_asModule_toCoinvariants_unitriangularSubgroup (ρ := ρ) b
  let J := (toCoinvariants (ρ.comp (blockTriangularGroup F b).subtype)
      ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b))).comp
        (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup)
  obtain ⟨Q, hQ, h⟩ : ∃ Q : Polynomial A, Q.Monic ∧ Polynomial.aeval (J z) Q = 0 := by
    refine IsAdmissible.exists_monic_aeval_eq_zero_of_mem_center ?_ hz
    exact ⟨(⟨integralGL 𝒪[F] F I, isOpen_integralGL_integer F I⟩ : OpenSubgroup (GL I F)).comap
      (leviSubgroup b F).subtype continuous_subtypeVal,
      OpenSubgroup.isCompact_comap_subtype (isCompact_integralGL_integer F I) isClosed_leviSubgroup⟩
  -- The kernel of `V → V_N` is `V(N)`, and `V → V_N` commutes with polynomials in `z`.
  let pr := ρ.jacquetMk ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b))
    (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup)
  have hpr : pr.toLinearMap ∘ₗ ρ z = J z ∘ₗ pr.toLinearMap := pr.isIntertwining' z
  have key := Module.End.aeval_comp_of_comp_eq hpr.symm Q
  rw [h, LinearMap.zero_comp] at key
  refine ⟨Q, hQ, fun v ↦ ?_⟩
  have : Polynomial.aeval (ρ z) Q v ∈ LinearMap.ker pr.toLinearMap := LinearMap.mem_ker.2 <| by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using (LinearMap.congr_fun key v).symm
  rwa [ker_jacquetMk, Subgroup.subgroupOf_map_subtype,
    inf_of_le_left (unitriangularSubgroup_le_blockTriangularGroup b)] at this

end Representation
