/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
public import TauCeti.NumberTheory.LocalField.Haar.Parabolic.Modulus
public import TauCeti.RepresentationTheory.Smooth.Jacquet.StableRange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.LocalField
import TauCeti.NumberTheory.LocalField.GeneralLinear
import TauCeti.RepresentationTheory.HeckeOperator.Jacquet.GeneralLinear
import TauCeti.RepresentationTheory.Smooth.Jacquet.TitsSystem
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical

/-!
# Iwahori-fixed vectors and the parabolic Jacquet modules of `GL_ι(F)`

Let `F` be a nonarchimedean local field, `ι` a finite linear order, and `I` the Iwahori subgroup of
`GL_ι(F)`, of the matrices over `𝒪[F]` that are upper triangular modulo the maximal ideal. A ranking
`b` of the indices describes a parabolic subgroup `P = M N`: the block upper triangular matrices,
with the block diagonal Levi subgroup `M` and the block upper unitriangular matrices `N`. If `b` is
monotone, then `P` is a standard parabolic subgroup, which contains the upper triangular matrices.
In general it only contains the diagonal matrices. Let `V` be a smooth representation of `GL_ι(F)`
over a commutative ring in which the pro-order of `I` is invertible.

The projection `V → V_N` maps `V^I` isomorphically onto the vectors of the Jacquet module fixed by
`I ∩ M`. This is the theorem of Borel and Casselman, for all these parabolic subgroups and without
admissibility. It follows from
`Representation.IntertwiningMap.invariantsComap_bijective_of_titsSystem`, because `I` is the
subgroup `B` of the affine Tits system `TauCeti.glAffineTitsSystem`, and because the centre of `M`
contains a strictly positive element of determinant `1`. For a positive element `m` of `M` with
`m⁻¹ (I ∩ M) m ⊆ I ∩ M`, the projection carries the operator `[I m I]` to `δ_P(m)⁻¹ m`, where `δ_P`
is the modulus character of `P`. The operators `[I g I]` are invertible on `V^I`, by
`TauCeti.HasUnitProOrder.isUnit_invariantsDoubleCosetOperator_map_iwahori`.

## Main results

* `Representation.IntertwiningMap.invariantsComap_bijective_map_iwahori` and
  `Representation.jacquetMk_invariantsComap_bijective_map_iwahori`: the isomorphism
  `V^I ≃ (V_N)^(I ∩ M)`, for every model of the Jacquet module and for the quotient `V_N`.
* `IntertwiningMap.blockModulusChar_smul_map_invariantsDoubleCosetOperator_map_iwahori`, in the
  namespace `Representation`: the operator `[I m I]` corresponds to `δ_P(m)⁻¹ m`. For other
  subgroups, see `TauCeti.RepresentationTheory.HeckeOperator.Jacquet.GeneralLinear`.

For the Borel subgroup and the pro-`p` Iwahori subgroup, see
`TauCeti.RepresentationTheory.Smooth.Iwahori.Jacquet`.

## References

* A. Borel, *Admissible representations of a semi-simple group over a local field with vectors fixed
  under an Iwahori subgroup*, Invent. Math. **35** (1976), 233–259, Lemma 4.7.
* W. Casselman, *The unramified principal series of `p`-adic groups I*, Compositio Math. **40**
  (1980), Proposition 2.4.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5 and §4.1.
-/

public section

open Matrix OrderDual TauCeti ValuativeRel

open scoped Pointwise WithZero

variable {A F ι β V W : Type*} [CommRing A] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype ι] [LinearOrder ι] [LinearOrder β] [AddCommGroup V]
  [Module A V] [AddCommGroup W] [Module A W] {ρ : Representation A (GL ι F) V}

/-- The Iwahori subgroup of `GL_ι(F)`. -/
local notation "𝓘[" F ", " ι "]" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) (iwahori ι 𝒪[F])

namespace Representation

variable {b : ι → β} {J : Representation A (leviSubgroup b F) W}

/-- **Iwahori-fixed vectors and the parabolic Jacquet modules of `GL_ι(F)`** (Borel, Casselman). Let
`P = M N` be the parabolic subgroup of a ranking `b` of the indices, let the pro-order of the
Iwahori subgroup `I` be invertible in `A`, and let `pr : V → W` be a surjective `M`-equivariant map
with kernel `V(N)` on a smooth representation. Then `pr` maps `V^I` isomorphically onto the vectors
of `W` fixed by `I ∩ M`. -/
theorem IntertwiningMap.invariantsComap_bijective_map_iwahori [IsSmooth ρ]
    (pr : IntertwiningMap (ρ.comp (leviSubgroup b F).subtype) J) (hsurj : Function.Surjective pr)
    (hker : LinearMap.ker pr.toLinearMap =
      Coinvariants.ker (ρ.comp (unitriangularSubgroup b F).subtype))
    (hA : HasUnitProOrder A 𝓘[F, ι]) :
    Function.Bijective (pr.invariantsComap 𝓘[F, ι]) := by
  obtain ⟨a, haM, hdet, ha⟩ :=
    exists_mem_center_leviSubgroup_det_eq_one_forall_isStrictlyPositive F b
  refine pr.invariantsComap_bijective_of_titsSystem hsurj hker hA
    (HeckeRing.GLn.isOpen_map_iwahori_integer F ι)
    (hasIwahoriFactorization_map_upperTriangularCongruenceSubgroup
      (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge)
    (ha 0 _ ?_ ?_)
    (fun m ↦ (Subgroup.mem_normalizer_iff''.1 (Subgroup.center_le_normalizer _ haM) m).1)
    (glAffineTitsSystem F ι) (ψ := Subgroup.subtype _) ?_ (glAffineTitsSystem_subgroupB F ι).symm
    ?_
  · rw [zero_add, pow_one]
    exact Subgroup.map_mono (RingHom.ker_map_le_iwahori _)
  · exact Subgroup.map_mono fun g _ ↦
      (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).2 fun _ _ ↦ by simp
  · rw [Subgroup.range_subtype]
    exact map_iwahori_le_ker_kottwitzHom F ι
  · rw [Subgroup.range_subtype, mem_ker_kottwitzHom_discreteNormalization_iff,
      Subgroup.subtype_apply, hdet, map_one]

/-- **Iwahori-fixed vectors and the parabolic Jacquet modules of `GL_ι(F)`**, for the quotient
`V_N`. Let `V` be smooth, and let the pro-order of `I` be invertible in `A`. Then the projection
maps `V^I` isomorphically onto the vectors of `V_N` fixed by `I ∩ M`. -/
theorem jacquetMk_invariantsComap_bijective_map_iwahori [IsSmooth ρ]
    (hA : HasUnitProOrder A 𝓘[F, ι]) :
    Function.Bijective ((ρ.jacquetMk
      ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b))
      (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup)).invariantsComap 𝓘[F, ι]) := by
  -- The inclusion of `M` in `P` followed by the one of `P` is by definition the inclusion of `M`.
  refine IntertwiningMap.invariantsComap_bijective_map_iwahori
    (ρ.jacquetMk _ (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup))
    (ρ.jacquetMk_surjective _ _) ?_ hA
  rw [ker_jacquetMk, Subgroup.subgroupOf_map_subtype,
    inf_of_le_left (unitriangularSubgroup_le_blockTriangularGroup b)]

/-- **Iwahori–Hecke operators on the Jacquet module.** Let `P = M N` be the parabolic subgroup of a
ranking `b` of the indices, with modulus character `δ_P`, and let `pr : V → W` be an `M`-equivariant
map that kills `V(N)`. If `m` is a positive element of `M` with `m⁻¹ (I ∩ M) m ⊆ I ∩ M`, then `pr`
carries the operator `[I m I]` on `V^I` to `δ_P(m)⁻¹ m`. The order of the residue field has to be a
unit `u` of `A` for `δ_P` to take values in `A`. -/
theorem IntertwiningMap.blockModulusChar_smul_map_invariantsDoubleCosetOperator_map_iwahori
    (pr : IntertwiningMap (ρ.comp (leviSubgroup b F).subtype) J)
    (hN : Coinvariants.ker (ρ.comp (unitriangularSubgroup b F).subtype) ≤
      LinearMap.ker pr.toLinearMap)
    {u : Aˣ} (hu : (u : A) = Nat.card 𝓀[F]) {m : leviSubgroup b F}
    (hm : m ∈ (𝓘[F, ι]).positiveSubmonoid (unitriangularSubgroup b F)
      (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype)
    (hmI : ∀ x ∈ (𝓘[F, ι]).comap (leviSubgroup b F).subtype,
      m⁻¹ * x * m ∈ (𝓘[F, ι]).comap (leviSubgroup b F).subtype)
    (v : invariants (ρ.comp (𝓘[F, ι]).subtype)) :
    blockModulusChar F b u (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup m) •
        pr (ρ.invariantsDoubleCosetOperator 𝓘[F, ι] m v) = J m (pr v) :=
  pr.blockModulusChar_smul_map_invariantsDoubleCosetOperator hN
    (by
      rw [Subgroup.inf_subgroupOf_right]
      exact (HeckeRing.GLn.isOpen_map_iwahori_integer F ι).preimage continuous_subtypeVal)
    ((HeckeRing.GLn.isCompact_map_iwahori_integer F ι).inter_right
      (isClosed_unitriangularSubgroup F b))
    (hasIwahoriFactorization_map_upperTriangularCongruenceSubgroup
      (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge) hu hm hmI v

end Representation
