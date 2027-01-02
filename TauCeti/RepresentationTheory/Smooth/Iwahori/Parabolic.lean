/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Unipotent
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.RepresentationTheory.Smooth.Jacquet.StableRange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.IwahoriFactorization
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.RepresentationTheory.Iwahori.HeckeOperator
import TauCeti.RepresentationTheory.Smooth.Jacquet.TitsSystem
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence

/-!
# Iwahori-fixed vectors and the parabolic Jacquet modules of `GL_ι(F)`

Let `F` be a nonarchimedean local field, `ι` a finite linear order, and `I` the Iwahori subgroup of
`GL_ι(F)`, of the matrices over `𝒪[F]` that are upper triangular modulo the maximal ideal. A ranking
`b` of the indices describes a parabolic subgroup `P = M N`: the block upper triangular matrices,
with the block diagonal Levi subgroup `M` and the block upper unitriangular matrices `N`. If `b` is
monotone, then `P` is a standard parabolic subgroup, which contains the upper triangular matrices.
In general it contains the diagonal matrices, but not necessarily all upper triangular matrices. Let
`V` be a smooth representation of `GL_ι(F)` over a commutative ring in which the order `q` of the
residue field is a unit.

The projection `V → V_N` maps `V^I` isomorphically onto the vectors of the Jacquet module fixed by
`I ∩ M`. This is the theorem of Borel and Casselman, for all these parabolic subgroups and without
admissibility. The pro-order of `I`, which involves `q - 1`, need not be invertible. The theorem
follows from `Representation.IntertwiningMap.invariantsComap_bijective_of_titsSystem`:

* `I` is the subgroup `B` of the affine Tits system `TauCeti.glAffineTitsSystem`;
* `I` is the product of its pro-`p` radical `I₁` and the diagonal matrices over `𝒪[F]`, and `I₁` has
  invertible pro-order and an Iwahori factorization;
* the centre of `M` contains an element of determinant `1` that is strictly positive for `I₁`.

The operators `[I g I]` are invertible on `V^I`, by
`Representation.isUnit_invariantsDoubleCosetOperator_map_iwahori`. For a positive element `m` of `M`
with `m⁻¹ (I ∩ M) m ⊆ I ∩ M` the projection carries `[I m I]` to `δ_P(m)⁻¹ m`, where `δ_P` is the
modulus character of `P`: see `TauCeti.RepresentationTheory.HeckeOperator.Jacquet.Iwahori`.

## Main results

* `Representation.IntertwiningMap.invariantsComap_bijective_map_iwahori` and
  `Representation.jacquetMk_invariantsComap_bijective_map_iwahori`: the isomorphism
  `V^I ≃ (V_N)^(I ∩ M)`, for every model of the Jacquet module and for the quotient `V_N`.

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

variable {A F ι β V W : Type*} [CommRing A] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype ι] [LinearOrder ι] [LinearOrder β] [AddCommGroup V]
  [Module A V] [AddCommGroup W] [Module A W] {ρ : Representation A (GL ι F) V}

/-- The Iwahori subgroup of `GL_ι(F)`. -/
local notation "𝓘[" F ", " ι "]" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) (iwahori ι 𝒪[F])

namespace Representation

variable {b : ι → β} {J : Representation A (leviSubgroup b F) W}

/-- **Iwahori-fixed vectors and the parabolic Jacquet modules of `GL_ι(F)`** (Borel, Casselman). Let
`P = M N` be the parabolic subgroup of a ranking `b` of the indices, let the order of the residue
field be a unit of `A`, and let `pr : V → W` be a surjective `M`-equivariant map with kernel `V(N)`
on a smooth representation. Then `pr` maps the vectors of `V` fixed by the Iwahori subgroup `I`
isomorphically onto the vectors of `W` fixed by `I ∩ M`. -/
theorem IntertwiningMap.invariantsComap_bijective_map_iwahori [IsSmooth ρ]
    (pr : IntertwiningMap (ρ.comp (leviSubgroup b F).subtype) J) (hsurj : Function.Surjective pr)
    (hker : LinearMap.ker pr.toLinearMap =
      Coinvariants.ker (ρ.comp (unitriangularSubgroup b F).subtype))
    (hq : IsUnit (Nat.card 𝓀[F] : A)) :
    Function.Bijective (pr.invariantsComap 𝓘[F, ι]) := by
  -- Apply the theorem for Tits systems to `I` and its pro-`p` radical.
  have hJ : 𝓂[F] ≤ Ring.jacobson 𝒪[F] := (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge
  obtain ⟨a, haM, hdet, ha⟩ :=
    exists_mem_center_leviSubgroup_det_eq_one_forall_isStrictlyPositive F b 1
  have haH (H : Subgroup (leviSubgroup b F)) (m) (hm : m ∈ H) : a⁻¹ * m * a ∈ H :=
    (Subgroup.mem_normalizer_iff''.1 (Subgroup.center_le_normalizer _ haM) m).1 hm
  have hcompact := isCompact_iff_compactSpace.1 (HeckeRing.GLn.isCompact_map_iwahori_integer F ι)
  refine pr.invariantsComap_bijective_of_titsSystem
    (K₁ := (iwahoriOne ι 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F))) hsurj hker
    (HeckeRing.GLn.hasUnitProOrder_map_iwahoriOne_integer F ι hq)
    (Subgroup.map_mono iwahoriOne_le_iwahori) ?_ ?_
    (hasIwahoriFactorization_map_upperUnitriangularCongruenceSubgroup hJ).exists_eq_mul
    (ha 0 _ ?_ ?_)
    (haH _) (haH _) (glAffineTitsSystem F ι) (ψ := Subgroup.subtype _) ?_
    (glAffineTitsSystem_subgroupB F ι).symm
    (fun s _ ↦ exists_mem_bruhatCell_isUnit_relIndex_map_iwahori hq s) ?_
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨u, hu, d, rfl⟩ := exists_eq_mul_diagGL_of_mem_upperTriangularCongruenceSubgroup hJ hg
    exact ⟨_, ⟨u, hu, rfl⟩,
      ⟨_, map_mem_leviSubgroup (algebraMap 𝒪[F] F) (diagGL_mem_leviSubgroup b d)⟩,
      ⟨_, diagGL_mem_upperTriangularCongruenceSubgroup d, rfl⟩, map_mul _ _ _⟩
  · rintro m ⟨g, hg, hgm⟩
    rw [← hgm]
    exact Subgroup.le_normalizer_map _ ⟨g, (Subgroup.normal_subgroupOf_iff_le_normalizer
      iwahoriOne_le_iwahori).1 inferInstance hg, rfl⟩
  · rw [zero_add, pow_one]
    refine Subgroup.map_mono fun g hg ↦ mem_upperUnitriangularCongruenceSubgroup_iff.2 ?_
    rw [GeneralLinearGroup.mem_ker_map_quotientMk_iff] at hg
    exact ⟨fun i j hij ↦ by simpa [hij.ne'] using hg i j, fun i ↦ by simpa using hg i i⟩
  · exact Subgroup.map_mono fun g _ ↦
      (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).2 fun _ _ ↦ by simp
  · rw [Subgroup.range_subtype]
    exact map_iwahori_le_ker_kottwitzHom F ι
  · rw [Subgroup.range_subtype, GeneralLinearGroup.mem_ker_kottwitzHom_discreteNormalization_iff,
      Subgroup.subtype_apply, hdet, map_one]

/-- **Iwahori-fixed vectors and the parabolic Jacquet modules of `GL_ι(F)`**, for the quotient
`V_N`. Let `V` be smooth, and let the order of the residue field be a unit of `A`. Then the
projection maps `V^I` isomorphically onto the vectors of `V_N` fixed by `I ∩ M`. -/
theorem jacquetMk_invariantsComap_bijective_map_iwahori [IsSmooth ρ]
    (hq : IsUnit (Nat.card 𝓀[F] : A)) :
    Function.Bijective ((ρ.jacquetMk
      ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b))
      (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup)).invariantsComap 𝓘[F, ι]) := by
  -- The inclusion of `M` in `P` followed by the one of `P` is by definition the inclusion of `M`.
  refine IntertwiningMap.invariantsComap_bijective_map_iwahori
    (ρ.jacquetMk _ (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup))
    (ρ.jacquetMk_surjective _ _) ?_ hq
  exact ρ.ker_jacquetMk_subgroupOf _ (unitriangularSubgroup_le_blockTriangularGroup b)

end Representation
