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
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.IwahoriFactorization

/-!
# Admissibility of Jacquet modules for `GL_n` over a local field

Let `F` be a nonarchimedean local field, and let `P = M N` be the standard parabolic subgroup of
`GL_m(F)` of the block upper triangular matrices for a ranking `b` of the indices, with block
diagonal Levi subgroup `M` and unipotent radical `N`. This file applies Jacquet's lemma to show that
the Jacquet module `V_N` of an admissible representation `V` of `GL_m(F)` is an admissible
representation of `M`. The coefficients are an artinian ring in which the pro-orders of small
compact open subgroups are invertible, for instance a field of characteristic zero.

## Main results

* `Representation.IsAdmissible.of_surjective_of_ker_eq_coinvariantsKer_unitriangularSubgroup`: the
  Jacquet module of an admissible representation of `GL_m(F)` is admissible.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorem 3.3.1.
-/

public section

open Matrix OrderDual TauCeti Topology ValuativeRel

namespace Representation

variable {A F I β V W : Type*} [CommRing A] [IsArtinianRing A] [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype I] [DecidableEq I] [LinearOrder β]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] {ρ : Representation A (GL I F) V}

/-- **The Jacquet module of an admissible representation of `GL_m(F)` is admissible**, for every
standard parabolic subgroup `P = M N` with Levi subgroup `M`: if `pr : V → W` is a surjective
`M`-equivariant map with kernel `V(N)`, then `W` is an admissible representation of `M`. For the
quotient `V_N` one takes `pr` to be `Representation.jacquetMk`. -/
theorem IsAdmissible.of_surjective_of_ker_eq_coinvariantsKer_unitriangularSubgroup
    [IsAdmissible ρ] (hA : HasCofinalUnitProOrder A (GL I F)) {b : I → β}
    {J : Representation A (leviSubgroup b F) W}
    (pr : IntertwiningMap (ρ.comp (leviSubgroup b F).subtype) J) (hsurj : Function.Surjective pr)
    (hker : LinearMap.ker pr.toLinearMap =
      Coinvariants.ker (ρ.comp (unitriangularSubgroup b F).subtype)) :
    IsAdmissible J := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let ϖ : Fˣ := Units.mk0 (π : F) (by simpa using hπ.ne_zero)
  -- The exponent of a block is minus the number of indices in the preceding blocks.
  let a : β → ℤ := fun x ↦ -((Finset.univ.filter fun i ↦ b i < x).card : ℤ)
  have ha : Antitone a := fun x y hxy ↦ neg_le_neg <| Nat.cast_le.2 <| Finset.card_le_card <|
    Finset.monotone_filter_right _ fun i _ hi ↦ hi.trans_le hxy
  have hab : StrictAntiOn a (Set.range b) := by
    rintro _ ⟨i, rfl⟩ y - hxy
    refine neg_lt_neg <| Nat.cast_lt.2 <| Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.2
      ⟨Finset.monotone_filter_right _ fun j _ hj ↦ hj.trans hxy, fun h ↦ ?_⟩
    have hi : i ∈ Finset.univ.filter fun j ↦ b j < y := by simpa using hxy
    rw [← h] at hi
    simp at hi
  refine IsAdmissible.of_surjective_of_ker_eq_coinvariantsKer continuous_subtypeVal pr hsurj hker
    fun U ↦ ?_
  obtain ⟨s, hs, hsU⟩ := mem_nhds_induced _ _ _ |>.1 (U.isOpen.mem_nhds U.one_mem)
  obtain ⟨K₀, hK₀c, hK₀, hK₀s⟩ := hA.exists_openSubgroup_subset hs
  obtain ⟨r, hr, hrK⟩ := (hasBasis_nhds_one_map_ker_map_quotientMk I F).mem_iff.1
    (K₀.isOpen.mem_nhds K₀.one_mem)
  have hKo := isOpen_map_ker_map_quotientMk (I := I) (F := F) r
  have hKc := isCompact_map_ker_map_quotientMk (I := I) (F := F) r
  refine ⟨_, unitriangularSubgroup (toDual ∘ b) F,
    ⟨blockCocharacter b ϖ a, blockCocharacter_mem_leviSubgroup ϖ a⟩, hKc, hKo,
    HasUnitProOrder.mono_openSubgroup (H := ⟨_, hKo⟩) hK₀ hK₀c hrK,
    hasIwahoriFactorization_map_ker_map_quotientMk ?_,
    isStrictlyPositive_blockCocharacter hπ rfl ha hab r, ?_, fun x hx ↦ hsU (hK₀s (hrK hx))⟩
  · exact (Ideal.pow_le_self hr).trans (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge
  · -- The cocharacter is central in the Levi subgroup.
    refine Subgroup.mem_normalizer_iff.2 fun x ↦ ?_
    have hx : Commute (⟨blockCocharacter b ϖ a, blockCocharacter_mem_leviSubgroup ϖ a⟩ :
        leviSubgroup b F) x := Subtype.ext (commute_blockCocharacter x.property ϖ a)
    rw [hx.eq, mul_inv_cancel_right]

end Representation
