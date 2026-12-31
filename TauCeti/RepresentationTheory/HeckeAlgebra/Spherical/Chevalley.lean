/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Involution
public import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
public import TauCeti.RepresentationTheory.HeckeAlgebra.Level
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Cartan

/-!
# The spherical Hecke algebra of a split Chevalley group

Let `O` be a discrete valuation ring with fraction field `K`, and `𝒢` the split semisimple Chevalley
group scheme of a Chevalley datum. This file proves by Gelfand's trick that the Hecke algebra of
`(𝒢(K), 𝒢(O))` is commutative, over every commutative semiring of coefficients.

By the Cartan decomposition, `𝒢(K)` is the union of the double cosets `𝒢(O) π^l 𝒢(O)` of the
cocharacters `l` of the split torus. The Chevalley involution `τ` maps `𝒢(O)` to itself and inverts
the torus. So `τ g⁻¹` lies in the double coset of `g` for every `g`, and convolution of
`𝒢(O)`-bi-invariant functions commutes. Unlike the opposition by the longest Weyl element, `τ` needs
no assumption on the type or the isogeny class. For the algebra of Hecke functions, neither
completeness of `O` nor finiteness of its residue field is needed. The Hecke algebra of level
`𝒢(O)` is defined when every double coset of `𝒢(O)` is a finite union of left cosets, as it is over
a complete `O` with finite residue field.

## Main results

All in the namespace `TauCeti.DynkinType.ChevalleyDatum`.

* `exists_chevalleyInvolution_inv_eq_mul_mul`: `τ g⁻¹ ∈ 𝒢(O) g 𝒢(O)` for every `g ∈ 𝒢(K)`.
* `instCommSemiringHeckeFunctionAlgebra`: the algebra of Hecke functions of `(𝒢(K), 𝒢(O))` is
  commutative.
* `isMulCommutative_heckeAlgebraLevel`: the Hecke algebra of level `𝒢(O)` is commutative, if every
  double coset of `𝒢(O)` in `𝒢(K)` is a finite union of left cosets.

## References

* J. Tits, *Reductive groups over local fields*, Automorphic Forms, Representations and
  L-Functions, Proc. Sympos. Pure Math. 33 (1979), §3.3.3.
* J. R. Getz, *An introduction to automorphic representations*, §8.
-/

public section

noncomputable section

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
  {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]

/-- The homomorphism `𝒢(O) → 𝒢(K)`. -/
local notation "φ" => GeneralLinear.IntegralPointsPresentation.map (pointsPresentation D O)
  (pointsPresentation D K) (algebraMap O K)

/-- **Gelfand's double coset condition for a split Chevalley group.** Let `O` be a discrete
valuation ring with fraction field `K`, and `τ` the Chevalley involution. Then `τ g⁻¹` lies in
`𝒢(O) g 𝒢(O)` for every `g ∈ 𝒢(K)`. -/
theorem exists_chevalleyInvolution_inv_eq_mul_mul (g : D.points K) :
    ∃ a ∈ (φ).range, ∃ b ∈ (φ).range, D.chevalleyInvolution K g⁻¹ = a * g * b := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hp0 : algebraMap O K p ≠ 0 := by simpa using hp.ne_zero
  obtain ⟨l, -, k, k', rfl⟩ :=
    D.exists_eq_map_mul_torusPoints_zpow_mul_map hp (Units.val_mk0 hp0) g
  refine ⟨φ (D.chevalleyInvolution O k'⁻¹ * k⁻¹), ⟨_, rfl⟩,
    φ (k'⁻¹ * D.chevalleyInvolution O k⁻¹), ⟨_, rfl⟩, ?_⟩
  have h (k : D.points O) : D.chevalleyInvolution K (φ k) = φ (D.chevalleyInvolution O k) :=
    D.chevalleyInvolution_map _ k
  simp only [mul_inv_rev, map_mul, map_inv, h, chevalleyInvolution_torusPoints, inv_inv]
  group

/-- **The spherical Hecke algebra of a split Chevalley group is commutative.** For a discrete
valuation ring `O` with fraction field `K` and a commutative semiring `A`, the algebra of Hecke
functions `𝒢(O) \ 𝒢(K) / 𝒢(O) → A` is commutative. -/
instance instCommSemiringHeckeFunctionAlgebra {A : Type*} [CommSemiring A] :
    CommSemiring ((φ).range.HeckeFunctionAlgebra A) where
  mul_comm := Subgroup.HeckeFunctionAlgebra.commute_of_inv_mem_doubleCoset
    (D.chevalleyInvolution K) D.exists_chevalleyInvolution_inv_eq_mul_mul

/-- **The Hecke algebra of level `𝒢(O)` is commutative**, for a discrete valuation ring `O` with
fraction field `K` such that every double coset of `𝒢(O)` in `𝒢(K)` is a finite union of left
cosets. -/
instance isMulCommutative_heckeAlgebraLevel {A : Type*} [CommRing A]
    [FiniteStabilizerOrbits (D.points K) (D.points K ⧸ (φ).range)] :
    IsMulCommutative (HeckeAlgebraLevel (D.points K) (φ).range A) :=
  (Subgroup.HeckeFunctionAlgebra.toLevelAlgEquiv (φ).range A).toMulEquiv.isMulCommutative.1
    ⟨⟨mul_comm⟩⟩

end TauCeti.DynkinType.ChevalleyDatum
