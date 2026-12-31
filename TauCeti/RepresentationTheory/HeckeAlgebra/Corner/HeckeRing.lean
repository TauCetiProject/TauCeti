/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.Corner.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.HeckeRing

/-!
# The corner of the Hecke algebra and the double-coset Hecke ring

If `G` is a locally profinite group, `U` is a compact open subgroup and `μ` is an `A`-valued Haar
measure with `μ(U) = 1`, then the algebra `𝓗(G, U; A)` of Hecke functions is the corner
`e_U H(G, A) e_U` of the convolution algebra of `G`, by
`Subgroup.HeckeFunctionAlgebra.toCornerAlgEquiv`. Composing its inverse with
`Subgroup.HeckeFunctionAlgebra.toLevelAlgEquiv` and with
`Subgroup.HeckeFunctionAlgebra.toHeckeRingAlgEquiv` gives isomorphisms of the corner with the Hecke
algebra `H(G, U; A) = End_G(A[G ⧸ U])` of level `U` and with Shimura's double-coset Hecke ring.
So the convolution of the indicators of two double cosets is given by Shimura's multiplicities.

## Main definitions

* `Subgroup.HeckeFunctionAlgebra.cornerLevelAlgEquiv U hU μ hμ`: the isomorphism
  `e_U H(G, A) e_U ≃ₐ[A] H(G, U; A)`.
* `Subgroup.HeckeFunctionAlgebra.cornerHeckeRingAlgEquiv U hU μ hμ`: the isomorphism
  `e_U H(G, A) e_U ≃ₐ[A] 𝕋 (⊤ : Submonoid G) U A`.

## Main results

* `Subgroup.HeckeFunctionAlgebra.cornerLevelAlgEquiv_toCornerAlgEquiv`,
  `Subgroup.HeckeFunctionAlgebra.cornerHeckeRingAlgEquiv_toCornerAlgEquiv` and
  `TauCeti.HeckeAlgebraLevel.toHeckeRingAlgEquiv_cornerLevelAlgEquiv`: compatibility of the
  isomorphisms with each other.
* `Subgroup.HeckeFunctionAlgebra.toHeckeAlgebra_indicatorDoubleCoset_mul_apply`: the convolution of
  the indicators of two double cosets in terms of multiplicities.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Chapter 3, §3.1.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.1, Proposition, pp. 34–35.
-/

public section

noncomputable section

open DoubleCoset TauCeti
open scoped HeckeCosetModule

namespace Subgroup.HeckeFunctionAlgebra

variable {G : Type*} [Group G]

section Corner

variable {A : Type*} [CommRing A] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [ContinuousConstSMul G G]
  (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (μ : HaarMeasureWithValues A G)
  (hμ : μ (U.toCompactOpens hU) = 1)

/-- **The corner of the Hecke algebra is the Hecke algebra of level `U`.** For a compact open
subgroup `U` with `μ(U) = 1`, the corner `e_U H(G, A) e_U` of the convolution algebra is isomorphic
to `H(G, U; A) = End_G(A[G ⧸ U])`. -/
def cornerLevelAlgEquiv [FiniteStabilizerOrbits G (G ⧸ (U : Subgroup G))] :
    (isIdempotentElem_normalizedIndicatorOne U hU μ hμ).Corner ≃ₐ[A]
      HeckeAlgebraLevel G (U : Subgroup G) A :=
  (toCornerAlgEquiv U hU μ hμ).symm.trans (toLevelAlgEquiv (U : Subgroup G) A)

/-- The kernel of a function `F` in the corner is `(x U, y U) ↦ F (x⁻¹ y)`. -/
@[simp]
theorem cornerLevelAlgEquiv_apply_mk [FiniteStabilizerOrbits G (G ⧸ (U : Subgroup G))]
    (F : (isIdempotentElem_normalizedIndicatorOne U hU μ hμ).Corner) (x y : G) :
    (cornerLevelAlgEquiv U hU μ hμ F : (G ⧸ (U : Subgroup G)) × (G ⧸ (U : Subgroup G)) → A)
        ((x : G ⧸ (U : Subgroup G)), (y : G ⧸ (U : Subgroup G))) =
      F.val.toCompactlySupported.val (x⁻¹ * y) := by
  rw [cornerLevelAlgEquiv, AlgEquiv.trans_apply, toLevelAlgEquiv_apply_mk,
    toCornerAlgEquiv_symm_apply]

/-- The inverse isomorphism: the function of the corner attached to a kernel `h` is
`x ↦ h (U, x U)`. -/
@[simp]
theorem cornerLevelAlgEquiv_symm_apply [FiniteStabilizerOrbits G (G ⧸ (U : Subgroup G))]
    (h : HeckeAlgebraLevel G (U : Subgroup G) A) (x : G) :
    ((cornerLevelAlgEquiv U hU μ hμ).symm h).val.toCompactlySupported.val x =
      (h : (G ⧸ (U : Subgroup G)) × (G ⧸ (U : Subgroup G)) → A)
        (((1 : G) : G ⧸ (U : Subgroup G)), (x : G ⧸ (U : Subgroup G))) := by
  rw [cornerLevelAlgEquiv, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm, toCornerAlgEquiv_apply,
    toHeckeAlgebra_apply, toLevelAlgEquiv_symm_apply]

/-- The kernel of the corner element of a Hecke function `f` is the kernel of `f`. -/
@[simp]
theorem cornerLevelAlgEquiv_toCornerAlgEquiv [FiniteStabilizerOrbits G (G ⧸ (U : Subgroup G))]
    (f : (U : Subgroup G).HeckeFunctionAlgebra A) :
    cornerLevelAlgEquiv U hU μ hμ (toCornerAlgEquiv U hU μ hμ f) = toLevelAlgEquiv _ A f := by
  rw [cornerLevelAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]

variable [IsHeckeTriple (⊤ : Submonoid G) (U : Subgroup G) U]

/-- **The corner of the Hecke algebra is the double-coset Hecke ring.** For a compact open
subgroup `U` with `μ(U) = 1`, the corner `e_U H(G, A) e_U` of the convolution algebra is isomorphic
to Shimura's Hecke ring of the double cosets of `U`. The coefficient of `U g U` is the value at `g`.
The instance `IsHeckeTriple (⊤ : Submonoid G) U U` is
`IsHeckeTriple.top_of_isCompact_of_isOpen`. -/
def cornerHeckeRingAlgEquiv :
    (isIdempotentElem_normalizedIndicatorOne U hU μ hμ).Corner ≃ₐ[A]
      𝕋 (⊤ : Submonoid G) (U : Subgroup G) A :=
  (toCornerAlgEquiv U hU μ hμ).symm.trans (toHeckeRingAlgEquiv (U : Subgroup G) A)

/-- The coefficient of the double coset `U g U` is the value at `g`. -/
@[simp]
theorem cornerHeckeRingAlgEquiv_apply_mk
    (F : (isIdempotentElem_normalizedIndicatorOne U hU μ hμ).Corner) (g : G) :
    cornerHeckeRingAlgEquiv U hU μ hμ F (HeckeCoset.mk _ _ ⟨g, Submonoid.mem_top g⟩) =
      F.val.toCompactlySupported.val g := by
  rw [cornerHeckeRingAlgEquiv, AlgEquiv.trans_apply, toHeckeRingAlgEquiv_apply_mk,
    toCornerAlgEquiv_symm_apply]

/-- The inverse isomorphism: the value at `x` is the coefficient of the double coset `U x U`. -/
@[simp]
theorem cornerHeckeRingAlgEquiv_symm_apply (T : 𝕋 (⊤ : Submonoid G) (U : Subgroup G) A) (x : G) :
    ((cornerHeckeRingAlgEquiv U hU μ hμ).symm T).val.toCompactlySupported.val x =
      T (HeckeCoset.mk _ _ ⟨x, Submonoid.mem_top x⟩) := by
  rw [cornerHeckeRingAlgEquiv, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm,
    toCornerAlgEquiv_apply, toHeckeAlgebra_apply, toHeckeRingAlgEquiv_symm_apply]

/-- The inverse isomorphism sends `c` times the double coset of `g` to `c` times the indicator of
`U g U`. -/
@[simp]
theorem coe_cornerHeckeRingAlgEquiv_symm_single_mk (g : G) (c : A) :
    ((cornerHeckeRingAlgEquiv U hU μ hμ).symm (HeckeCosetModule.single A
        (HeckeCoset.mk _ _ ⟨g, Submonoid.mem_top g⟩) c)).val =
      c • (indicatorDoubleCoset (U : Subgroup G) A g).toHeckeAlgebra U hU μ := by
  rw [cornerHeckeRingAlgEquiv, AlgEquiv.symm_trans_apply, toHeckeRingAlgEquiv_symm_single_mk,
    AlgEquiv.symm_symm, toCornerAlgEquiv_apply, toHeckeAlgebra_smul]

/-- The coefficients of the corner element of a Hecke function `f` are those of `f`. -/
@[simp]
theorem cornerHeckeRingAlgEquiv_toCornerAlgEquiv (f : (U : Subgroup G).HeckeFunctionAlgebra A) :
    cornerHeckeRingAlgEquiv U hU μ hμ (toCornerAlgEquiv U hU μ hμ f) =
      toHeckeRingAlgEquiv _ A f := by
  rw [cornerHeckeRingAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]

/-- The comparison of the Hecke algebra of level `U` with the Hecke ring, applied to the kernel of
a corner element, gives the coefficients of the corner element. -/
@[simp]
theorem _root_.TauCeti.HeckeAlgebraLevel.toHeckeRingAlgEquiv_cornerLevelAlgEquiv
    [FiniteStabilizerOrbits G (G ⧸ (U : Subgroup G))]
    (F : (isIdempotentElem_normalizedIndicatorOne U hU μ hμ).Corner) :
    HeckeAlgebraLevel.toHeckeRingAlgEquiv G U A (cornerLevelAlgEquiv U hU μ hμ F) =
      cornerHeckeRingAlgEquiv U hU μ hμ F := by
  rw [cornerLevelAlgEquiv, AlgEquiv.trans_apply,
    HeckeAlgebraLevel.toHeckeRingAlgEquiv_toLevelAlgEquiv, cornerHeckeRingAlgEquiv,
    AlgEquiv.trans_apply]

include hμ in
/-- **The convolution of the indicators of two double cosets** `U g₁ U` and `U g₂ U` in the Hecke
algebra of `G`, for `μ(U) = 1`, takes at `x` the value `m(U g₁ U, U g₂ U; U x U)`, Shimura's
multiplicity. -/
theorem toHeckeAlgebra_indicatorDoubleCoset_mul_apply (g₁ g₂ x : G) :
    ((indicatorDoubleCoset (U : Subgroup G) A g₁).toHeckeAlgebra U hU μ *
        (indicatorDoubleCoset (U : Subgroup G) A g₂).toHeckeAlgebra U hU μ).toCompactlySupported.val
          x = (multiplicity (U : Subgroup G) (U : Subgroup G) (U : Subgroup G) g₁ g₂ x : A) := by
  rw [← toHeckeAlgebra_mul U hU μ hμ, toHeckeAlgebra_apply,
    indicatorDoubleCoset_mul_indicatorDoubleCoset_apply]

end Corner

end Subgroup.HeckeFunctionAlgebra
