/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.Corner
public import TauCeti.RepresentationTheory.HeckeAlgebra.Level
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.DoubleCoset

/-!
# Hecke functions and the double-coset Hecke ring

Let `K` be a subgroup of a group `G` commensurated by `G`, and `A` a commutative ring. The algebra
`𝓗(G, K; A)` of Hecke functions, with convolution as product, is isomorphic to the double-coset
Hecke ring `𝕋 (⊤ : Submonoid G) K A` of Shimura: the indicator of `K g K` corresponds to the double
coset of `g`. So the convolution of two indicators is given by Shimura's multiplicities,

`1_{K g₁ K} * 1_{K g₂ K} = ∑_D m(K g₁ K, K g₂ K; D) 1_D`.

If `G` is a locally profinite group, `K` is compact open and `μ` is an `A`-valued Haar measure with
`μ(K) = 1`, then `𝓗(G, K; A)` is the corner `e_K H(G, A) e_K` of the convolution algebra of `G`, by
`Subgroup.HeckeFunctionAlgebra.toCornerAlgEquiv`. This gives isomorphisms of the corner with the
Hecke algebra `H(G, K; A) = End_G(A[G ⧸ K])` of level `K` and with the double-coset Hecke ring.

On the `K`-invariants of a representation, the right action of the double coset of `g` is the Hecke
operator of the indicator of `K g⁻¹ K`.

## Main definitions

* `Subgroup.HeckeFunctionAlgebra.toHeckeRingAlgEquiv K A`: the isomorphism
  `𝓗(G, K; A) ≃ₐ[A] 𝕋 (⊤ : Submonoid G) K A`.
* `Subgroup.HeckeFunctionAlgebra.cornerLevelAlgEquiv U hU μ hμ`: the isomorphism
  `e_U H(G, A) e_U ≃ₐ[A] H(G, U; A)`.
* `Subgroup.HeckeFunctionAlgebra.cornerHeckeRingAlgEquiv U hU μ hμ`: the isomorphism
  `e_U H(G, A) e_U ≃ₐ[A] 𝕋 (⊤ : Submonoid G) U A`.

## Main results

* `Subgroup.HeckeFunctionAlgebra.toHeckeRingAlgEquiv_indicatorDoubleCoset`: the indicator of `K g K`
  goes to the double coset of `g`.
* `Subgroup.HeckeFunctionAlgebra.indicatorDoubleCoset_mul_indicatorDoubleCoset`: the convolution of
  two indicators in terms of multiplicities.
* `Subgroup.HeckeFunctionAlgebra.toHeckeAlgebra_indicatorDoubleCoset_mul_apply`: the same for the
  convolution of test functions on a locally profinite group.
* `Subgroup.HeckeFunctionAlgebra.coe_rightAction_toHeckeRingAlgEquiv_symm_single_mk`: the right
  action of a double coset on invariants as a Hecke operator.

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

section HeckeRing

variable {K : Subgroup G} {A : Type*} [CommRing A] [IsHeckeTriple (⊤ : Submonoid G) K K]

variable (K A) in
/-- **Hecke functions are the double-coset Hecke ring.** For a subgroup `K` commensurated by `G`,
the algebra of Hecke functions `𝓗(G, K; A)`, with convolution as product, is isomorphic to
Shimura's Hecke ring of the double cosets of `K`. The coefficient of `K g K` is the value at `g`. -/
def toHeckeRingAlgEquiv : K.HeckeFunctionAlgebra A ≃ₐ[A] 𝕋 (⊤ : Submonoid G) K A :=
  (toLevelAlgEquiv K A).trans (HeckeAlgebraLevel.toHeckeRingAlgEquiv G K A)

/-- The coefficient of the double coset `K g K` is the value of the Hecke function at `g`. -/
@[simp]
theorem toHeckeRingAlgEquiv_apply_mk (f : K.HeckeFunctionAlgebra A) (g : G) :
    toHeckeRingAlgEquiv K A f (HeckeCoset.mk K K ⟨g, Submonoid.mem_top g⟩) = f g := by
  rw [toHeckeRingAlgEquiv, AlgEquiv.trans_apply, HeckeAlgebraLevel.toHeckeRingAlgEquiv_apply_mk,
    toLevelAlgEquiv_apply_mk, inv_one, one_mul]

/-- The indicator of `K g K` goes to the double coset of `g`. -/
@[simp]
theorem toHeckeRingAlgEquiv_indicatorDoubleCoset (g : G) :
    toHeckeRingAlgEquiv K A (indicatorDoubleCoset K A g) =
      HeckeCosetModule.single A (HeckeCoset.mk K K ⟨g, Submonoid.mem_top g⟩) 1 := by
  rw [toHeckeRingAlgEquiv, AlgEquiv.trans_apply, toLevelAlgEquiv_indicator_doubleCoset,
    HeckeAlgebraLevel.toHeckeRingAlgEquiv_indicator_orbit]

/-- The inverse isomorphism sends `c` times the double coset of `g` to `c` times the indicator of
`K g K`. -/
@[simp]
theorem toHeckeRingAlgEquiv_symm_single_mk (g : G) (c : A) :
    (toHeckeRingAlgEquiv K A).symm
        (HeckeCosetModule.single A (HeckeCoset.mk K K ⟨g, Submonoid.mem_top g⟩) c) =
      c • indicatorDoubleCoset K A g := by
  rw [AlgEquiv.symm_apply_eq, map_smul, toHeckeRingAlgEquiv_indicatorDoubleCoset,
    HeckeCosetModule.smul_single_one]

/-- The inverse isomorphism: the value at `x` is the coefficient of the double coset `K x K`. -/
@[simp]
theorem toHeckeRingAlgEquiv_symm_apply (T : 𝕋 (⊤ : Submonoid G) K A) (x : G) :
    (toHeckeRingAlgEquiv K A).symm T x = T (HeckeCoset.mk K K ⟨x, Submonoid.mem_top x⟩) := by
  rw [← toHeckeRingAlgEquiv_apply_mk, AlgEquiv.apply_symm_apply]

/-- **The convolution of two double-coset indicators** takes at `x` the value
`m(K g₁ K, K g₂ K; K x K)`, Shimura's multiplicity. -/
theorem indicatorDoubleCoset_mul_indicatorDoubleCoset_apply (g₁ g₂ x : G) :
    (indicatorDoubleCoset K A g₁ * indicatorDoubleCoset K A g₂) x =
      (multiplicity K K K g₁ g₂ x : A) := by
  have h := toLevelAlgEquiv_apply_mk (indicatorDoubleCoset K A g₁ * indicatorDoubleCoset K A g₂) 1 x
  rw [inv_one, one_mul] at h
  rw [← h, map_mul, toLevelAlgEquiv_indicator_doubleCoset, toLevelAlgEquiv_indicator_doubleCoset,
    HeckeAlgebraLevel.indicator_orbit_mul_indicator_orbit_apply]

/-- **Convolution of double-coset indicators**:
`1_{K g₁ K} * 1_{K g₂ K} = ∑_D m(K g₁ K, K g₂ K; D) 1_D`, where `m` is Shimura's multiplicity. -/
theorem indicatorDoubleCoset_mul_indicatorDoubleCoset (g₁ g₂ : G) :
    indicatorDoubleCoset K A g₁ * indicatorDoubleCoset K A g₂ =
      ∑ᶠ d : DoubleCoset.Quotient (K : Set G) K,
        (multiplicity K K K g₁ g₂ d.out : A) • indicatorDoubleCoset K A d.out := by
  rw [eq_finsum_smul_indicatorDoubleCoset (indicatorDoubleCoset K A g₁ * _)]
  simp only [indicatorDoubleCoset_mul_indicatorDoubleCoset_apply]

/-- **The right action of a double coset on invariants.** On a `K`-invariant vector of a
representation `ρ`, the right action of the element of `H(G, K; A)` given by the double coset
`K g K` is the Hecke operator of the indicator of `K g⁻¹ K`. -/
theorem coe_rightAction_toHeckeRingAlgEquiv_symm_single_mk {V : Type*} [AddCommGroup V] [Module A V]
    (ρ : Representation A G V) (g : G) (v : Representation.invariants (ρ.comp K.subtype)) :
    (HeckeAlgebraLevel.rightAction ρ (MulOpposite.op (toLevelAlgEquiv K A
        ((toHeckeRingAlgEquiv K A).symm (HeckeCosetModule.single A
          (HeckeCoset.mk K K ⟨g, Submonoid.mem_top g⟩) 1)))) v : V) =
      ρ.heckeOp K (indicatorDoubleCoset K A g⁻¹) v := by
  rw [toHeckeRingAlgEquiv_symm_single_mk, one_smul, ← coe_rightAction_toLevelAlgEquiv_compInv,
    compInv_indicatorDoubleCoset, inv_inv]

end HeckeRing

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
