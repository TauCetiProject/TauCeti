/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Degree
public import TauCeti.RepresentationTheory.HeckeAlgebra.Degree
public import TauCeti.RepresentationTheory.HeckeAlgebra.Level
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.DoubleCoset
import TauCeti.NumberTheory.HeckeRing.Normalizer

/-!
# Hecke functions and the double-coset Hecke ring

Let `K` be a subgroup of a group `G` commensurated by `G`, and `A` a commutative ring. The algebra
`𝓗(G, K; A)` of Hecke functions, with convolution as product, is isomorphic to the double-coset
Hecke ring `𝕋 (⊤ : Submonoid G) K A` of Shimura: the indicator of `K g K` corresponds to the double
coset of `g`. So the convolution of two indicators is given by Shimura's multiplicities,

`1_{K g₁ K} * 1_{K g₂ K} = ∑_D m(K g₁ K, K g₂ K; D) 1_D`.

The isomorphism is the composite of `Subgroup.HeckeFunctionAlgebra.toLevelAlgEquiv` with the
comparison `TauCeti.HeckeAlgebraLevel.toHeckeRingAlgEquiv` of the Hecke algebra
`H(G, K; A) = End_G(A[G ⧸ K])` of level `K` with the Hecke ring.

The degree homomorphism of the Hecke ring becomes the degree homomorphism
`Subgroup.HeckeFunctionAlgebra.deg` on Hecke functions, the sum over `G ⧸ K`.

On the `K`-invariants of a representation, the right action of the double coset of `g` is the Hecke
operator of the indicator of `K g⁻¹ K`.

For a locally profinite group, the corner forms of these isomorphisms are in
`TauCeti.RepresentationTheory.HeckeAlgebra.Corner.HeckeRing`.

## Main definitions

* `Subgroup.HeckeFunctionAlgebra.toHeckeRingAlgEquiv K A`: the isomorphism
  `𝓗(G, K; A) ≃ₐ[A] 𝕋 (⊤ : Submonoid G) K A`.

## Main results

* `Subgroup.HeckeFunctionAlgebra.toHeckeRingAlgEquiv_indicatorDoubleCoset`: the indicator of `K g K`
  goes to the double coset of `g`.
* `LeftCosetModule.deg_toHeckeRingAlgEquiv`: the isomorphism preserves degrees.
* `TauCeti.HeckeAlgebraLevel.toHeckeRingAlgEquiv_toLevelAlgEquiv`: the isomorphism is the composite
  through the Hecke algebra of level `K`.
* `Subgroup.HeckeFunctionAlgebra.indicatorDoubleCoset_mul_indicatorDoubleCoset`: the convolution of
  two indicators in terms of multiplicities.
* `Subgroup.HeckeFunctionAlgebra.indicatorDoubleCoset_mul_indicatorDoubleCoset_of_mem_normalizer`:
  multiplication by the double coset of an element that normalizes `K`.
* `TauCeti.HeckeAlgebraLevel.coe_rightAction_toHeckeRingAlgEquiv_symm_single_mk`: the right
  action of a double coset on invariants as a Hecke operator.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Chapter 3, §3.1.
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

/-- The comparison of the Hecke algebra of level `K` with the Hecke ring, applied to the kernel of
a Hecke function, is the isomorphism of Hecke functions with the Hecke ring. -/
@[simp]
theorem _root_.TauCeti.HeckeAlgebraLevel.toHeckeRingAlgEquiv_toLevelAlgEquiv
    (f : K.HeckeFunctionAlgebra A) :
    HeckeAlgebraLevel.toHeckeRingAlgEquiv G K A (toLevelAlgEquiv K A f) =
      toHeckeRingAlgEquiv K A f :=
  (rfl)

/-- The coefficients of the Hecke function of a kernel `h` are those of `h`. -/
@[simp]
theorem toHeckeRingAlgEquiv_toLevelAlgEquiv_symm (h : HeckeAlgebraLevel G K A) :
    toHeckeRingAlgEquiv K A ((toLevelAlgEquiv K A).symm h) =
      HeckeAlgebraLevel.toHeckeRingAlgEquiv G K A h := by
  rw [← HeckeAlgebraLevel.toHeckeRingAlgEquiv_toLevelAlgEquiv, AlgEquiv.apply_symm_apply]

/-- The kernel of the Hecke function with coefficients `T` is the element of the Hecke algebra of
level `K` with coefficients `T`. -/
@[simp]
theorem toLevelAlgEquiv_toHeckeRingAlgEquiv_symm (T : 𝕋 (⊤ : Submonoid G) K A) :
    toLevelAlgEquiv K A ((toHeckeRingAlgEquiv K A).symm T) =
      (HeckeAlgebraLevel.toHeckeRingAlgEquiv G K A).symm T := by
  rw [AlgEquiv.eq_symm_apply, HeckeAlgebraLevel.toHeckeRingAlgEquiv_toLevelAlgEquiv,
    AlgEquiv.apply_symm_apply]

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

/-- **Comparison of degrees.** The degree of the element of the Hecke ring given by a Hecke function
is the degree of the function. -/
@[simp]
theorem _root_.LeftCosetModule.deg_toHeckeRingAlgEquiv (f : K.HeckeFunctionAlgebra A) :
    LeftCosetModule.deg (⊤ : Submonoid G) K A (toHeckeRingAlgEquiv K A f) = deg K A f := by
  obtain ⟨T, rfl⟩ := (toHeckeRingAlgEquiv K A).symm.surjective f
  rw [AlgEquiv.apply_symm_apply]
  induction T using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd T T' hT hT' => simp only [map_add, hT, hT']
  | hsingle D c =>
    induction D using HeckeCoset.induction with | _ g
    obtain ⟨g, hg⟩ := g
    simp [mul_comm]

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

/-- If `z` normalizes `K`, then `1_{K z K} * 1_{K g K} = 1_{K z g K}`. -/
theorem indicatorDoubleCoset_mul_indicatorDoubleCoset_of_mem_normalizer {z : G}
    (hz : z ∈ Subgroup.normalizer (K : Set G)) (g : G) :
    indicatorDoubleCoset K A z * indicatorDoubleCoset K A g = indicatorDoubleCoset K A (z * g) := by
  apply (toHeckeRingAlgEquiv K A).injective
  rw [map_mul, toHeckeRingAlgEquiv_indicatorDoubleCoset, toHeckeRingAlgEquiv_indicatorDoubleCoset,
    toHeckeRingAlgEquiv_indicatorDoubleCoset]
  exact HeckeCosetModule.single_mul_single_of_mem_normalizer A hz

/-- **The right action of a double coset on invariants.** On a `K`-invariant vector of a
representation `ρ`, the right action of the element of `H(G, K; A)` given by the double coset
`K g K` is the Hecke operator of the indicator of `K g⁻¹ K`. -/
theorem _root_.TauCeti.HeckeAlgebraLevel.coe_rightAction_toHeckeRingAlgEquiv_symm_single_mk
    {V : Type*} [AddCommGroup V] [Module A V] (ρ : Representation A G V) (g : G)
    (v : Representation.invariants (ρ.comp K.subtype)) :
    (HeckeAlgebraLevel.rightAction ρ (MulOpposite.op
        ((HeckeAlgebraLevel.toHeckeRingAlgEquiv G K A).symm (HeckeCosetModule.single A
          (HeckeCoset.mk K K ⟨g, Submonoid.mem_top g⟩) 1))) v : V) =
      ρ.heckeOp K (indicatorDoubleCoset K A g⁻¹) v := by
  rw [← toLevelAlgEquiv_toHeckeRingAlgEquiv_symm, toHeckeRingAlgEquiv_symm_single_mk, one_smul,
    ← coe_rightAction_toLevelAlgEquiv_compInv, compInv_indicatorDoubleCoset, inv_inv]

end HeckeRing

end Subgroup.HeckeFunctionAlgebra
