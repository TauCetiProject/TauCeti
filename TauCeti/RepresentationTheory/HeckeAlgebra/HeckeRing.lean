/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.One
public import TauCeti.NumberTheory.HeckeRing.ToFunction
public import TauCeti.RepresentationTheory.HeckeAlgebra.Level
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.DoubleCoset
import TauCeti.NumberTheory.HeckeRing.LinearExtension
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

For a submonoid `Δ` of `G` that forms a Hecke pair with `K`, and coefficients in a commutative
semiring, extension by zero from `Δ` to `G` is an injective homomorphism of algebras from `𝕋 Δ K A`
to the Hecke functions on `G`. Restriction of Hecke functions to `Δ` is a linear map in the other
direction, and restriction after extension is the identity.

On the `K`-invariants of a representation, the right action of the double coset of `g` is the Hecke
operator of the indicator of `K g⁻¹ K`.

For a locally profinite group, the corner forms of these isomorphisms are in
`TauCeti.RepresentationTheory.HeckeAlgebra.Corner.HeckeRing`.

## Main definitions

* `HeckeCosetModule.toHeckeFunction`: the Hecke function of an element of `𝕋 Δ K A`, as a
  homomorphism of algebras.
* `HeckeCosetModule.ofHeckeFunction`: the restriction of a Hecke function to `Δ`, as an element of
  `𝕋 Δ K A`.
* `Subgroup.HeckeFunctionAlgebra.toHeckeRingAlgEquiv K A`: the isomorphism
  `𝓗(G, K; A) ≃ₐ[A] 𝕋 (⊤ : Submonoid G) K A`.

## Main results

* `HeckeCosetModule.ofHeckeFunction_toHeckeFunction`,
  `HeckeCosetModule.toHeckeFunction_injective`: restriction after extension is the identity, so
  extension is injective.
* `HeckeCosetModule.toHeckeFunction_ofHeckeFunction`,
  `HeckeCosetModule.mem_range_toHeckeFunction_iff`: the image of the extension consists of the Hecke
  functions that vanish outside `Δ`, and on these extension after restriction is the identity.
* `Subgroup.HeckeFunctionAlgebra.ofHeckeFunction_eq_toHeckeRingAlgEquiv`,
  `Subgroup.HeckeFunctionAlgebra.toHeckeFunction_eq_toHeckeRingAlgEquiv_symm`: for `Δ = G` the two
  maps are the isomorphism and its inverse.
* `Subgroup.HeckeFunctionAlgebra.toHeckeRingAlgEquiv_indicatorDoubleCoset`: the indicator of `K g K`
  goes to the double coset of `g`.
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
open scoped HeckeCosetModule Pointwise

namespace HeckeCosetModule

open Subgroup

variable {G A : Type*} [Group G] [CommSemiring A] {Δ : Submonoid G} {K : Subgroup G}

/-- The Hecke function of an element of the Hecke ring, as a linear map. -/
private def toHeckeFunctionLinearMap [IsHeckeTriple Δ K K] :
    𝕋 Δ K A →ₗ[A] K.HeckeFunctionAlgebra A where
  toFun f := ⟨toFunction f, isHeckeFunction_iff.2 ⟨finite_support_toFunction_on_quotient f,
    fun g _ hk ↦ ⟨by simpa using toFunction_mul_mul f hk K.one_mem g,
      toFunction_mul_right f g hk⟩⟩⟩
  map_add' f f' := HeckeFunctionAlgebra.ext fun g ↦ by simp
  map_smul' c f := HeckeFunctionAlgebra.ext fun g ↦ by simp

private theorem toHeckeFunctionLinearMap_apply [IsHeckeTriple Δ K K] (f : 𝕋 Δ K A) (g : G) :
    toHeckeFunctionLinearMap f g = toFunction f g :=
  rfl

private theorem toHeckeFunctionLinearMap_single [IsHeckeTriple Δ K K] (D : HeckeCoset Δ K K) :
    toHeckeFunctionLinearMap (single A D 1) =
      HeckeFunctionAlgebra.indicatorDoubleCoset K A (D.rep : G) := by
  ext g
  rw [toHeckeFunctionLinearMap_apply, toFunction_single, HeckeCoset.toSet_eq_doubleCoset_rep,
    HeckeFunctionAlgebra.coe_indicatorDoubleCoset, Pi.one_def]

private theorem toHeckeFunctionLinearMap_mul [IsHeckeTriple Δ K K] (f f' : 𝕋 Δ K A) :
    toHeckeFunctionLinearMap (f * f') =
      toHeckeFunctionLinearMap f * toHeckeFunctionLinearMap f' := by
  refine LinearMap.map_mul_of_basis _ (fun D₁ D₂ ↦ HeckeFunctionAlgebra.ext fun g ↦ ?_) f f'
  rw [toHeckeFunctionLinearMap_single, toHeckeFunctionLinearMap_single,
    toHeckeFunctionLinearMap_apply]
  by_cases hg : g ∈ Δ
  · lift g to Δ using hg
    rw [HeckeFunctionAlgebra.indicatorDoubleCoset_mul_indicatorDoubleCoset_apply, toFunction_coe,
      single_mul_single, one_smul, one_smul, structureConstants_apply,
      multiplicity_doubleCoset_congr _ _ (HeckeCoset.rep_mk_mem_doubleCoset g)]
  · -- Both sides vanish outside `Δ`, which contains the two double cosets and their product.
    have hle : K.toSubmonoid ≤ Δ := IsHeckeTriple.left_le K
    have hD (D : HeckeCoset Δ K K) {x : G}
        (hx : HeckeFunctionAlgebra.indicatorDoubleCoset K A (D.rep : G) x ≠ 0) : x ∈ Δ :=
      Submonoid.mem_of_mem_doubleCoset hle hle D.rep.property
        (HeckeFunctionAlgebra.support_indicatorDoubleCoset_subset K A _ hx)
    rw [not_imp_comm.1 (mem_of_toFunction_ne_zero hle hle) hg, eq_comm]
    by_contra h
    obtain ⟨x, hx, y, hy, rfl⟩ := HeckeFunctionAlgebra.support_mul_subset _ _ h
    exact hg (Δ.mul_mem (hD D₁ hx) (hD D₂ hy))

/-- **The Hecke function of an element of the Hecke ring**: the function `∑_D f(D) 1_D` on `G`,
which is zero outside `Δ`, as a homomorphism of algebras in `f`. -/
def toHeckeFunction [IsHeckeTriple Δ K K] : 𝕋 Δ K A →ₐ[A] K.HeckeFunctionAlgebra A :=
  AlgHom.ofLinearMap toHeckeFunctionLinearMap
    (by
      ext g
      rw [toHeckeFunctionLinearMap_apply, one_def, toFunction_single, HeckeCoset.toSet_one,
        HeckeFunctionAlgebra.coe_one, Pi.one_def])
    toHeckeFunctionLinearMap_mul

/-- The values of the Hecke function of `f` are those of `HeckeCosetModule.toFunction f`. -/
@[simp]
theorem toHeckeFunction_apply [IsHeckeTriple Δ K K] (f : 𝕋 Δ K A) (g : G) :
    toHeckeFunction f g = toFunction f g := by
  rw [toHeckeFunction, AlgHom.ofLinearMap_apply, toHeckeFunctionLinearMap_apply]

/-- **The restriction of a Hecke function to `Δ`**, as a linear map to the Hecke ring: the
coefficient of `K g K` with `g ∈ Δ` is the value at `g`. -/
def ofHeckeFunction : K.HeckeFunctionAlgebra A →ₗ[A] 𝕋 Δ K A where
  toFun f := of <| Finsupp.ofSupportFinite (fun D : HeckeCoset Δ K K ↦ f D.rep) <|
    (f.isHeckeFunction.finite_support.preimage HeckeCoset.rep_coe_injective.injOn).subset
      fun D hD ↦ by simpa using hD
  map_add' f f' := by ext D; simp [Finsupp.ofSupportFinite_coe]
  map_smul' c f := by ext D; simp [Finsupp.ofSupportFinite_coe]

/-- The coefficient of the restriction of `f` at a double coset `D` is the value of `f` at the
chosen representative of `D`. -/
theorem ofHeckeFunction_apply (f : K.HeckeFunctionAlgebra A) (D : HeckeCoset Δ K K) :
    (ofHeckeFunction f : 𝕋 Δ K A) D = f D.rep :=
  (rfl)

/-- The coefficient of the restriction of `f` at the double coset of `g` is the value of `f` at
`g`. -/
@[simp]
theorem ofHeckeFunction_apply_mk (f : K.HeckeFunctionAlgebra A) (g : Δ) :
    (ofHeckeFunction f : 𝕋 Δ K A) (HeckeCoset.mk K K g) = f g := by
  obtain ⟨k, hk, l, hl, h⟩ := mem_doubleCoset.1
    (HeckeCoset.rep_mk_mem_doubleCoset (H₁ := K) (H₂ := K) g)
  rw [ofHeckeFunction_apply, h, f.isHeckeFunction.mul_right _ hl, f.isHeckeFunction.mul_left _ hk]

/-- **Restriction after extension by zero is the identity** of the Hecke ring. -/
@[simp]
theorem ofHeckeFunction_toHeckeFunction [IsHeckeTriple Δ K K] (f : 𝕋 Δ K A) :
    ofHeckeFunction (toHeckeFunction f) = f := by
  ext D
  rw [ofHeckeFunction_apply, toHeckeFunction_apply, toFunction_coe, HeckeCoset.mk_rep]

/-- An element of the Hecke ring is determined by its Hecke function. -/
theorem toHeckeFunction_injective [IsHeckeTriple Δ K K] :
    Function.Injective (toHeckeFunction : 𝕋 Δ K A →ₐ[A] K.HeckeFunctionAlgebra A) :=
  Function.LeftInverse.injective ofHeckeFunction_toHeckeFunction

/-- **Extension by zero after restriction is the identity** on the Hecke functions that vanish
outside `Δ`. -/
theorem toHeckeFunction_ofHeckeFunction [IsHeckeTriple Δ K K] {f : K.HeckeFunctionAlgebra A}
    (hf : Function.support f ⊆ Δ) : toHeckeFunction (ofHeckeFunction f : 𝕋 Δ K A) = f := by
  ext g
  rw [toHeckeFunction_apply]
  by_cases hg : g ∈ Δ
  · lift g to Δ using hg
    rw [toFunction_coe, ofHeckeFunction_apply_mk]
  · have hle : K.toSubmonoid ≤ Δ := IsHeckeTriple.left_le K
    rw [not_imp_comm.1 (mem_of_toFunction_ne_zero hle hle) hg,
      Function.notMem_support.1 fun h ↦ hg (hf h)]

/-- **The Hecke functions of the elements of the Hecke ring** of `(Δ, K)` are the Hecke functions
that vanish outside `Δ`. -/
theorem mem_range_toHeckeFunction_iff [IsHeckeTriple Δ K K] {f : K.HeckeFunctionAlgebra A} :
    f ∈ (toHeckeFunction : 𝕋 Δ K A →ₐ[A] K.HeckeFunctionAlgebra A).range ↔
      Function.support f ⊆ Δ := by
  refine ⟨?_, fun hf ↦ ⟨ofHeckeFunction f, toHeckeFunction_ofHeckeFunction hf⟩⟩
  rintro ⟨T, rfl⟩ g hg
  have hle : K.toSubmonoid ≤ Δ := IsHeckeTriple.left_le K
  exact mem_of_toFunction_ne_zero hle hle (by simpa using hg)

/-- The Hecke function of `c [K g K]` is `c` times the indicator of `K g K`. -/
@[simp]
theorem toHeckeFunction_single_mk [IsHeckeTriple Δ K K] (g : Δ) (c : A) :
    toHeckeFunction (single A (HeckeCoset.mk K K g) c) =
      c • HeckeFunctionAlgebra.indicatorDoubleCoset K A (g : G) := by
  classical
  ext x
  simp [Set.indicator_apply]

/-- The restriction to `Δ` of the indicator of `K g K` with `g ∈ Δ` is `[K g K]`. -/
@[simp]
theorem ofHeckeFunction_indicatorDoubleCoset (g : Δ)
    [(ConjAct.toConjAct (g : G) • K).IsFiniteRelIndex K] :
    (ofHeckeFunction (HeckeFunctionAlgebra.indicatorDoubleCoset K A (g : G)) : 𝕋 Δ K A) =
      single A (HeckeCoset.mk K K g) 1 := by
  classical
  ext D
  induction D using HeckeCoset.induction with | h x =>
  rw [ofHeckeFunction_apply_mk, HeckeFunctionAlgebra.coe_indicatorDoubleCoset, single_apply,
    ← HeckeCoset.toSet_mk, Set.indicator_apply, Pi.one_apply]
  exact if_congr (HeckeCoset.mem_toSet_iff.trans eq_comm) rfl rfl

/-- The restriction to `Δ` of the unit, the indicator of `K`, is the unit of the Hecke ring. -/
@[simp]
theorem ofHeckeFunction_one : (ofHeckeFunction 1 : 𝕋 Δ K A) = 1 := by
  ext D
  induction D using HeckeCoset.induction with | h g =>
  rw [ofHeckeFunction_apply_mk, one_apply_mk, HeckeFunctionAlgebra.coe_one]

end HeckeCosetModule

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

/-- For `Δ = G`, the restriction of Hecke functions is the isomorphism with the Hecke ring. -/
theorem ofHeckeFunction_eq_toHeckeRingAlgEquiv (f : K.HeckeFunctionAlgebra A) :
    HeckeCosetModule.ofHeckeFunction f = toHeckeRingAlgEquiv K A f := by
  ext D
  induction D using HeckeCoset.induction with | h g =>
  rw [HeckeCosetModule.ofHeckeFunction_apply_mk, toHeckeRingAlgEquiv_apply_mk f (g : G)]

/-- For `Δ = G`, the Hecke function of an element of the Hecke ring is its image under the inverse
isomorphism. -/
theorem toHeckeFunction_eq_toHeckeRingAlgEquiv_symm (T : 𝕋 (⊤ : Submonoid G) K A) :
    HeckeCosetModule.toHeckeFunction T = (toHeckeRingAlgEquiv K A).symm T := by
  rw [AlgEquiv.eq_symm_apply, ← ofHeckeFunction_eq_toHeckeRingAlgEquiv,
    HeckeCosetModule.ofHeckeFunction_toHeckeFunction]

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
