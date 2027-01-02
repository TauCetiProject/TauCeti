/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.PolynomialAlgebra
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.FiniteType.Tensor.Product
import TauCeti.RingTheory.Localization.TensorProduct
import TauCeti.RingTheory.Polynomial.Nilpotent
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Reduced tensor products after separable field extensions

Extending the scalars of a reduced algebra by a separable algebraic field extension gives a reduced
algebra, since the finite subextensions are étale. Consequently, if `F / E` is a separable algebraic
extension of fields over `k` and `E ⊗[k] A` is reduced, then so is `F ⊗[k] A`.
In particular, every reduced algebra over a perfect field is geometrically reduced.
Localizing the first factor of a reduced tensor product keeps it reduced, so `RatFunc k ⊗[k] A` is
reduced for every reduced `k`-algebra `A`.
The tensor product of two reduced algebras over a perfect field is therefore reduced, with
no finite-generation hypothesis on either factor.
This supplies the reduced tensor square needed to form reductions of affine groups.

Over an arbitrary field `k`, an algebra `A` is geometrically reduced as soon as `L ⊗[k] A` (or
`A ⊗[k] L`) is reduced for one algebraically closed field `L` over `k`, since the algebraic
closure of `k` embeds in `L` and the tensor product over a field preserves injections. Conversely,
over any commutative ring `R`, geometric reducedness is preserved by arbitrary base change
(`S ⊗[R] A` and `A ⊗[R] S`) and by localization, and in particular passes to any total quotient ring
or `FractionRing` of `A ⊗[R] K`.

An algebra over a field that embeds in a product of geometrically reduced algebras is geometrically
reduced (`Algebra.IsGeometricallyReduced.of_forall_algHom`). For instance, this holds for an algebra
whose elements are separated by its rational points.

Separability cannot be dropped: over a field `k` of prime characteristic `p`, if `A` contains an
element `a ∉ k` with `a ^ p ∈ k`, then `a ⊗ 1 - 1 ⊗ a` is a nonzero nilpotent of `A ⊗[k] A`
(`TauCeti.not_isReduced_tensorProduct_of_pow_char_mem_range`).

## References

* The Stacks Project, [Tag 030U](https://stacks.math.columbia.edu/tag/030U),
  reduced algebras after separable field extension.

-/

public section

open scoped TensorProduct

namespace Algebra.IsGeometricallyReduced

/-- Geometric reducedness over any commutative ring is invariant under `R`-algebra isomorphism. -/
theorem of_algEquiv {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    [IsGeometricallyReduced R A] (e : A ≃ₐ[R] B) : IsGeometricallyReduced R B :=
  ⟨fun p _ ↦
    let f := Algebra.TensorProduct.congr
      (AlgEquiv.refl : AlgebraicClosure p.ResidueField ≃ₐ[R] AlgebraicClosure p.ResidueField)
      e.symm
    isReduced_of_injective f f.injective⟩

/-- A `k`-algebra `A` is geometrically reduced as soon as `L ⊗[k] A` is reduced for one
algebraically closed field `L` over `k`. -/
theorem of_isReduced_tensorProduct {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (L : Type*) [Field L] [Algebra k L] [IsAlgClosed L] [IsReduced (L ⊗[k] A)] :
    IsGeometricallyReduced k A := by
  rw [isGeometricallyReduced_field_iff]
  exact isReduced_of_injective
    (Algebra.TensorProduct.map (IsAlgClosed.lift : AlgebraicClosure k →ₐ[k] L) 1)
    (Module.Flat.rTensor_preserves_injective_linearMap _ (RingHom.injective _))

/-- A `k`-algebra `A` is geometrically reduced as soon as `A ⊗[k] L` is reduced for one
algebraically closed field `L` over `k`. -/
theorem of_isReduced_tensorProduct' {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (L : Type*) [Field L] [Algebra k L] [IsAlgClosed L] [IsReduced (A ⊗[k] L)] :
    IsGeometricallyReduced k A :=
  have : IsReduced (L ⊗[k] A) :=
    isReduced_of_injective (Algebra.TensorProduct.comm k L A)
      (Algebra.TensorProduct.comm k L A).injective
  of_isReduced_tensorProduct L

/-- If homomorphisms `f i : A → B i` to geometrically reduced algebras over a field detect whether
an element of `A` is zero, then `A` is geometrically reduced. The family may be infinite. -/
theorem of_forall_algHom {k A ι : Type*} {B : ι → Type*} [Field k] [Ring A] [Algebra k A]
    [∀ i, Ring (B i)] [∀ i, Algebra k (B i)] [∀ i, IsGeometricallyReduced k (B i)]
    (f : ∀ i, A →ₐ[k] B i) (hf : ∀ x, (∀ i, f i x = 0) → x = 0) : IsGeometricallyReduced k A := by
  have : IsReduced (A ⊗[k] AlgebraicClosure k) := ⟨fun x hx ↦
    TauCeti.tensor_eq_zero_of_forall_rTensor_eq_zero (fun i ↦ (f i).toLinearMap) hf x fun i ↦ by
      have : IsReduced (B i ⊗[k] AlgebraicClosure k) := isReduced_of_injective
        (Algebra.TensorProduct.comm k _ _) (Algebra.TensorProduct.comm k _ _).injective
      -- `f i ⊗ id` as a linear map is the underlying linear map of `f i ⊗ id` as an algebra map.
      exact (hx.map (Algebra.TensorProduct.map (f i) (.id k (AlgebraicClosure k)))).eq_zero⟩
  exact of_isReduced_tensorProduct' (AlgebraicClosure k)

end Algebra.IsGeometricallyReduced

namespace TauCeti

/-- Extending the scalars of a reduced algebra by a separable algebraic field extension gives a
reduced algebra. Neither factor needs to be finite or finitely generated. -/
instance isReduced_tensorProduct_of_isSeparable {k : Type*} [Field k] {A L : Type*} [CommRing A]
    [Algebra k A] [IsReduced A] [Field L] [Algebra k L] [Algebra.IsSeparable k L] :
    IsReduced (A ⊗[k] L) := by
  -- Finitely generated subalgebras of `L` are finite separable field extensions, hence étale,
  -- so their scalar extensions preserve reducedness (`TauCeti.isReduced_of_smooth`).
  apply IsReduced.tensorProduct_of_flat_of_forall_fg
  intro B hB
  let : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.FiniteType k B := ⟨B.fg_top.mpr hB⟩
  have : Algebra.IsSeparable k B := Algebra.IsSeparable.of_algHom (E' := L) (f := B.val)
  have : Algebra.FormallyEtale k B := Algebra.FormallyEtale.of_isSeparable k B
  have : Algebra.Etale k B := ⟨inferInstance,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact isReduced_of_smooth A (A ⊗[k] B)

/-- Let `F / E` be a separable algebraic extension of fields over `k`. If `E ⊗[k] A` is reduced,
then so is `F ⊗[k] A`. -/
theorem isReduced_tensorProduct_of_isReduced_of_isSeparable (k : Type*) [CommRing k] {E F : Type*}
    [Field E] [Field F] [Algebra k E] [Algebra E F] [Algebra k F] [IsScalarTower k E F]
    [Algebra.IsSeparable E F] (A : Type*) [CommRing A] [Algebra k A] [hE : IsReduced (E ⊗[k] A)] :
    IsReduced (F ⊗[k] A) := by
  -- `F ⊗[k] A = (E ⊗[k] A) ⊗[E] F`
  let e := (Algebra.TensorProduct.cancelBaseChange k E E F A).symm.trans
    (Algebra.TensorProduct.comm E F (E ⊗[k] A))
  exact isReduced_of_injective e e.injective

/-- Let `B` be a localization of the `k`-algebra `A`. If `A ⊗[k] L` is reduced, then so is
`B ⊗[k] L`. -/
theorem isReduced_tensorProduct_of_isLocalization {k : Type*} [CommRing k] {A : Type*} [CommRing A]
    [Algebra k A] (M : Submonoid A) (B : Type*) [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [IsLocalization M B] (L : Type*) [CommRing L] [Algebra k L]
    [IsReduced (A ⊗[k] L)] : IsReduced (B ⊗[k] L) := by
  -- `B ⊗[k] L` is the localization of `A ⊗[k] L` at the image of `M`
  let φ : A ⊗[k] L →ₐ[k] B ⊗[k] L :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A B) (AlgHom.id k L)
  algebraize [φ.toRingHom]
  have := IsLocalization.tensorProduct_tensorProduct_of_algebraMap_eq k L M B rfl
  -- `isReduced_localizationPreserves` needs both rings in one universe, so pass through the
  -- `Localization` instance instead
  let e := IsLocalization.algEquiv (Algebra.algebraMapSubmonoid (A ⊗[k] L) M) (B ⊗[k] L)
    (Localization (Algebra.algebraMapSubmonoid (A ⊗[k] L) M))
  exact isReduced_of_injective e e.injective

/-- The tensor product of a reduced algebra over a domain `k` with the rational function field
`RatFunc k` is reduced. -/
instance isReduced_ratFunc_tensorProduct {k : Type*} [CommRing k] [IsDomain k] {A : Type*}
    [CommRing A] [IsReduced A] [Algebra k A] : IsReduced (RatFunc k ⊗[k] A) := by
  -- `k[X] ⊗[k] A = A[X]` is reduced, and `RatFunc k` is a localization of `k[X]`
  have : IsReduced (Polynomial k ⊗[k] A) :=
    let e := (Algebra.TensorProduct.comm k _ A).trans (polyEquivTensor k A).symm
    isReduced_of_injective e e.injective
  exact isReduced_tensorProduct_of_isLocalization (nonZeroDivisors (Polynomial k)) _ A

section PerfectField

variable (k : Type*) [Field k] [PerfectField k]

/-- A reduced algebra over a perfect field is geometrically reduced, without a
finite-generation hypothesis. -/
instance instIsGeometricallyReducedOfPerfectField
    (A : Type*) [CommRing A] [Algebra k A] [IsReduced A] :
    Algebra.IsGeometricallyReduced k A := by
  rw [Algebra.isGeometricallyReduced_field_iff]
  exact isReduced_of_injective (Algebra.TensorProduct.comm k (AlgebraicClosure k) A)
    (Algebra.TensorProduct.comm k (AlgebraicClosure k) A).injective

/-- The tensor product of reduced algebras over a perfect field is reduced. Neither factor
needs to be finitely generated. -/
instance instIsReducedTensorProductOfPerfectField
    (A B : Type*) [CommRing A] [Algebra k A] [IsReduced A]
    [CommRing B] [Algebra k B] [IsReduced B] : IsReduced (A ⊗[k] B) := by
  -- Extend scalars to the algebraic closure and apply the reduced tensor-product result
  -- there to finitely generated subalgebras, via `TauCeti.instIsReducedTensorProductOfIsAlgClosed`.
  apply IsReduced.tensorProduct_of_flat_of_forall_fg
  intro C hC
  have : Algebra.FiniteType k C := ⟨C.fg_top.mpr hC⟩
  have : IsReduced C := isReduced_of_injective C.val Subtype.val_injective
  let L := AlgebraicClosure k
  have : IsReduced ((L ⊗[k] C) ⊗[L] (L ⊗[k] A)) := inferInstance
  have : IsReduced ((L ⊗[k] C) ⊗[k] A) :=
    isReduced_of_injective
      (Algebra.TensorProduct.cancelBaseChange k L L (L ⊗[k] C) A).symm
      (Algebra.TensorProduct.cancelBaseChange k L L (L ⊗[k] C) A).symm.injective
  have : IsReduced (L ⊗[k] (C ⊗[k] A)) :=
    isReduced_of_injective (Algebra.TensorProduct.assoc k k L L C A).symm
      (Algebra.TensorProduct.assoc k k L L C A).symm.injective
  have : IsReduced (C ⊗[k] A) :=
    isReduced_of_injective
      (Algebra.TensorProduct.includeRight : C ⊗[k] A →ₐ[k] L ⊗[k] (C ⊗[k] A))
      (Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective)
  exact isReduced_of_injective (Algebra.TensorProduct.comm k A C)
    (Algebra.TensorProduct.comm k A C).injective

end PerfectField

/-- Geometric reducedness is preserved by arbitrary commutative base change `S ⊗[R] A`. -/
instance isGeometricallyReduced_tensorProduct_left {R S A : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing A] [Algebra R A] [Algebra.IsGeometricallyReduced R A] :
    Algebra.IsGeometricallyReduced S (S ⊗[R] A) := by
  refine ⟨fun q _ ↦ ?_⟩
  let p : Ideal R := q.comap (algebraMap R S)
  have : p.IsPrime := Ideal.comap_isPrime q (algebraMap R S)
  let L := AlgebraicClosure p.ResidueField
  let Ω := AlgebraicClosure q.ResidueField
  let _ : Algebra p.ResidueField Ω :=
    ((algebraMap q.ResidueField Ω).comp (Ideal.ResidueField.map p q (algebraMap R S) rfl)).toAlgebra
  let j : L →ₐ[p.ResidueField] Ω := IsAlgClosed.lift
  let _ : Algebra L Ω := j.toRingHom.toAlgebra
  have : IsScalarTower R L Ω := .of_algebraMap_eq fun r ↦ by
    simp [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply R p.ResidueField L,
      IsScalarTower.algebraMap_apply R S Ω, IsScalarTower.algebraMap_apply S q.ResidueField Ω]
  -- `L` is algebraically closed (hence perfect) and `L ⊗[R] A` is reduced by geometric reducedness.
  have : IsReduced (Ω ⊗[R] A) :=
    isReduced_of_injective (Algebra.TensorProduct.cancelBaseChange R L Ω Ω A).symm
      (Algebra.TensorProduct.cancelBaseChange R L Ω Ω A).symm.injective
  exact isReduced_of_injective (Algebra.TensorProduct.cancelBaseChange R S Ω Ω A)
    (Algebra.TensorProduct.cancelBaseChange R S Ω Ω A).injective

/-- Geometric reducedness over any commutative ring is preserved by localization. -/
theorem isGeometricallyReduced_of_isLocalization {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsGeometricallyReduced R A] (M : Submonoid A) (Q : Type*) [CommRing Q]
    [Algebra R Q] [Algebra A Q] [IsScalarTower R A Q] [IsLocalization M Q] :
    Algebra.IsGeometricallyReduced R Q := by
  refine ⟨fun p _ ↦ ?_⟩
  let L := AlgebraicClosure p.ResidueField
  have : IsReduced (A ⊗[R] L) :=
    isReduced_of_injective (Algebra.TensorProduct.comm R A L)
      (Algebra.TensorProduct.comm R A L).injective
  have : IsReduced (Q ⊗[R] L) := isReduced_tensorProduct_of_isLocalization M Q L
  exact isReduced_of_injective (Algebra.TensorProduct.comm R L Q)
    (Algebra.TensorProduct.comm R L Q).injective

section RightAlgebra

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-- Geometric reducedness is preserved by arbitrary commutative base change `A ⊗[R] S` with the
right `S`-algebra structure. -/
theorem isGeometricallyReduced_tensorProduct_right {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsGeometricallyReduced R A] (S : Type*) [CommRing S] [Algebra R S] :
    Algebra.IsGeometricallyReduced S (A ⊗[R] S) :=
  Algebra.IsGeometricallyReduced.of_algEquiv (Algebra.TensorProduct.commRight R S A)

/-- If `A` is a geometrically reduced `R`-algebra and `K` is any commutative `R`-algebra, then any
total quotient ring `Q` of `A ⊗[R] K` (viewed as a `K`-algebra via the right tensor factor) is
geometrically reduced over `K`. -/
theorem isGeometricallyReduced_of_isFractionRing_tensorProduct
    {R A K Q : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra.IsGeometricallyReduced R A]
    [CommRing K] [Algebra R K] [CommRing Q] [Algebra (A ⊗[R] K) Q] [Algebra K Q]
    [IsScalarTower K (A ⊗[R] K) Q] [IsFractionRing (A ⊗[R] K) Q] :
    Algebra.IsGeometricallyReduced K Q :=
  have := isGeometricallyReduced_tensorProduct_right (R := R) (A := A) K
  isGeometricallyReduced_of_isLocalization (nonZeroDivisors (A ⊗[R] K)) Q

/-- If `A` is a geometrically reduced `R`-algebra, then `FractionRing (A ⊗[R] K)` is geometrically
reduced over `K` for every commutative `R`-algebra `K`. -/
theorem isGeometricallyReduced_fractionRing_tensorProduct
    (R A K : Type*) [CommRing R] [CommRing A] [Algebra R A] [Algebra.IsGeometricallyReduced R A]
    [CommRing K] [Algebra R K] :
    Algebra.IsGeometricallyReduced K (FractionRing (A ⊗[R] K)) :=
  isGeometricallyReduced_of_isFractionRing_tensorProduct (R := R) (A := A)

end RightAlgebra

/-- If `k` has prime characteristic `p` and `A` contains an element `a` not in the image of `k`
with `a ^ p` in the image of `k`, then `A ⊗[k] A` is not reduced: `a ⊗ 1 - 1 ⊗ a` is a nonzero
nilpotent, as its `p`-th power is `a ^ p ⊗ 1 - 1 ⊗ a ^ p = 0`. -/
theorem not_isReduced_tensorProduct_of_pow_char_mem_range {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] (p : ℕ) [Fact p.Prime] [CharP k p] {a : A}
    (ha : a ∉ Set.range (algebraMap k A)) (hap : a ^ p ∈ Set.range (algebraMap k A)) :
    ¬ IsReduced (A ⊗[k] A) := by
  intro hred
  have hne := tmul_one_add_smul_one_tmul_ne_zero ha (-1)
  rw [neg_one_smul, ← sub_eq_add_neg] at hne
  have : Nontrivial (A ⊗[k] A) := ⟨⟨_, _, hne⟩⟩
  have : CharP (A ⊗[k] A) p := charP_of_injective_algebraMap' k p
  refine hne (hred.eq_zero _ ⟨p, ?_⟩)
  obtain ⟨c, hc⟩ := hap
  simp [sub_pow_char, Algebra.TensorProduct.tmul_pow, ← hc, Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul]

end TauCeti
