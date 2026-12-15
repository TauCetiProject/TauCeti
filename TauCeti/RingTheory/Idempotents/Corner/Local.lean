/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Hom
public import TauCeti.RingTheory.Idempotents.Corner.Jacobson
public import TauCeti.RingTheory.Jacobson.Basic
public import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Local corners

The corner `eAe` of an idempotent `e` is the opposite of the endomorphism ring of the left ideal
`Ae` (`IsIdempotentElem.endSpanSingletonRingEquiv`), so it is local exactly when that endomorphism
ring is. For a primitive idempotent of an Artinian ring, `Ae` is indecomposable of finite length,
and its endomorphism ring is local by Fitting's lemma. More generally, an idempotent whose image
modulo the Jacobson radical is primitive has a local corner when the radical quotient is
semisimple: the radical quotient of `eAe` is the corner of that image
(`IsIdempotentElem.cornerQuotientJacobsonEquiv`), and a ring is local when its radical quotient is,
since units lift modulo the radical (`TauCeti.Ring.isLocalHom_mk_jacobson`).

## Main results

* `IsIdempotentElem.exists_mul_mul_mul_eq_or`: for an idempotent `e` with local corner and
  every `w`, one of `e * w * e` and `e * (1 - w) * e` has a left inverse against `e`.
* `IsIdempotentElem.isLocalRing_corner_of_isLocalRing_end` and
  `IsIdempotentElem.isLocalRing_end_of_isLocalRing_corner`: the corner `eAe` is local exactly when
  the endomorphism ring of `Ae` is.
* `IsIdempotentElem.isLocalRing_corner_pi_single`: an idempotent of a factor with local corner
  gives, extended by zero, an idempotent of the product with local corner.
* `TauCeti.IsPrimitiveIdempotent.isLocalRing_corner`: a primitive idempotent of an Artinian ring
  has a local corner.
* `IsIdempotentElem.isLocalRing_corner_of_isPrimitiveIdempotent_mk`: an idempotent that is
  primitive modulo the Jacobson radical has a local corner, when the radical quotient is
  semisimple.
* `TauCeti.IsPrimitiveIdempotent.exists_mul_mul_eq_or`: for a primitive idempotent `e` of a
  commutative Artinian ring and every `w`, one of `w e` and `(1 - w) e` is invertible in `eA`.
* `IsIdempotentElem.exists_mem_of_mem_iSup` (Rosenberg's lemma): an idempotent with local corner
  that lies in a sum of two-sided ideals lies in one of them; for a primitive idempotent of an
  Artinian ring, such as a finite-dimensional algebra, this is
  `TauCeti.IsPrimitiveIdempotent.exists_mem_of_mem_iSup`.

## References

* Peter Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press
  (2016), Lemma 11.6.8(2), for Rosenberg's lemma.
-/

public section

namespace IsIdempotentElem

variable {R : Type*} [Ring R] {e : R}

/-- **An idempotent with local corner sees a unit in `w` or in `1 - w`.** If the corner `eRe` is a
local ring, then for every `w` one of the compressions `e w e` and `e (1 - w) e` has a left inverse
against `e`. -/
theorem exists_mul_mul_mul_eq_or (he : IsIdempotentElem e) [IsLocalRing he.Corner] (w : R) :
    (∃ v, v * (e * w * e) = e) ∨ ∃ v, v * (e * (1 - w) * e) = e := by
  have hsum : he.compress w + he.compress (1 - w) = 1 := by
    rw [← compress_add, add_sub_cancel, compress_one]
  refine (IsLocalRing.isUnit_or_isUnit_of_add_one hsum).imp ?_ ?_ <;>
  · intro hu
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    refine ⟨v.val, ?_⟩
    simpa only [Corner.val_mul, val_compress, Corner.val_one] using congrArg Subtype.val hv

end IsIdempotentElem

namespace IsIdempotentElem

variable {A : Type*} [Ring A] {e : A}

/-- The corner `eAe` is local when the endomorphism ring of the left ideal `Ae` is. -/
theorem isLocalRing_corner_of_isLocalRing_end (he : IsIdempotentElem e)
    [IsLocalRing (Module.End A (Ideal.span {e} : Ideal A))] : IsLocalRing he.Corner :=
  have : Nontrivial he.Corner := he.endSpanSingletonRingEquiv.injective.nontrivial
  IsLocalRing.of_surjective' he.endSpanSingletonRingEquiv.toRingHom
    he.endSpanSingletonRingEquiv.surjective

/-- The endomorphism ring of the left ideal `Ae` is local when the corner `eAe` is. -/
theorem isLocalRing_end_of_isLocalRing_corner (he : IsIdempotentElem e) [IsLocalRing he.Corner] :
    IsLocalRing (Module.End A (Ideal.span {e} : Ideal A)) :=
  have := he.endSpanSingletonRingEquiv.symm.isLocalRing
  (RingEquiv.opOp (Module.End A (Ideal.span {e} : Ideal A))).symm.isLocalRing

/-- **A local corner of a factor is a local corner of the product**: if `x` is an idempotent of
the factor `L i` with local corner `x (L i) x`, then the idempotent `Pi.single i x` of the product
`∀ j, L j` has a local corner too, isomorphic to that of `x`. -/
theorem isLocalRing_corner_pi_single {ι : Type*} [DecidableEq ι] {L : ι → Type*}
    [∀ i, Ring (L i)] {i : ι} {x : L i} (hx : IsIdempotentElem x)
    (hs : IsIdempotentElem (Pi.single i x : ∀ j, L j)) [IsLocalRing hx.Corner] :
    IsLocalRing hs.Corner := by
  -- The corner of `x` is nontrivial, so `x ≠ 0` and the corner of `Pi.single i x` is nontrivial.
  have hx0 : x ≠ 0 := fun h ↦ one_ne_zero (α := hx.Corner) (Subtype.ext h)
  have := Corner.nontrivial hs (Pi.single_eq_zero_iff.not.mpr hx0)
  -- Extending by zero maps the corner of `x` onto the corner of `Pi.single i x`.
  let φ : hx.Corner →+* hs.Corner :=
    { toFun c := ⟨Pi.single i c.val, (Subsemigroup.mem_corner_iff hs).2
        ⟨by rw [← Pi.single_mul, hx.mul_corner_val], by rw [← Pi.single_mul, hx.corner_val_mul]⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' a b := Subtype.ext (Pi.single_mul i a.val b.val)
      map_zero' := Subtype.ext (by simp)
      map_add' a b := Subtype.ext (Pi.single_add i a.val b.val) }
  have hφ (c : hx.Corner) : (φ c).val = Pi.single i c.val := (rfl)
  refine IsLocalRing.of_surjective' φ fun y ↦ ?_
  have hy (j : ι) : Pi.single i x j * y.val j = y.val j := congrFun (hs.mul_corner_val y) j
  have hy' : y.val i * x = y.val i := by simpa using congrFun (hs.corner_val_mul y) i
  refine ⟨⟨y.val i, (Subsemigroup.mem_corner_iff hx).2 ⟨by simpa using hy i, hy'⟩⟩,
    Subtype.ext (funext fun j ↦ ?_)⟩
  refine (congrFun (hφ _) j).trans ?_
  -- Away from `i`, the components of `y` vanish.
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj, ← hy j, Pi.single_eq_of_ne hj, zero_mul]

end IsIdempotentElem

namespace TauCeti

variable {A : Type*} [Ring A] {e : A}

/-- **A primitive idempotent of an Artinian ring has a local corner**, by Fitting's lemma for the
left ideal `Ae`, which has finite length. -/
theorem IsPrimitiveIdempotent.isLocalRing_corner [IsArtinianRing A] (he : IsPrimitiveIdempotent e) :
    IsLocalRing he.isIdempotentElem.Corner := by
  have hfin : IsFiniteLength A (Ideal.span {e} : Ideal A) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have := (isPrimitiveIdempotent_iff_isLocalRing_end he.isIdempotentElem hfin).1 he
  exact he.isIdempotentElem.isLocalRing_corner_of_isLocalRing_end

/-- **The corner of a primitive idempotent of a commutative Artinian ring is local**, read in
`A`: for every `w`, one of `w e` and `(1 - w) e` is invertible in `eA`, that is, there is a `z`
with `w z e = e`, or one with `(1 - w) z e = e`. -/
theorem IsPrimitiveIdempotent.exists_mul_mul_eq_or {A : Type*} [CommRing A] [IsArtinianRing A]
    {e : A} (he : IsPrimitiveIdempotent e) (w : A) :
    (∃ z, w * z * e = e) ∨ ∃ z, (1 - w) * z * e = e := by
  have := he.isLocalRing_corner
  have hi := he.isIdempotentElem
  have hsum : hi.compress w + hi.compress (1 - w) = 1 := by
    rw [← IsIdempotentElem.compress_add, add_sub_cancel, IsIdempotentElem.compress_one]
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one hsum).imp
    (hi.exists_mul_mul_eq_of_isUnit_compress (Commute.all _ _))
    (hi.exists_mul_mul_eq_of_isUnit_compress (Commute.all _ _))

end TauCeti

namespace IsIdempotentElem

open TauCeti

variable {A : Type*} [Ring A] {e : A}

/-- **An idempotent that is primitive modulo the Jacobson radical has a local corner**, when the
radical quotient is semisimple. -/
theorem isLocalRing_corner_of_isPrimitiveIdempotent_mk [IsSemisimpleRing (A ⧸ Ring.jacobson A)]
    (he : IsIdempotentElem e)
    (hp : IsPrimitiveIdempotent (Ideal.Quotient.mk (Ring.jacobson A) e)) :
    IsLocalRing he.Corner := by
  have : IsLocalRing (he.map (Ideal.Quotient.mk (Ring.jacobson A))).Corner := hp.isLocalRing_corner
  have : Nontrivial (he.Corner ⧸ Ring.jacobson he.Corner) :=
    he.cornerQuotientJacobsonEquiv.symm.injective.nontrivial
  have : IsLocalRing (he.Corner ⧸ Ring.jacobson he.Corner) := IsLocalRing.of_surjective'
    he.cornerQuotientJacobsonEquiv.symm.toRingHom he.cornerQuotientJacobsonEquiv.symm.surjective
  exact (Ideal.Quotient.mk (Ring.jacobson he.Corner)).domain_isLocalRing

variable (he : IsIdempotentElem e)

/-- **Rosenberg's lemma** (Webb, Lemma 11.6.8(2)). An idempotent with local corner ring
`eAe` that lies in a sum of two-sided ideals lies in one of them. The ideals must be two-sided: in
`Matrix (Fin 2) (Fin 2) k` the idempotent `E₁₁` lies in the sum of the left ideals of matrices with
rows in `k (1, 1)` and in `k (0, 1)`, but in neither. -/
theorem exists_mem_of_mem_iSup [IsLocalRing he.Corner] {ι : Type*} (J : ι → Ideal A)
    [∀ i, (J i).IsTwoSided] (h : e ∈ ⨆ i, J i) : ∃ i, e ∈ J i := by
  by_contra! hJ
  -- The compression of an element of `J i` lies in `e (J i) e`, a left ideal of `eAe` without `1`,
  -- so it is a nonunit; as nonunits of the local ring `eAe` are closed under addition, so is the
  -- compression of every element of the sum, but `e` compresses to the unit of `eAe`.
  have hmem (i : ι) {x : A} (hx : x ∈ J i) : he.compress x ∈ nonunits he.Corner := fun hu ↦ by
    have hx' : he.compress x ∈ he.cornerIdeal (J i) := by
      rw [mem_cornerIdeal, val_compress]
      exact (J i).mul_mem_right e ((J i).mul_mem_left e hx)
    have h1 :=
      (he.cornerIdeal (J i)).eq_top_iff_one.1 ((he.cornerIdeal (J i)).eq_top_of_isUnit_mem hx' hu)
    rw [mem_cornerIdeal, Corner.val_one] at h1
    exact hJ i h1
  have hsum : he.compress e ∈ nonunits he.Corner :=
    Submodule.iSup_induction J (motive := fun x ↦ he.compress x ∈ nonunits he.Corner) h hmem
      (by simp [compress_zero])
      fun x y hx hy ↦ by simpa [compress_add] using IsLocalRing.nonunits_add hx hy
  have he1 : he.compress e = 1 := by simpa only [Corner.val_one] using he.compress_val 1
  exact hsum (he1 ▸ isUnit_one)

end IsIdempotentElem

namespace TauCeti

variable {A : Type*} [Ring A] {e : A}

/-- **Rosenberg's lemma for Artinian rings** (Webb, Lemma 11.6.8(2)). A primitive idempotent of an
Artinian ring, for instance of a finite-dimensional algebra, that lies in a sum of two-sided ideals
lies in one of them. -/
theorem IsPrimitiveIdempotent.exists_mem_of_mem_iSup [IsArtinianRing A]
    (he : IsPrimitiveIdempotent e) {ι : Type*} (J : ι → Ideal A) [∀ i, (J i).IsTwoSided]
    (h : e ∈ ⨆ i, J i) : ∃ i, e ∈ J i :=
  have := he.isLocalRing_corner
  he.isIdempotentElem.exists_mem_of_mem_iSup J h

end TauCeti
