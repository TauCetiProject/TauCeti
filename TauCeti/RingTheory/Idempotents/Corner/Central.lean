/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CentralIdempotent
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
public import Mathlib.Algebra.Central.Basic

/-!
# Corners of central idempotents

Let `e` be a central idempotent of a ring `A`. The corner `eAe` is the two-sided ideal `eA`, and
compression `x ↦ e x` is a surjective ring map `A → eAe`. An element `z` of the corner commutes
with every element of the corner exactly when it commutes with every element of `A`: an `x ∈ A`
acts on `z` through its compression `e x`. Hence the centre of `eAe` is the compression of the
centre of `A`, and a central algebra stays central on passing to the corner of a central
idempotent. This computes the centre of a block of an algebra from the centre of the algebra,
as for the fixed-content blocks `R(ν)` of quiver Hecke algebras.

As an application, let `b` be a primitive idempotent of the centre of an `R`-algebra `A`. Then
the corner `bAb` has no central idempotents besides `0` and `1`. A central idempotent `z` of `bA`
is a central idempotent of `A` with `b z = z b = z`; primitivity of `b` in the centre leaves only
`z = 0` and `z = b`.

## Main results

* `IsIdempotentElem.val_mem_center_iff`: an element of the corner of a central idempotent is
  central in the corner exactly when it is central in the ambient ring.
* `IsIdempotentElem.map_compressAlgHom_center`: the centre of the corner of a central idempotent
  is the compression of the centre.
* `IsIdempotentElem.isCentral_corner`: the corner of a central idempotent of a central algebra is
  a central algebra.
* `TauCeti.IsPrimitiveIdempotent.centralIdempotents_corner_subset`: the corner of an idempotent
  primitive in the centre has no central idempotents besides `0` and `1`.
-/

public section

namespace IsIdempotentElem

section NonUnitalSemiring

variable {A : Type*} [NonUnitalSemiring A] {e : A} (he : IsIdempotentElem e)

/-- **The centre of a central idempotent corner.** An element `z` of the corner `eAe` of a
central idempotent `e` is central in `A` if and only if it is central in `eAe`: every `x ∈ A`
commutes with `z` as its compression `e x` does. -/
theorem val_mem_center_iff (hc : IsMulCentral e) {z : he.Corner} :
    z.val ∈ Set.center A ↔ z ∈ Set.center he.Corner := by
  simp only [Semigroup.mem_center_iff]
  refine ⟨fun h y ↦ Subtype.ext (h y.val), fun h x ↦ ?_⟩
  have hz := congrArg Subtype.val (h (he.compress x))
  rw [Corner.val_mul, Corner.val_mul, he.val_compress_of_commute (hc.comm x)] at hz
  calc x * z.val = e * x * z.val := by rw [(hc.comm x).eq, mul_assoc, he.mul_corner_val]
    _ = z.val * (e * x) := hz
    _ = z.val * x := by rw [← mul_assoc, he.corner_val_mul]

end NonUnitalSemiring

section Algebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {e : A}
  (he : IsIdempotentElem e)

/-- The centre of the corner `eAe` of a central idempotent `e` is the image of the centre of `A`
under compression `x ↦ e x`. -/
theorem map_compressAlgHom_center (hc : IsMulCentral e) :
    (Subalgebra.center R A).map (he.compressAlgHom R hc) = Subalgebra.center R he.Corner := by
  refine le_antisymm (Subalgebra.map_center_le_center (he.compressAlgHom_surjective R hc))
    fun z hz ↦ ⟨z.val, ?_, he.compressAlgHom_val R hc z⟩
  exact (he.val_mem_center_iff hc).2 hz

/-- **The corner of a central idempotent of a central algebra is central.** If the centre of `A`
consists of the scalars `R`, so does the centre of `eAe` for a central idempotent `e`. -/
theorem isCentral_corner (hc : IsMulCentral e) [Algebra.IsCentral R A] :
    Algebra.IsCentral R he.Corner where
  out := by
    rw [← he.map_compressAlgHom_center hc, Algebra.IsCentral.center_eq_bot, Algebra.map_bot]

end Algebra

end IsIdempotentElem

namespace TauCeti

namespace IsPrimitiveIdempotent

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {b : Subalgebra.center R A}

/-- **The corner of an idempotent primitive in the centre has no nontrivial central
idempotents.** If `b` is a primitive idempotent of the centre of `A`, a central idempotent `z` of
the corner `bA` is a central idempotent of `A` with `b z = z`, so `z` is `0` or `b`. The
idempotence of `b` in `A`, which indexes the corner, is the argument `he`. -/
theorem centralIdempotents_corner_subset (hb : IsPrimitiveIdempotent b)
    (he : IsIdempotentElem (b : A)) : centralIdempotents he.Corner ⊆ {0, 1} := by
  intro z hz
  have hc : IsMulCentral (b : A) := Set.mem_center_iff.mp b.property
  have hbz : (b : A) * z.val = z.val := he.mul_corner_val z
  have hzb : z.val * (b : A) = z.val := he.corner_val_mul z
  -- A central element of the corner of the central idempotent `b` is central in `A`.
  let f : Subalgebra.center R A :=
    ⟨z.val, (he.val_mem_center_iff hc).2 (mem_centralIdempotents.1 hz).2⟩
  have hzz : z.val * z.val = z.val :=
    congrArg Subtype.val (isIdempotentElem_of_mem_centralIdempotents hz).eq
  -- The unit of the corner is `b`, so `f = b` in the centre gives `z = 1` in the corner.
  rcases hb.eq_zero_or_eq (f := f) (Subtype.ext hzz) (Subtype.ext hbz) (Subtype.ext hzb) with h | h
  · refine Or.inl (Subtype.ext ?_)
    rw [IsIdempotentElem.Corner.val_zero]
    simpa [f] using congrArg Subtype.val h
  · refine Or.inr (Subtype.ext ?_)
    rw [IsIdempotentElem.Corner.val_one]
    simpa [f] using congrArg Subtype.val h

end IsPrimitiveIdempotent

end TauCeti
