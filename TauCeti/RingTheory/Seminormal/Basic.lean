/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Nilpotent.Reduced

/-!
# Seminormal rings

A commutative ring `A` is *seminormal* when it is reduced and every pair `x`, `y` with
`x ^ 2 = y ^ 3` has the form `x = z ^ 3`, `y = z ^ 2`. The element `z` is then unique.

For a complete nonarchimedean field `K` over `ℚ_p`, a rigid-analytic space over `K` is seminormal
when its rings of functions on affinoid opens are seminormal. The functor `X ↦ X^◇` from seminormal
rigid-analytic spaces over `K` to diamonds over `Spd K` is fully faithful.

## Main definitions

* `TauCeti.IsSeminormalRing`: the class of seminormal commutative rings.

## Main results

* `TauCeti.isSeminormalRing_iff_existsUnique`: a commutative ring is seminormal exactly when every
  relation `x ^ 2 = y ^ 3` has a unique common root.
* An integrally closed domain is seminormal.
* `TauCeti.IsSeminormalRing.of_leftInverse`: a multiplicative retract of a seminormal ring is
  seminormal; `TauCeti.IsSeminormalRing.of_equiv` is the case of an isomorphism.
* `TauCeti.isSeminormalRing_prod_iff`, `TauCeti.isSeminormalRing_pi_iff`: a binary product, and a
  product over any index type, is seminormal exactly when all its factors are.
* `Subring.isSeminormalRing_of_forall_mem`: a subring of a seminormal ring is seminormal when it
  contains each element whose square and cube it contains.
* `RingHom.isSeminormalRing_eqLocus`: the equalizer of two ring maps from a seminormal
  ring to a reduced ring is seminormal.

## References

* [Stacks, Tag 0EUL](https://stacks.math.columbia.edu/tag/0EUL), with the roles of `x` and `y`
  exchanged.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory, II: Imperfect period rings*,
  Definition 1.4.1.
* P. Scholze and J. Weinstein, *Berkeley Lectures on p-adic Geometry*, Lecture 10.
-/

public section

namespace TauCeti

/-- A commutative ring is *seminormal* if it is reduced and every relation `x ^ 2 = y ^ 3` comes
from an element `z` with `x = z ^ 3` and `y = z ^ 2`. -/
class IsSeminormalRing (A : Type*) [CommRing A] : Prop extends IsReduced A where
  /-- Every relation `x ^ 2 = y ^ 3` comes from a common root. -/
  exists_eq_pow : ∀ x y : A, x ^ 2 = y ^ 3 → ∃ z : A, x = z ^ 3 ∧ y = z ^ 2

variable {A B : Type*} [CommRing A] [CommRing B]

/-- In a seminormal ring a relation `x ^ 2 = y ^ 3` has a unique common root. -/
theorem IsSeminormalRing.existsUnique_eq_pow [IsSeminormalRing A] {x y : A} (h : x ^ 2 = y ^ 3) :
    ∃! z : A, x = z ^ 3 ∧ y = z ^ 2 := by
  obtain ⟨z, hx, hy⟩ := IsSeminormalRing.exists_eq_pow x y h
  exact ⟨z, ⟨hx, hy⟩, fun w hw ↦
    eq_of_sq_eq_sq_of_pow_three_eq (hw.2.symm.trans hy) (hw.1.symm.trans hx)⟩

/-- A commutative ring is seminormal exactly when every relation `x ^ 2 = y ^ 3` has a unique
common root. In particular, reducedness need not be assumed separately. -/
theorem isSeminormalRing_iff_existsUnique :
    IsSeminormalRing A ↔ ∀ x y : A, x ^ 2 = y ^ 3 → ∃! z : A, x = z ^ 3 ∧ y = z ^ 2 := by
  refine ⟨fun _ _ _ h ↦ IsSeminormalRing.existsUnique_eq_pow h, fun h ↦ ?_⟩
  -- An element of square zero is a common root for `(0, 0)`, and so is `0`.
  have : IsReduced A := (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun a ha ↦
    (h 0 0 (by simp)).unique ⟨by rw [pow_succ, ha, zero_mul], ha.symm⟩ (by simp)
  exact ⟨fun x y hxy ↦ (h x y hxy).exists⟩

/-- An integrally closed domain is seminormal. -/
instance (priority := 100) [IsDomain A] [IsIntegrallyClosed A] : IsSeminormalRing A where
  exists_eq_pow x y h := by
    rcases eq_or_ne y 0 with rfl | hy
    · have hx : x = 0 := eq_zero_of_pow_eq_zero (n := 2) (by simpa using h)
      exact ⟨0, by simp [hx]⟩
    obtain ⟨z, rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1
      (⟨y, by rw [h, pow_succ]⟩ : y ^ 2 ∣ x ^ 2)
    have hz : z ^ 2 = y := mul_left_cancel₀ (pow_ne_zero 2 hy) (by linear_combination h)
    exact ⟨z, by linear_combination (-z) * hz, hz.symm⟩

/-- A multiplicative retract of a seminormal ring is seminormal: it is enough that `f` and `g`
preserve products and that `f` is a left inverse of `g`. -/
theorem IsSeminormalRing.of_leftInverse [IsSeminormalRing A] (f : A →* B) (g : B →ₙ* A)
    (hfg : Function.LeftInverse f g) : IsSeminormalRing B := by
  refine isSeminormalRing_iff_existsUnique.2 fun x y h ↦ ?_
  obtain ⟨z, hx, hy⟩ := IsSeminormalRing.exists_eq_pow (g x) (g y) (by
    simpa only [sq, pow_three, map_mul] using congrArg g h)
  refine ⟨f z, ⟨by rw [← map_pow, ← hx, hfg], by rw [← map_pow, ← hy, hfg]⟩, ?_⟩
  rintro w ⟨hw₃, hw₂⟩
  have hw : g w = z := eq_of_sq_eq_sq_of_pow_three_eq (by rw [← hy, hw₂, sq, sq, map_mul])
    (by rw [← hx, hw₃, pow_three, pow_three, map_mul, map_mul])
  rw [← hw, hfg]

/-- Seminormality is invariant under isomorphism; a ring isomorphism is a special case of `e`. -/
theorem IsSeminormalRing.of_equiv [IsSeminormalRing A] (e : A ≃* B) : IsSeminormalRing B :=
  .of_leftInverse (e : A →* B) (e.symm : B →ₙ* A) e.apply_symm_apply

/-- A binary product of seminormal rings is seminormal. -/
instance [IsSeminormalRing A] [IsSeminormalRing B] : IsSeminormalRing (A × B) where
  exists_eq_pow x y h := by
    obtain ⟨z, hz₁, hz₂⟩ := IsSeminormalRing.exists_eq_pow x.1 y.1 (congr_arg Prod.fst h)
    obtain ⟨w, hw₁, hw₂⟩ := IsSeminormalRing.exists_eq_pow x.2 y.2 (congr_arg Prod.snd h)
    exact ⟨(z, w), Prod.ext hz₁ hw₁, Prod.ext hz₂ hw₂⟩

/-- An arbitrary product of seminormal rings is seminormal. -/
instance {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)] [∀ i, IsSeminormalRing (R i)] :
    IsSeminormalRing (Π i, R i) where
  exists_eq_pow x y h := by
    choose z hx hy using fun i ↦
      IsSeminormalRing.exists_eq_pow (x i) (y i) (congr_fun h i)
    exact ⟨z, funext hx, funext hy⟩

/-- A binary product is seminormal exactly when both factors are. -/
@[simp]
theorem isSeminormalRing_prod_iff :
    IsSeminormalRing (A × B) ↔ IsSeminormalRing A ∧ IsSeminormalRing B :=
  ⟨fun _ ↦ ⟨.of_leftInverse (.fst A B) (MonoidHom.inl A B).toMulHom fun _ ↦ rfl,
    .of_leftInverse (.snd A B) (MonoidHom.inr A B).toMulHom fun _ ↦ rfl⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- A product over any index type is seminormal exactly when all factors are. -/
@[simp]
theorem isSeminormalRing_pi_iff {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)] :
    IsSeminormalRing (Π i, R i) ↔ ∀ i, IsSeminormalRing (R i) := by
  classical
  exact ⟨fun _ i ↦ .of_leftInverse (Pi.evalMonoidHom R i) (MonoidHom.mulSingle R i).toMulHom
    fun x ↦ Pi.mulSingle_eq_same i x, fun _ ↦ inferInstance⟩

end TauCeti

open TauCeti

/-- A subring of a seminormal ring is seminormal when it contains each element whose square and cube
it contains. -/
theorem Subring.isSeminormalRing_of_forall_mem {A : Type*} [CommRing A] [IsSeminormalRing A]
    {s : Subring A} (hs : ∀ z, z ^ 2 ∈ s → z ^ 3 ∈ s → z ∈ s) : IsSeminormalRing s where
  toIsReduced := isReduced_of_injective s.subtype s.subtype_injective
  exists_eq_pow x y h := by
    obtain ⟨z, hx, hy⟩ := IsSeminormalRing.exists_eq_pow (x : A) (y : A) (by
      simpa only [Subring.coe_pow] using congrArg Subtype.val h)
    have hz : z ∈ s := hs z (hy ▸ y.property) (hx ▸ x.property)
    exact ⟨⟨z, hz⟩, Subtype.ext (by simpa using hx), Subtype.ext (by simpa using hy)⟩

/-- The equalizer of two ring maps from a seminormal ring to a reduced ring is seminormal. -/
instance RingHom.isSeminormalRing_eqLocus {A B : Type*} [CommRing A] [Ring B]
    [IsSeminormalRing A] [IsReduced B] (f g : A →+* B) : IsSeminormalRing (f.eqLocus g) :=
  Subring.isSeminormalRing_of_forall_mem fun z h₂ h₃ ↦ eq_of_sq_eq_sq_of_pow_three_eq
    (by simpa using RingHom.mem_eqLocus.1 h₂) (by simpa using RingHom.mem_eqLocus.1 h₃)
