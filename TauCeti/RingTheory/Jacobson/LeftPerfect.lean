/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Jacobson.Semilocal
public import TauCeti.RingTheory.Jacobson.TNilpotent

/-!
# Left perfect rings

A ring `A` is **left perfect** (in the sense of Bass) when it is semilocal, that is
`A ⧸ Ring.jacobson A` is semisimple, and its Jacobson radical is left T-nilpotent: every sequence
`a₀, a₁, …` of radical elements has a vanishing product `a₀ * a₁ * ⋯ * aₙ₋₁`. These are the rings
over which every left module has a projective cover, and over which flat left modules are
projective (Bass's Theorem P). This is unrelated to Mathlib's `PerfectRing R p`, which concerns
bijectivity of Frobenius in characteristic `p`.

Left T-nilpotence makes every element of the radical nilpotent, so idempotents lift modulo the
radical and a left perfect ring is semiperfect. A semiprimary ring, whose radical is nilpotent, is
left perfect (and, by the left-right symmetry of semiprimarity, also right perfect); in particular
left Artinian rings are left perfect. Left perfectness passes to surjective images: the radical of
the image is the image of the radical, because the image of a semilocal ring modulo the image of
its radical is semisimple.

## Main definitions

* `TauCeti.IsLeftPerfectRing A`: `A` is semilocal and `Ring.jacobson A` is left T-nilpotent.

## Main results

* `TauCeti.IsLeftPerfectRing.isSemiperfectRing`: a left perfect ring is semiperfect.
* `TauCeti.IsLeftPerfectRing.of_isSemiprimaryRing`: a semiprimary ring is left perfect.
* `RingHom.isLeftPerfectRing_of_surjective`: a surjective image of a left perfect ring is left
  perfect.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., GTM 131, Springer (2001), §23.
* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., GTM 13, Springer
  (1992), §28.
-/

public section

namespace TauCeti

universe u v

/-- A ring is **left perfect** if it is semilocal and its Jacobson radical is left T-nilpotent:
every sequence of elements of `Ring.jacobson A` has a vanishing initial product. -/
@[mk_iff]
class IsLeftPerfectRing (A : Type u) [Ring A] : Prop extends IsSemilocalRing A where
  /-- The Jacobson radical of a left perfect ring is left T-nilpotent. -/
  isLeftTNilpotent_jacobson : IsLeftTNilpotent (Ring.jacobson A : Set A)

variable {A : Type u} {B : Type v} [Ring A] [Ring B]

namespace IsLeftPerfectRing

/-- Every element of the Jacobson radical of a left perfect ring is nilpotent. -/
theorem isNilpotent_of_mem_jacobson [IsLeftPerfectRing A] {a : A} (ha : a ∈ Ring.jacobson A) :
    IsNilpotent a :=
  isLeftTNilpotent_jacobson.isNilpotent ha

/-- **A left perfect ring is semiperfect**: its radical is nil, so idempotents lift modulo it. -/
instance isSemiperfectRing [IsLeftPerfectRing A] : IsSemiperfectRing A :=
  .of_forall_isNilpotent fun _ ↦ isNilpotent_of_mem_jacobson

/-- **A semiprimary ring is left perfect**: a nilpotent radical is left T-nilpotent. In particular
left Artinian rings are left perfect. -/
instance of_isSemiprimaryRing [IsSemiprimaryRing A] : IsLeftPerfectRing A where
  isLeftTNilpotent_jacobson := .of_isNilpotent IsSemiprimaryRing.isNilpotent

end IsLeftPerfectRing

/-- **A surjective image of a left perfect ring is left perfect.** -/
theorem _root_.RingHom.isLeftPerfectRing_of_surjective [IsLeftPerfectRing A] (f : A →+* B)
    (hf : Function.Surjective f) : IsLeftPerfectRing B where
  toIsSemilocalRing := f.isSemilocalRing_of_surjective hf
  isLeftTNilpotent_jacobson := by
    rw [isLeftTNilpotent_iff]
    intro b hb
    -- Lift the sequence to the radical of `A` and use T-nilpotence there.
    choose a ha hab using fun i ↦
      (Ideal.mem_map_iff_of_surjective f hf).mp ((f.map_jacobson_of_surjective hf).ge (hb i))
    obtain ⟨n, hn⟩ := isLeftTNilpotent_iff.mp IsLeftPerfectRing.isLeftTNilpotent_jacobson a ha
    refine ⟨n, ?_⟩
    have hb' : b = f ∘ a := funext fun i ↦ (hab i).symm
    rw [hb', ← List.map_map, ← map_list_prod, hn, map_zero]

/-- Left perfectness transfers along a ring isomorphism. -/
theorem _root_.RingEquiv.isLeftPerfectRing [IsLeftPerfectRing A] (e : A ≃+* B) :
    IsLeftPerfectRing B :=
  e.toRingHom.isLeftPerfectRing_of_surjective e.surjective

/-- Left perfectness is invariant under ring isomorphism. -/
theorem _root_.RingEquiv.isLeftPerfectRing_iff (e : A ≃+* B) :
    IsLeftPerfectRing A ↔ IsLeftPerfectRing B :=
  ⟨fun _ ↦ e.isLeftPerfectRing, fun _ ↦ e.symm.isLeftPerfectRing⟩

end TauCeti
