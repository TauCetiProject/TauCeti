/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Semiperfect
public import TauCeti.RingTheory.Jacobson.Semilocal
public import TauCeti.RingTheory.Jacobson.TNilpotent

/-!
# Left perfect rings

A ring `A` is **left perfect** (`TauCeti.IsLeftPerfectRing A`) when it is semilocal, that is when
`A ⧸ Ring.jacobson A` is a semisimple ring, and its Jacobson radical is left T-nilpotent: every
sequence `a₀, a₁, …` of elements of the radical has a vanishing product `a₀ ⋯ aₙ₋₁`
(`TauCeti.IsLeftTNilpotent`). By Bass's Theorem P these are exactly the rings over which every left
module has a projective cover. A ring `A` is *right perfect* when `Aᵐᵒᵖ` is left perfect.

A left perfect ring is the one-object case of a left perfect preadditive category: `A` is left
perfect exactly when `SingleObj Aᵐᵒᵖ` is (`TauCeti.isLeftPerfectCategory_singleObj_iff`). Some
properties of left perfect rings, for instance that semiprimary rings are left perfect
(`TauCeti.IsLeftPerfectRing.of_isSemiprimaryRing`), are deduced from the categorical statements in
`TauCeti.CategoryTheory.Preadditive.LeftPerfect`; semiperfectness and transfer along surjections
and to finite products are proved directly here.

Left T-nilpotence makes every element of the radical nilpotent, so idempotents lift modulo the
radical and a left perfect ring is semiperfect. Left perfectness passes to surjective images: the
radical of a surjective image of a semilocal ring is the image of the radical
(`RingHom.map_jacobson_of_surjective`), so a sequence in the radical of the image lifts to a
sequence in the radical of the source. A finite product of left perfect rings is semiperfect,
hence semilocal, and the components of a sequence in its radical lie in the radicals of the
factors, so T-nilpotence holds in each component and therefore in the product.

## Main definitions

* `TauCeti.IsLeftPerfectRing A`: `A` is semilocal and its Jacobson radical is left T-nilpotent.

## Main results

* `TauCeti.IsLeftPerfectRing.isSemiperfectRing`: a left perfect ring is semiperfect.
* `RingHom.isLeftPerfectRing_of_surjective`: a surjective image of a left perfect ring is left
  perfect.
* `TauCeti.IsLeftPerfectRing.pi`: a finite product of left perfect rings is left perfect.
* `RingEquiv.isLeftPerfectRing_iff`: left perfectness is invariant under ring isomorphism.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488, the definition of left T-nilpotence on p. 466 and
  Theorem P, (1) ⇔ (2).
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics 131,
  Springer, 2001, Definitions (23.13) and (23.18).
-/

public section

namespace TauCeti

/-- A ring is **left perfect** if it is semilocal and its Jacobson radical is left T-nilpotent:
every sequence `a₀, a₁, …` in the radical has a vanishing product `a₀ ⋯ aₙ₋₁`. -/
class IsLeftPerfectRing (A : Type*) [Ring A] : Prop extends IsSemilocalRing A where
  /-- The Jacobson radical of a left perfect ring is left T-nilpotent. -/
  isLeftTNilpotent : IsLeftTNilpotent (Ring.jacobson A : Set A)

variable {A B : Type*} [Ring A] [Ring B]

namespace IsLeftPerfectRing

/-- Every element of the Jacobson radical of a left perfect ring is nilpotent. -/
theorem isNilpotent_of_mem_jacobson [IsLeftPerfectRing A] {a : A} (ha : a ∈ Ring.jacobson A) :
    IsNilpotent a :=
  isLeftTNilpotent.isNilpotent ha

/-- **A left perfect ring is semiperfect**: its radical is nil, so idempotents lift modulo it. -/
instance isSemiperfectRing [IsLeftPerfectRing A] : IsSemiperfectRing A :=
  .of_forall_isNilpotent A fun _ ↦ isNilpotent_of_mem_jacobson

end IsLeftPerfectRing

/-- **A surjective image of a left perfect ring is left perfect.** -/
theorem _root_.RingHom.isLeftPerfectRing_of_surjective [IsLeftPerfectRing A] (f : A →+* B)
    (hf : Function.Surjective f) : IsLeftPerfectRing B where
  toIsSemilocalRing := f.isSemilocalRing_of_surjective hf
  isLeftTNilpotent := by
    rw [isLeftTNilpotent_iff]
    intro b hb
    -- Lift the sequence to the radical of `A` and use T-nilpotence there.
    choose a ha hab using fun i ↦
      (Ideal.mem_map_iff_of_surjective f hf).mp ((f.map_jacobson_of_surjective hf).ge (hb i))
    obtain ⟨n, hn⟩ := isLeftTNilpotent_iff.mp IsLeftPerfectRing.isLeftTNilpotent a ha
    refine ⟨n, ?_⟩
    have hb' : b = f ∘ a := funext fun i ↦ (hab i).symm
    rw [hb', ← List.map_map, ← map_list_prod, hn, map_zero]

open TwoSidedIdeal in
/-- A quotient of a left perfect ring by a two-sided ideal is left perfect. -/
instance _root_.TwoSidedIdeal.Quotient.isLeftPerfectRing [IsLeftPerfectRing A]
    (I : TwoSidedIdeal A) : IsLeftPerfectRing (A ⧸ I) :=
  (Quotient.mkRingHom I).isLeftPerfectRing_of_surjective (by
    rw [Quotient.coe_mkRingHom]
    exact TwoSidedIdeal.Quotient.mk_surjective I)

/-- **A finite product of left perfect rings is left perfect.** -/
instance IsLeftPerfectRing.pi {ι : Type*} [Finite ι] (L : ι → Type*) [∀ i, Ring (L i)]
    [∀ i, IsLeftPerfectRing (L i)] : IsLeftPerfectRing (∀ i, L i) where
  toIsSemilocalRing := inferInstance
  isLeftTNilpotent := by
    have := Fintype.ofFinite ι
    rw [isLeftTNilpotent_iff]
    intro a ha
    have hmem (i : ι) (k : ℕ) : a k i ∈ Ring.jacobson (L i) := by
      rw [← (Pi.evalRingHom L i).map_jacobson_of_surjective (Function.surjective_eval i)]
      exact Ideal.mem_map_of_mem _ (ha k)
    choose N hN using fun i ↦
      isLeftTNilpotent_iff.mp IsLeftPerfectRing.isLeftTNilpotent (fun k ↦ a k i) (hmem i)
    refine ⟨Finset.univ.sup N, funext fun i ↦ ?_⟩
    rw [Pi.list_prod_apply, List.map_map, Pi.zero_apply]
    exact prod_range_eq_zero_of_le (Finset.le_sup (f := N) (Finset.mem_univ i)) (hN i)

/-- Left perfectness transfers along a ring isomorphism. -/
theorem _root_.RingEquiv.isLeftPerfectRing [IsLeftPerfectRing A] (e : A ≃+* B) :
    IsLeftPerfectRing B :=
  e.toRingHom.isLeftPerfectRing_of_surjective e.surjective

/-- Left perfectness is invariant under ring isomorphism. -/
theorem _root_.RingEquiv.isLeftPerfectRing_iff (e : A ≃+* B) :
    IsLeftPerfectRing A ↔ IsLeftPerfectRing B :=
  ⟨fun _ ↦ e.isLeftPerfectRing, fun _ ↦ e.symm.isLeftPerfectRing⟩

end TauCeti
