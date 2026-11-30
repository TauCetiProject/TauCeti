/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.Algebra.Module.Submodule.Essential
public import TauCeti.RingTheory.TwoSidedIdeal.Basic

/-!
# Essential two-sided ideals

A two-sided ideal is essential when it is an essential element (`TauCeti.IsEssential`) of the
lattice of two-sided ideals, so the lattice API of `TauCeti.Order.Essential` applies to it
directly. This file adds the results specific to two-sided ideals: invariance under pulling back
along ring equivalences, and bridges to essentiality of `I.asIdeal` and `I.asIdealOpposite` as
one-sided ideals.

## Main declarations

* `TwoSidedIdeal.isEssential_comap_iff`.
* `TwoSidedIdeal.isEssential_of_isEssential_asIdeal`,
  `TwoSidedIdeal.isEssential_of_isEssential_asIdealOpposite`,
  `TwoSidedIdeal.isEssential_iff_isEssential_asIdeal`.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*, §II.5.4.7.
* G. J. Murphy, *C*-Algebras and Operator Theory*, §3.1.
* T. Y. Lam, *Lectures on Modules and Rings*, §3D.
-/

public section

open TauCeti

namespace TwoSidedIdeal

/-- Pulling back along a ring equivalence preserves and reflects essentiality. -/
@[simp]
theorem isEssential_comap_iff {A B E : Type*} [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
    [EquivLike E A B] [NonUnitalRingHomClass E A B] (e : E) {I : TwoSidedIdeal B} :
    IsEssential (I.comap e) ↔ IsEssential I := by
  let e' : A ≃+* B := { EquivLike.toEquiv e with map_mul' := map_mul e, map_add' := map_add e }
  have hcomap : e'.mapTwoSidedIdeal.symm I = I.comap e :=
    ext fun _ => (mem_comap e').trans (mem_comap e).symm
  rw [← hcomap, OrderIso.isEssential_iff]

section Ring

variable {R : Type*} [Ring R]

/-- If `I.asIdeal` is essential as a left ideal, then `I` is essential as a two-sided ideal. -/
theorem isEssential_of_isEssential_asIdeal {I : TwoSidedIdeal R}
    (hI : IsEssential I.asIdeal) : IsEssential I :=
  isEssential_iff.mpr fun J hIJ =>
    orderIsoIsTwoSided.injective <| Subtype.ext <|
      isEssential_iff.mp hI J.asIdeal (by rw [← gc.u_inf, hIJ, bot_asIdeal])

/-- If `I.asIdealOpposite` is essential as a right ideal, then `I` is essential as a two-sided
ideal. -/
theorem isEssential_of_isEssential_asIdealOpposite {I : TwoSidedIdeal R}
    (hI : IsEssential I.asIdealOpposite) : IsEssential I := by
  refine isEssential_iff.mpr fun J hIJ => ?_
  have hinf : I.asIdealOpposite ⊓ J.asIdealOpposite = ⊥ := by
    ext x
    rw [Submodule.mem_inf, mem_asIdealOpposite, mem_asIdealOpposite, Submodule.mem_bot]
    refine ⟨fun hx => MulOpposite.unop_injective ?_, fun hx => by simp [hx]⟩
    exact (mem_bot _).mp (hIJ ▸ (⟨hx.left, hx.right⟩ : x.unop ∈ I ⊓ J))
  have hJ : J.asIdealOpposite = ⊥ := isEssential_iff.mp hI J.asIdealOpposite hinf
  ext x
  have hx : MulOpposite.op x ∈ J.asIdealOpposite ↔ MulOpposite.op x ∈ (⊥ : Ideal Rᵐᵒᵖ) :=
    SetLike.ext_iff.mp hJ (MulOpposite.op x)
  simpa [mem_asIdealOpposite, Submodule.mem_bot, mem_bot] using hx

end Ring

/-- In a commutative ring, a two-sided ideal is essential if and only if its underlying ideal is
essential as an `R`-submodule. -/
theorem isEssential_iff_isEssential_asIdeal {R : Type*} [CommRing R] {I : TwoSidedIdeal R} :
    IsEssential I ↔ IsEssential I.asIdeal :=
  ⟨fun hI => isEssential_iff.mpr fun K hIK => by
      have hK : Ideal.toTwoSided K = ⊥ := isEssential_iff.mp hI (Ideal.toTwoSided K) <|
        orderIsoIsTwoSided.injective <| Subtype.ext <| by
          simp [gc.u_inf, hIK]
      simpa using congrArg asIdeal hK,
   isEssential_of_isEssential_asIdeal⟩

end TwoSidedIdeal
