/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Seminormal.Basic
import TauCeti.RingTheory.Nilpotent.Reduced

/-!
# The seminormal closure of a subring

The *seminormal closure* of a subring `s` of a ring `R` is the smallest subring of `R` that contains
`s` and contains each `z : R` whose square and cube it contains. In a seminormal ring `R` it is a
seminormal ring.

## Main definitions

* `Subring.seminormalClosure`: the seminormal closure, as a closure operator on subrings.

## Main results

* `Subring.isClosed_seminormalClosure_iff`: a subring is closed exactly when it contains each
  element whose square and cube it contains.
* `Subring.isSeminormalRing_seminormalClosure`: the seminormal closure of a subring of a seminormal
  ring is seminormal.
* `Subring.seminormalClosure_hom_ext`: two ring homomorphisms from the seminormal closure of `s` to
  a reduced ring are equal when they agree on `s`.
* `RingHom.isClosed_seminormalClosure_range`: the range of an injective ring homomorphism from a
  seminormal ring to a reduced commutative ring is closed.

## References

* R. G. Swan, *On seminormality*, J. Algebra 67 (1980), 210–229.
-/

public section

open TauCeti

namespace Subring

variable {R S : Type*} [Ring R] [Ring S]

/-- The seminormal closure of a subring `s`: the smallest subring that contains `s` and contains
each element whose square and cube it contains. -/
def seminormalClosure : ClosureOperator (Subring R) :=
  .ofCompletePred (fun t ↦ ∀ z, z ^ 2 ∈ t → z ^ 3 ∈ t → z ∈ t) fun _ h z h₂ h₃ ↦
    mem_sInf.2 fun t ht ↦ h t ht z (mem_sInf.1 h₂ t ht) (mem_sInf.1 h₃ t ht)

/-- A subring is closed under `Subring.seminormalClosure` exactly when it contains each element
whose square and cube it contains. -/
theorem isClosed_seminormalClosure_iff {t : Subring R} :
    seminormalClosure.IsClosed t ↔ ∀ z, z ^ 2 ∈ t → z ^ 3 ∈ t → z ∈ t :=
  .rfl

/-- The preimage of a closed subring is closed. -/
theorem isClosed_seminormalClosure_comap {t : Subring S} (ht : seminormalClosure.IsClosed t)
    (f : R →+* S) : seminormalClosure.IsClosed (t.comap f) :=
  isClosed_seminormalClosure_iff.2 fun z h₂ h₃ ↦ mem_comap.2 <|
    isClosed_seminormalClosure_iff.1 ht _ (by simpa using h₂) (by simpa using h₃)

/-- The seminormal closure of a subring of a seminormal ring is seminormal. -/
instance isSeminormalRing_seminormalClosure {A : Type*} [CommRing A] [IsSeminormalRing A]
    (s : Subring A) : IsSeminormalRing (seminormalClosure s) :=
  isSeminormalRing_of_forall_mem <|
    isClosed_seminormalClosure_iff.1 (seminormalClosure.isClosed_closure s)

/-- Two ring homomorphisms from the seminormal closure of `s` to a reduced ring are equal when they
agree on `s`. -/
theorem seminormalClosure_hom_ext [IsReduced S] {s : Subring R}
    {f g : seminormalClosure s →+* S}
    (h : f.comp (inclusion (seminormalClosure.le_closure s)) =
      g.comp (inclusion (seminormalClosure.le_closure s))) : f = g := by
  have key : seminormalClosure s ≤ (f.eqLocus g).map (seminormalClosure s).subtype := by
    refine ClosureOperator.closure_min (fun x hx ↦ ?_)
      (isClosed_seminormalClosure_iff.2 fun z h₂ h₃ ↦ ?_)
    · exact ⟨⟨x, seminormalClosure.le_closure s hx⟩, RingHom.congr_fun h ⟨x, hx⟩, rfl⟩
    · obtain ⟨a, ha, ha'⟩ := h₂
      obtain ⟨b, hb, hb'⟩ := h₃
      have hz : z ∈ seminormalClosure s :=
        isClosed_seminormalClosure_iff.1 (seminormalClosure.isClosed_closure s) z
          (ha' ▸ a.property) (hb' ▸ b.property)
      obtain rfl : a = ⟨z, hz⟩ ^ 2 := Subtype.ext (by simpa using ha')
      obtain rfl : b = ⟨z, hz⟩ ^ 3 := Subtype.ext (by simpa using hb')
      refine ⟨⟨z, hz⟩, eq_of_sq_eq_sq_of_pow_three_eq ?_ ?_, rfl⟩
      · simpa only [map_pow] using RingHom.mem_eqLocus.1 ha
      · simpa only [map_pow] using RingHom.mem_eqLocus.1 hb
  ext x
  obtain ⟨y, hy, hyx⟩ := key x.property
  obtain rfl : y = x := Subtype.ext hyx
  exact hy

end Subring

/-- The range of an injective ring homomorphism from a seminormal ring to a reduced commutative ring
is closed under `Subring.seminormalClosure`. -/
theorem RingHom.isClosed_seminormalClosure_range {A B : Type*} [CommRing A] [CommRing B]
    [IsSeminormalRing A] [IsReduced B] {f : A →+* B} (hf : Function.Injective f) :
    Subring.seminormalClosure.IsClosed f.range := by
  refine Subring.isClosed_seminormalClosure_iff.2 ?_
  rintro z ⟨y, hy⟩ ⟨x, hx⟩
  obtain ⟨w, rfl, rfl⟩ := IsSeminormalRing.exists_eq_pow x y <| hf <| by
    rw [map_pow, map_pow, hx, hy, ← pow_mul, ← pow_mul]
  exact ⟨w, eq_of_sq_eq_sq_of_pow_three_eq (by rw [← map_pow, hy]) (by rw [← map_pow, hx])⟩
