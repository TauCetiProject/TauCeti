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

* `Subring.mem_seminormalClosure_iff`: an element is in the seminormal closure of `s` exactly when
  it is in each subring that contains `s` and contains each element whose square and cube it
  contains.
* `Subring.isClosed_seminormalClosure_iff`: a subring is closed exactly when it contains each
  element whose square and cube it contains.
* `Subring.isSeminormalRing_seminormalClosure`: the seminormal closure of a subring of a seminormal
  ring is seminormal.
* `Subring.seminormalClosure_hom_ext`: two ring homomorphisms from the seminormal closure of `s` to
  a reduced ring are equal when they agree on `s`.
* `RingHom.isClosed_seminormalClosure_range`: the range of an injective ring homomorphism from a
  seminormal commutative ring to a reduced ring is closed.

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

/-- An element is in the seminormal closure of `s` exactly when it is in each subring that contains
`s` and contains each element whose square and cube it contains. -/
theorem mem_seminormalClosure_iff {s : Subring R} {x : R} :
    x ∈ seminormalClosure s ↔
      ∀ t : Subring R, s ≤ t → (∀ z, z ^ 2 ∈ t → z ^ 3 ∈ t → z ∈ t) → x ∈ t :=
  ⟨fun hx _ hs ht ↦ ClosureOperator.closure_min hs (isClosed_seminormalClosure_iff.2 ht) hx,
    fun h ↦ h _ (seminormalClosure.le_closure s)
      (isClosed_seminormalClosure_iff.1 (seminormalClosure.isClosed_closure s))⟩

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
  have hmem (y : seminormalClosure s) :
      (y : R) ∈ (f.eqLocus g).map (seminormalClosure s).subtype ↔ f y = g y :=
    SetLike.ext_iff.1 (comap_map_eq_self_of_injective (subtype_injective _) (f.eqLocus g)) y
  refine RingHom.ext fun y ↦ (hmem y).1 <| mem_seminormalClosure_iff.1 y.property _
    (fun x hx ↦ (hmem ⟨x, _⟩).2 (RingHom.congr_fun h ⟨x, hx⟩)) fun z h₂ h₃ ↦ ?_
  have hz : z ∈ seminormalClosure s :=
    isClosed_seminormalClosure_iff.1 (seminormalClosure.isClosed_closure s) z
      (Subtype.coe_image_subset _ _ h₂) (Subtype.coe_image_subset _ _ h₃)
  refine (hmem ⟨z, hz⟩).2 (eq_of_sq_eq_sq_of_pow_three_eq ?_ ?_)
  · rw [← map_pow, ← map_pow]
    exact (hmem _).1 (by simpa only [coe_pow] using h₂)
  · rw [← map_pow, ← map_pow]
    exact (hmem _).1 (by simpa only [coe_pow] using h₃)

end Subring

/-- The range of an injective ring homomorphism from a seminormal commutative ring to a reduced ring
is closed under `Subring.seminormalClosure`. -/
theorem RingHom.isClosed_seminormalClosure_range {A B : Type*} [CommRing A] [Ring B]
    [IsSeminormalRing A] [IsReduced B] {f : A →+* B} (hf : Function.Injective f) :
    Subring.seminormalClosure.IsClosed f.range := by
  refine Subring.isClosed_seminormalClosure_iff.2 ?_
  rintro z ⟨y, hy⟩ ⟨x, hx⟩
  obtain ⟨w, rfl, rfl⟩ := IsSeminormalRing.exists_eq_pow x y <| hf <| by
    rw [map_pow, map_pow, hx, hy, ← pow_mul, ← pow_mul]
  exact ⟨w, eq_of_sq_eq_sq_of_pow_three_eq (by rw [← map_pow, hy]) (by rw [← map_pow, hx])⟩
