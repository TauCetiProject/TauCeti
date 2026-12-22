/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair
public import TauCeti.RingTheory.Huber.Reduction

import TauCeti.RingTheory.Huber.RingOfDefinition
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Rings of integral elements and the canonical reduction

Let `A` be a Huber ring, with power-bounded subring `A°`, ideal `A°° ⊆ A°` of topologically
nilpotent elements and canonical reduction `A° ⧸ A°°`. Every ring of integral elements `A⁺`
satisfies `A°° ⊆ A⁺ ⊆ A°`, so it is determined by its image in `A° ⧸ A°°`, and that image is
integrally closed in `A° ⧸ A°°`. Conversely, the preimage in `A°` of a subring of `A° ⧸ A°°` which
is integrally closed there is a ring of integral elements of `A`: it is open because it contains
the open set `A°°`, and an element of `A` integral over it lies in `A°` (which is integrally
closed in `A`) and has integral, hence member, image in the reduction.

So the rings of integral elements of `A` correspond, preserving inclusions, to the integrally
closed subrings of the canonical reduction (`TauCeti.Huber.ringOfIntegralElementsOrderIso`). This
is how rings of integral elements are compared between two Huber rings with isomorphic canonical
reductions, such as a perfectoid Tate ring and its tilt.

## Main definitions

* `TauCeti.Huber.ringOfIntegralElementsOrderIso A`: the order isomorphism between the rings of
  integral elements of `A` and the integrally closed subrings of `A° ⧸ A°°`, sending `A⁺` to its
  image.

## Main results

* `TauCeti.Huber.IsRingOfIntegralElements.ker_mk_subset`: `A°° ⊆ A⁺`, as a statement about the
  kernel of the canonical reduction.
* `TauCeti.Huber.IsRingOfIntegralElements.mk_mem_map_comap_iff` and
  `TauCeti.Huber.IsRingOfIntegralElements.isIntegrallyClosedIn_map_mk`: membership in the image of
  `A⁺` in the canonical reduction, and integral closedness of that image. These only need a
  nonarchimedean ring.
* `TauCeti.Huber.mk_ringOfIntegralElementsOrderIso_iff`: the class of `a ∈ A°` lies in the
  image of `A⁺` exactly when `a ∈ A⁺`.
* `TauCeti.Huber.mem_ringOfIntegralElementsOrderIso_symm_iff`: `a` lies in the ring of integral
  elements attached to `S` exactly when `a ∈ A°` and its class lies in `S`.

## References

* P. Scholze, *Perfectoid spaces*, Lemma 6.2 and its proof.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Lemma 6.2.5.
-/

public section

open Filter Topology

namespace TauCeti.Huber

section Nonarchimedean

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]

/-- The kernel `A°°` of the canonical reduction lies in every ring of integral elements. -/
theorem IsRingOfIntegralElements.ker_mk_subset {Aplus : Subring A}
    (h : IsRingOfIntegralElements Aplus) :
    (RingHom.ker (Ideal.Quotient.mk (topologicallyNilpotentIdeal A)) :
      Set (powerBoundedSubring A)) ⊆ Aplus.comap (powerBoundedSubring A).subtype := fun _ hc ↦
  h.mem_of_isTopologicallyNilpotent
    (mem_topologicallyNilpotentIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc))

/-- The class of `a ∈ A°` lies in the image of a ring of integral elements `A⁺` exactly when
`a ∈ A⁺`. -/
theorem IsRingOfIntegralElements.mk_mem_map_comap_iff {Aplus : Subring A}
    (h : IsRingOfIntegralElements Aplus) (a : powerBoundedSubring A) :
    Ideal.Quotient.mk _ a ∈ (Aplus.comap (powerBoundedSubring A).subtype).map
      (Ideal.Quotient.mk (topologicallyNilpotentIdeal A)) ↔ (a : A) ∈ Aplus := by
  rw [← Subring.mem_comap, Subring.comap_map_eq_self h.ker_mk_subset, Subring.mem_comap,
    Subring.subtype_apply]

/-- The image in the canonical reduction of a ring of integral elements is integrally closed. -/
theorem IsRingOfIntegralElements.isIntegrallyClosedIn_map_mk {Aplus : Subring A}
    (h : IsRingOfIntegralElements Aplus) :
    IsIntegrallyClosedIn ((Aplus.comap (powerBoundedSubring A).subtype).map
      (Ideal.Quotient.mk (topologicallyNilpotentIdeal A))) (CanonicalReduction A) :=
  have := h.isIntegrallyClosedIn
  Subring.isIntegrallyClosedIn_map_of_ker_le _ _ Ideal.Quotient.mk_surjective h.ker_mk_subset

end Nonarchimedean

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]

/-- Membership in the preimage in `A°` of a subring of the canonical reduction. -/
private theorem mem_map_comap_iff (S : Subring (CanonicalReduction A)) {a : A} :
    a ∈ (S.comap (Ideal.Quotient.mk (topologicallyNilpotentIdeal A))).map
      (powerBoundedSubring A).subtype ↔
      ∃ ha : a ∈ powerBoundedSubring A, Ideal.Quotient.mk _ ⟨a, ha⟩ ∈ S := by
  simp only [Subring.mem_map, Subring.mem_comap, Subring.subtype_apply]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b.property, hb⟩
  · rintro ⟨ha, hS⟩
    exact ⟨⟨a, ha⟩, hS, rfl⟩

/-- The preimage in `A°` of an integrally closed subring of the canonical reduction is a ring of
integral elements. -/
private theorem isRingOfIntegralElements_map_comap {S : Subring (CanonicalReduction A)}
    (hS : IsIntegrallyClosedIn S (CanonicalReduction A)) :
    IsRingOfIntegralElements ((S.comap (Ideal.Quotient.mk (topologicallyNilpotentIdeal A))).map
      (powerBoundedSubring A).subtype) := by
  set q := Ideal.Quotient.mk (topologicallyNilpotentIdeal A)
  set T := (S.comap q).map (powerBoundedSubring A).subtype
  have hT : T ≤ powerBoundedSubring A := fun _ ha ↦ ((mem_map_comap_iff S).mp ha).1
  refine ⟨?_, ?_, hT⟩
  · -- `T` contains the open set `A°°` of topologically nilpotent elements
    refine T.toAddSubgroup.isOpen_of_mem_nhds (g := 0) <| Filter.mem_of_superset
      (isOpen_setOf_isTopologicallyNilpotent.mem_nhds IsTopologicallyNilpotent.zero) fun a ha ↦ ?_
    refine (mem_map_comap_iff S).mpr
      ⟨mem_powerBoundedSubring.mpr (IsPowerBounded.of_isTopologicallyNilpotent ha), ?_⟩
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (mem_topologicallyNilpotentIdeal.mpr ha)]
    exact S.zero_mem
  · refine Subring.isIntegrallyClosedIn_iff.mpr fun x hx ↦ ?_
    -- `x` is integral over `A°`, hence lies in `A°`; its class is integral over `S`
    have hxpb : IsIntegral (powerBoundedSubring A) x :=
      RingHom.IsIntegralElem.of_comp (f := T.inclusion hT) hx
    have hx₀ : x ∈ powerBoundedSubring A := Subring.isIntegrallyClosedIn_iff.mp
      (isRingOfIntegralElements_powerBoundedSubring A).isIntegrallyClosedIn hxpb
    let y : powerBoundedSubring A := ⟨x, hx₀⟩
    have hy : (T.inclusion hT).IsIntegralElem y :=
      RingHom.IsIntegralElem.of_map (powerBoundedSubring A).subtype_injective hx
    let g : T →+* S := (q.comp (T.inclusion hT)).codRestrict S fun a ↦
      ((mem_map_comap_iff S).mp a.property).2
    have hqy : IsIntegral S (q y) := RingHom.IsIntegralElem.of_comp (f := g) (hy.map q)
    exact (mem_map_comap_iff S).mpr ⟨hx₀, Subring.isIntegrallyClosedIn_iff.mp hS hqy⟩

variable (A) in
/-- **Rings of integral elements are the integrally closed subrings of the canonical
reduction.** For a Huber ring `A`, sending a ring of integral elements `A⁺` to its image in the
canonical reduction `A° ⧸ A°°` is an order isomorphism onto the subrings of `A° ⧸ A°°` that are
integrally closed in it; the inverse sends `S` to its preimage in `A°`. -/
noncomputable def ringOfIntegralElementsOrderIso :
    {Aplus : Subring A // IsRingOfIntegralElements Aplus} ≃o
      {S : Subring (CanonicalReduction A) // IsIntegrallyClosedIn S (CanonicalReduction A)} where
  toFun Aplus := ⟨(Aplus.val.comap (powerBoundedSubring A).subtype).map
    (Ideal.Quotient.mk (topologicallyNilpotentIdeal A)),
    Aplus.property.isIntegrallyClosedIn_map_mk⟩
  invFun S := ⟨(S.val.comap (Ideal.Quotient.mk (topologicallyNilpotentIdeal A))).map
    (powerBoundedSubring A).subtype, isRingOfIntegralElements_map_comap S.property⟩
  left_inv Aplus := by
    refine Subtype.ext (Subring.ext fun a ↦ ?_)
    dsimp only
    rw [mem_map_comap_iff]
    exact ⟨fun ⟨_, ha⟩ ↦ (Aplus.property.mk_mem_map_comap_iff _).mp ha, fun ha ↦
      ⟨Aplus.property.le_powerBoundedSubring ha, (Aplus.property.mk_mem_map_comap_iff _).mpr ha⟩⟩
  right_inv S := by
    refine Subtype.ext (Subring.ext fun x ↦ ?_)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    dsimp only
    rw [(isRingOfIntegralElements_map_comap S.property).mk_mem_map_comap_iff, mem_map_comap_iff]
    exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨a.property, ha⟩⟩
  map_rel_iff' {A₁ A₂} := by
    refine ⟨fun hle a ha ↦ ?_, fun hle ↦
      (Subring.gc_map_comap _).monotone_l ((Subring.gc_map_comap _).monotone_u hle)⟩
    have h₁ := (A₁.property.mk_mem_map_comap_iff
      ⟨a, A₁.property.le_powerBoundedSubring ha⟩).mpr ha
    exact (A₂.property.mk_mem_map_comap_iff _).mp (hle h₁)

/-- The integrally closed subring attached to a ring of integral elements `A⁺` is its image in the
canonical reduction. -/
theorem coe_ringOfIntegralElementsOrderIso_apply
    (Aplus : {Aplus : Subring A // IsRingOfIntegralElements Aplus}) :
    (ringOfIntegralElementsOrderIso A Aplus).val =
      (Aplus.val.comap (powerBoundedSubring A).subtype).map
        (Ideal.Quotient.mk (topologicallyNilpotentIdeal A)) :=
  (rfl)

/-- The ring of integral elements attached to an integrally closed subring `S` of the canonical
reduction is its preimage in `A°`. -/
theorem coe_ringOfIntegralElementsOrderIso_symm_apply
    (S : {S : Subring (CanonicalReduction A) // IsIntegrallyClosedIn S (CanonicalReduction A)}) :
    ((ringOfIntegralElementsOrderIso A).symm S).val =
      (S.val.comap (Ideal.Quotient.mk (topologicallyNilpotentIdeal A))).map
        (powerBoundedSubring A).subtype :=
  (rfl)

/-- The class of `a ∈ A°` lies in the image of a ring of integral elements `A⁺` in the canonical
reduction exactly when `a ∈ A⁺`. -/
@[simp]
theorem mk_mem_ringOfIntegralElementsOrderIso_iff
    (Aplus : {Aplus : Subring A // IsRingOfIntegralElements Aplus}) (a : powerBoundedSubring A) :
    Ideal.Quotient.mk _ a ∈ (ringOfIntegralElementsOrderIso A Aplus).val ↔ (a : A) ∈ Aplus.val :=
  Aplus.property.mk_mem_map_comap_iff a

/-- An element of `A` lies in the ring of integral elements attached to an integrally closed
subring `S` of the canonical reduction exactly when it is power-bounded with class in `S`. -/
@[simp]
theorem mem_ringOfIntegralElementsOrderIso_symm_iff
    (S : {S : Subring (CanonicalReduction A) // IsIntegrallyClosedIn S (CanonicalReduction A)})
    {a : A} :
    a ∈ ((ringOfIntegralElementsOrderIso A).symm S).val ↔
      ∃ ha : a ∈ powerBoundedSubring A, Ideal.Quotient.mk _ ⟨a, ha⟩ ∈ S.val := by
  rw [coe_ringOfIntegralElementsOrderIso_symm_apply, mem_map_comap_iff]

end TauCeti.Huber
