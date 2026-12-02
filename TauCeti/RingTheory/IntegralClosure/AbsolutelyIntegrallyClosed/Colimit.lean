/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.IsLimit
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.Splitting

import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Subring.Basic

/-!
# Directed unions and filtered colimits of absolutely integrally closed subrings

By `TauCeti.IsAbsolutelyIntegrallyClosed.iSup_of_directed`, a nonempty directed union of
absolutely integrally closed subrings of a commutative ring is again absolutely integrally closed.
Hence for `γ : D →+* K` into a field `K`, `TauCeti.absolutelyIntegrallyClosedSubrings γ` is closed
under nonempty directed suprema (`TauCeti.absolutelyIntegrallyClosedSubrings.iSup`). For any ideal
`J` of `D` and monotone `B : ι →o absolutelyIntegrallyClosedSubrings γ` over a nonempty directed
preorder `ι`, `quotientFunctor J γ` sends `iSupCocone B` to a colimit cocone in `CommRingCat`
(`TauCeti.absolutelyIntegrallyClosedSubrings.isColimitMapCoconeQuotientFunctor`).

## Main definitions

* `TauCeti.absolutelyIntegrallyClosedSubrings.iSup`: union of a nonempty directed family in
  `absolutelyIntegrallyClosedSubrings γ` (with `iSup_val`, `le_iSup`, `iSup_le_iff`).
* `TauCeti.absolutelyIntegrallyClosedSubrings.iSupCocone`: cocone of inclusions from a monotone
  family `B : ι →o absolutelyIntegrallyClosedSubrings γ` into `iSup B` (with `iSupCocone_pt`,
  `iSupCocone_ι_app`).
* `TauCeti.absolutelyIntegrallyClosedSubrings.isColimitMapCoconeQuotientFunctor`: for any ideal
  `J` of `D`, `quotientFunctor J γ` sends `iSupCocone B` to a colimit cocone in `CommRingCat`.

## Provenance

Adapted and generalized from `New.Variety.absIntegrallyClosedSubrings.exists_cocone_iSup` in
`src/Lib/Cohomology/ProperBaseChange/Theorem.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `12e5ecd90f`, Apache 2.0, Copyright 2026
Anthropic, PBC), dropping `PreValuationRing D` via `Ideal.mem_map_iff_exists_sum_mul_map`.
-/

public section

universe u

namespace TauCeti.absolutelyIntegrallyClosedSubrings

open CategoryTheory CommRingCat Ideal Limits _root_.Subring

variable {D : Type*} [CommRing D] {K : Type u} [Field K] {γ : D →+* K}

/-- The union of a nonempty directed family in `absolutelyIntegrallyClosedSubrings γ`. -/
def iSup {ι : Type*} [Nonempty ι] (B : ι → absolutelyIntegrallyClosedSubrings γ)
    (hdir : Directed (· ≤ ·) B) : absolutelyIntegrallyClosedSubrings γ :=
  ⟨⨆ i, (B i).val, mem_absolutelyIntegrallyClosedSubrings_iff.mpr
    ⟨le_iSup_of_le (Classical.arbitrary ι) (range_le (B (Classical.arbitrary ι))),
      IsAbsolutelyIntegrallyClosed.iSup_of_directed (S := fun i ↦ (B i).val) hdir⟩⟩

/-- The underlying subring of `iSup B hdir` is the supremum of the underlying subrings. -/
@[simp]
theorem iSup_val {ι : Type*} [Nonempty ι] (B : ι → absolutelyIntegrallyClosedSubrings γ)
    (hdir : Directed (· ≤ ·) B) : (iSup B hdir).val = ⨆ i, (B i).val := (rfl)

/-- Each member of a directed family is contained in its directed union. -/
theorem le_iSup {ι : Type*} [Nonempty ι] (B : ι → absolutelyIntegrallyClosedSubrings γ)
    (hdir : Directed (· ≤ ·) B) (i : ι) : B i ≤ iSup B hdir :=
  _root_.le_iSup (fun j ↦ (B j).val) i

/-- A directed union is bounded above by `U` iff each member is bounded above by `U`. -/
theorem iSup_le_iff {ι : Type*} [Nonempty ι] {B : ι → absolutelyIntegrallyClosedSubrings γ}
    {hdir : Directed (· ≤ ·) B} {U : absolutelyIntegrallyClosedSubrings γ} :
    iSup B hdir ≤ U ↔ ∀ i, B i ≤ U := by
  simp only [← Subtype.coe_le_coe, iSup_val, _root_.iSup_le_iff]

/-- The cocone of inclusions from a monotone family `B : ι →o absolutelyIntegrallyClosedSubrings γ`
indexed by a nonempty directed preorder `ι` into its union `iSup B`. -/
def iSupCocone {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (B : ι →o absolutelyIntegrallyClosedSubrings γ) : Cocone B.monotone.functor where
  pt := iSup B B.monotone.directed_le
  ι.app i := homOfLE (le_iSup B B.monotone.directed_le i)

/-- The vertex of `iSupCocone B` is `iSup B`. -/
@[simp]
theorem iSupCocone_pt {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (B : ι →o absolutelyIntegrallyClosedSubrings γ) :
    (iSupCocone B).pt = iSup B B.monotone.directed_le := (rfl)

/-- The leg of `iSupCocone B` at `i` is the inclusion `B i ⟶ iSup B`. -/
@[simp]
theorem iSupCocone_ι_app {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (B : ι →o absolutelyIntegrallyClosedSubrings γ) (i : ι) :
    (iSupCocone B).ι.app i =
      homOfLE ((le_iSup B B.monotone.directed_le i).trans_eq (iSupCocone_pt B).symm) := (rfl)

/-- For any ideal `J` of `D`, `quotientFunctor J γ` sends the directed-union cocone `iSupCocone B`
to a colimit cocone in `CommRingCat`. -/
noncomputable def isColimitMapCoconeQuotientFunctor (J : Ideal D) {ι : Type u} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] (B : ι →o absolutelyIntegrallyClosedSubrings γ) :
    IsColimit ((quotientFunctor J γ).mapCocone (iSupCocone B)) := by
  refine isColimitOfReflects (forget CommRingCat.{u})
    (Types.FilteredColimit.isColimitOf' _
      ((forget CommRingCat.{u}).mapCocone ((quotientFunctor J γ).mapCocone (iSupCocone B)))
      ?_ ?_)
  · intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨i, hi⟩ := (Subring.mem_iSup_of_directed B.monotone.directed_le).mp x.property
    refine ⟨i, Ideal.Quotient.mk (extendedIdeal J (B i)) ⟨x.val, hi⟩, ?_⟩
    simp only [Functor.mapCocone_pt, Functor.comp_obj, Monotone.functor_obj, Functor.const_obj_obj,
      Functor.mapCocone_ι_app, iSupCocone_ι_app, quotientFunctor_map, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk]
    -- `Ideal.quotientMap` acts on `Ideal.Quotient.mk` via `Subring.inclusion`, preserving `.val`.
    rfl
  · intro i x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [Functor.mapCocone_pt, Functor.const_obj_obj, Functor.comp_obj, Monotone.functor_obj,
      Functor.mapCocone_ι_app, iSupCocone_ι_app, quotientFunctor_map, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk] at hxy
    have hsub : Subring.inclusion (le_iSup B B.monotone.directed_le i) (x - y) ∈
        extendedIdeal J (iSup B B.monotone.directed_le) := by
      rw [map_sub, ← Ideal.Quotient.eq]
      exact hxy
    obtain ⟨t, ht, c, hc⟩ := (Ideal.mem_map_iff_exists_sum_mul_map
      (toRingHom (iSup B B.monotone.directed_le)) (I := J)).mp hsub
    obtain ⟨k, hk⟩ :=
      Subring.exists_forall_mem_of_directed (S := fun j ↦ (B j).val) B.monotone.directed_le c
    obtain ⟨m, him, hkm⟩ := directed_of (· ≤ ·) i k
    refine ⟨m, homOfLE him, ?_⟩
    have hcm (r : t) : (c r : K) ∈ (B m).val := B.monotone hkm (hk r)
    have hmem : Subring.inclusion (B.monotone him) (x - y) ∈ extendedIdeal J (B m) := by
      have hsum : Subring.inclusion (B.monotone him) (x - y) =
          ∑ r : t, ⟨(c r : K), hcm r⟩ * toRingHom (B m) r.val := by
        apply Subtype.ext
        simpa [map_sum] using (congrArg Subtype.val hc).symm
      rw [hsum]
      exact Ideal.sum_mem _ fun r _ ↦
        Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (ht r.property))
    simp only [Functor.comp_obj, Monotone.functor_obj, Functor.comp_map,
      Monotone.functor_map_homOfLE, quotientFunctor_map, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    exact Ideal.Quotient.eq.mpr (by simpa only [map_sub] using hmem)

end TauCeti.absolutelyIntegrallyClosedSubrings
