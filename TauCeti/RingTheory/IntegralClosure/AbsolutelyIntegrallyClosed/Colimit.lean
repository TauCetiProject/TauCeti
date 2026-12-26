/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.IsLimit
public import TauCeti.Algebra.Category.Ring.LocallyConstant
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.Splitting

import Mathlib.Algebra.Category.Ring.FilteredColimits
import TauCeti.Algebra.Category.Ring.LocallyConstant.FilteredColimit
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
(`TauCeti.absolutelyIntegrallyClosedSubrings.isColimitMapCoconeQuotientFunctor`), and
`locallyConstantFunctor J γ Λ`, the locally constant functions on the spectra of the quotients,
sends it to a colimit cocone in `AddCommGrpCat`
(`TauCeti.absolutelyIntegrallyClosedSubrings.isColimitMapCoconeLocallyConstantFunctor`).

## Main definitions

* `TauCeti.absolutelyIntegrallyClosedSubrings.iSup`: union of a nonempty directed family in
  `absolutelyIntegrallyClosedSubrings γ` (with `directed_val`, `iSup_val`, `mem_iSup_val`,
  `le_iSup`, `iSup_le_iff`).
* `TauCeti.absolutelyIntegrallyClosedSubrings.iSupCocone`: cocone of inclusions from a monotone
  family `B : ι →o absolutelyIntegrallyClosedSubrings γ` into `iSup B` (with `iSupCocone_pt`,
  `iSupCocone_ι_app`).
* `TauCeti.absolutelyIntegrallyClosedSubrings.isColimitMapCoconeQuotientFunctor`: for any ideal
  `J` of `D`, `quotientFunctor J γ` sends `iSupCocone B` to a colimit cocone in `CommRingCat`.
* `TauCeti.absolutelyIntegrallyClosedSubrings.isColimitMapCoconeLocallyConstantFunctor`: for any
  ideal `J` of `D` and abelian group `Λ`, `locallyConstantFunctor J γ Λ` sends `iSupCocone B` to a
  colimit cocone in `AddCommGrpCat`.

## Main results

* `TauCeti.absolutelyIntegrallyClosedSubrings.quotientFunctor_comp_locallyConstantSpec`:
  `locallyConstantFunctor J γ Λ` is `quotientFunctor J γ` followed by
  `CommRingCat.locallyConstantSpec Λ`.

## Provenance

Adapted and generalized from `New.Variety.absIntegrallyClosedSubrings.exists_cocone_iSup` in
`src/Lib/Cohomology/ProperBaseChange/Theorem.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `12e5ecd90f`, Apache 2.0, Copyright 2026
Anthropic, PBC), dropping `PreValuationRing D` via `Ideal.mem_map_iff_exists_sum_mul_map`.
`isColimitMapCoconeLocallyConstantFunctor` is part (b) of `exists_cocone_iSup` there, read off
`isColimitMapCoconeQuotientFunctor` and `CommRingCat.isColimitMapCoconeLocallyConstantSpec`.
-/

public section

universe w u

namespace TauCeti.absolutelyIntegrallyClosedSubrings

open CategoryTheory CommRingCat Ideal Limits _root_.Subring

variable {D : Type*} [CommRing D] {K : Type u} [Field K] {γ : D →+* K}

/-- If a family in `absolutelyIntegrallyClosedSubrings γ` is directed, then the underlying family
of subrings of `K` is directed. -/
theorem directed_val {ι : Type*} {B : ι → absolutelyIntegrallyClosedSubrings γ}
    (hdir : Directed (· ≤ ·) B) : Directed (· ≤ ·) fun i ↦ (B i).val :=
  hdir.mono_comp (· ≤ ·) fun _ _ ↦ Subtype.coe_le_coe.mpr

/-- The union of a nonempty directed family in `absolutelyIntegrallyClosedSubrings γ`. -/
protected def iSup {ι : Type*} [Nonempty ι] (B : ι → absolutelyIntegrallyClosedSubrings γ)
    (hdir : Directed (· ≤ ·) B) : absolutelyIntegrallyClosedSubrings γ :=
  ⟨⨆ i, (B i).val, mem_absolutelyIntegrallyClosedSubrings_iff.mpr
    ⟨le_iSup_of_le (Classical.arbitrary ι) (range_le (B (Classical.arbitrary ι))),
      IsAbsolutelyIntegrallyClosed.iSup_of_directed (directed_val hdir)⟩⟩

/-- The underlying subring of `iSup B hdir` is the supremum of the underlying subrings. -/
@[simp]
theorem iSup_val {ι : Type*} [Nonempty ι] (B : ι → absolutelyIntegrallyClosedSubrings γ)
    (hdir : Directed (· ≤ ·) B) :
    (absolutelyIntegrallyClosedSubrings.iSup B hdir).val = ⨆ i, (B i).val := (rfl)

-- Not `@[simp]`: `iSup_val` simplifies the LHS, so tagging this `@[simp]` violates `simpNF`.
/-- An element of `K` lies in the directed union `absolutelyIntegrallyClosedSubrings.iSup B hdir`
iff it lies in some `(B i).val`. -/
theorem mem_iSup_val {ι : Type*} [Nonempty ι] {B : ι → absolutelyIntegrallyClosedSubrings γ}
    {hdir : Directed (· ≤ ·) B} {x : K} :
    x ∈ (absolutelyIntegrallyClosedSubrings.iSup B hdir).val ↔ ∃ i, x ∈ (B i).val := by
  rw [iSup_val]
  exact Subring.mem_iSup_of_directed (directed_val hdir)

/-- Each member of a directed family is contained in its directed union. -/
protected theorem le_iSup {ι : Type*} [Nonempty ι] (B : ι → absolutelyIntegrallyClosedSubrings γ)
    (hdir : Directed (· ≤ ·) B) (i : ι) : B i ≤ absolutelyIntegrallyClosedSubrings.iSup B hdir :=
  _root_.le_iSup (fun j ↦ (B j).val) i

/-- A directed union is bounded above by `U` iff each member is bounded above by `U`. -/
@[simp]
protected theorem iSup_le_iff {ι : Type*} [Nonempty ι]
    {B : ι → absolutelyIntegrallyClosedSubrings γ} {hdir : Directed (· ≤ ·) B}
    {U : absolutelyIntegrallyClosedSubrings γ} :
    absolutelyIntegrallyClosedSubrings.iSup B hdir ≤ U ↔ ∀ i, B i ≤ U := by
  simp only [← Subtype.coe_le_coe, iSup_val, _root_.iSup_le_iff]

/-- The cocone of inclusions from a monotone family `B : ι →o absolutelyIntegrallyClosedSubrings γ`
indexed by a nonempty directed preorder `ι` into its union `iSup B`. -/
def iSupCocone {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (B : ι →o absolutelyIntegrallyClosedSubrings γ) : Cocone B.monotone.functor where
  pt := absolutelyIntegrallyClosedSubrings.iSup B B.monotone.directed_le
  ι.app i := homOfLE (absolutelyIntegrallyClosedSubrings.le_iSup B B.monotone.directed_le i)

/-- The vertex of `iSupCocone B` is `iSup B`. -/
@[simp]
theorem iSupCocone_pt {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (B : ι →o absolutelyIntegrallyClosedSubrings γ) :
    (iSupCocone B).pt = absolutelyIntegrallyClosedSubrings.iSup B B.monotone.directed_le := (rfl)

/-- The leg of `iSupCocone B` at `i` is the inclusion `B i ⟶ iSup B`. -/
@[simp]
theorem iSupCocone_ι_app {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (B : ι →o absolutelyIntegrallyClosedSubrings γ) (i : ι) :
    (iSupCocone B).ι.app i =
      homOfLE ((absolutelyIntegrallyClosedSubrings.le_iSup B B.monotone.directed_le i).trans_eq
        (iSupCocone_pt B).symm) := (rfl)

/-- For any ideal `J` of `D`, `quotientFunctor J γ` sends the directed-union cocone `iSupCocone B`
to a colimit cocone in `CommRingCat`. -/
noncomputable def isColimitMapCoconeQuotientFunctor (J : Ideal D) {ι : Type u} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] (B : ι →o absolutelyIntegrallyClosedSubrings γ) :
    IsColimit ((quotientFunctor J γ).mapCocone (iSupCocone B)) := by
  let S := absolutelyIntegrallyClosedSubrings.iSup B B.monotone.directed_le
  let hle (i : ι) : B i ≤ S :=
    absolutelyIntegrallyClosedSubrings.le_iSup B B.monotone.directed_le i
  have hcocone (i : ι) (z : (B i).val) :
      ((forget CommRingCat.{u}).mapCocone
          ((quotientFunctor J γ).mapCocone (iSupCocone B))).ι.app i
        (Ideal.Quotient.mk (extendedIdeal J (B i)) z) =
        Ideal.Quotient.mk (extendedIdeal J S) (Subring.inclusion (hle i) z) := by
    simp only [Functor.mapCocone_ι_app, iSupCocone_ι_app]
    exact quotientFunctor_map_mk J (hle i) z
  refine isColimitOfReflects (forget CommRingCat.{u})
    (Types.FilteredColimit.isColimitOf' _
      ((forget CommRingCat.{u}).mapCocone ((quotientFunctor J γ).mapCocone (iSupCocone B)))
      ?_ ?_)
  · intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨i, hi⟩ := (mem_iSup_val (hdir := B.monotone.directed_le)).mp x.property
    refine ⟨i, Ideal.Quotient.mk (extendedIdeal J (B i)) ⟨x.val, hi⟩, ?_⟩
    rw [hcocone]
    exact congrArg (Ideal.Quotient.mk _) (Subtype.ext rfl)
  · intro i x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hxy' : Ideal.Quotient.mk (extendedIdeal J S) (Subring.inclusion (hle i) x) =
        Ideal.Quotient.mk (extendedIdeal J S) (Subring.inclusion (hle i) y) :=
      (hcocone i x).symm.trans (hxy.trans (hcocone i y))
    have hsub : Subring.inclusion (hle i) (x - y) ∈ extendedIdeal J S := by
      rw [map_sub]
      exact Ideal.Quotient.eq.mp hxy'
    obtain ⟨t, ht, c, hc⟩ := (Ideal.mem_map_iff_exists_sum_mul_map (toRingHom S) (I := J)).mp hsub
    obtain ⟨k, hk⟩ := Subring.exists_forall_mem_of_directed
      (directed_val B.monotone.directed_le) c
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
    exact (quotientFunctor_map_mk J (B.monotone him) x).trans
      ((Ideal.Quotient.eq.mpr (by simpa only [map_sub] using hmem)).trans
        (quotientFunctor_map_mk J (B.monotone him) y).symm)

/-- `locallyConstantFunctor J γ Λ` is `quotientFunctor J γ` followed by
`CommRingCat.locallyConstantSpec Λ`. -/
theorem quotientFunctor_comp_locallyConstantSpec (J : Ideal D) (γ : D →+* K) (Λ : Type w)
    [AddCommGroup Λ] :
    quotientFunctor J γ ⋙ locallyConstantSpec Λ = locallyConstantFunctor J γ Λ :=
  (rfl)

/-- For any ideal `J` of `D` and abelian group `Λ`, `locallyConstantFunctor J γ Λ` sends the
directed-union cocone `iSupCocone B` to a colimit: the locally constant functions on the spectrum
of `(⨆ i, B i) / J (⨆ i, B i)` are the colimit of those on the spectra of the `B i / J (B i)`. -/
noncomputable def isColimitMapCoconeLocallyConstantFunctor (Λ : Type w) [AddCommGroup Λ]
    (J : Ideal D) {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (B : ι →o absolutelyIntegrallyClosedSubrings γ) :
    IsColimit ((locallyConstantFunctor J γ Λ).mapCocone (iSupCocone B)) :=
  quotientFunctor_comp_locallyConstantSpec J γ Λ ▸
    isColimitMapCoconeLocallyConstantSpec (isColimitMapCoconeQuotientFunctor J B)

end TauCeti.absolutelyIntegrallyClosedSubrings
