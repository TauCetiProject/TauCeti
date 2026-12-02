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

/-!
# Directed unions and filtered colimits of absolutely integrally closed subrings

A nonempty directed union of absolutely integrally closed subrings of a commutative ring is again
absolutely integrally closed (`TauCeti.IsAbsolutelyIntegrallyClosed.iSup_of_directed`). Hence for
`γ : D →+* K` into a field `K`, `TauCeti.absolutelyIntegrallyClosedSubrings γ` is closed under
nonempty directed suprema (`TauCeti.absolutelyIntegrallyClosedSubrings.iSup`). For any ideal `J` of
`D` and monotone `B : ι →o absolutelyIntegrallyClosedSubrings γ` over a nonempty directed preorder
`ι`, `quotientFunctor J γ` sends `iSupCocone B` to a colimit cocone in `CommRingCat`
(`TauCeti.absolutelyIntegrallyClosedSubrings.isColimit_mapCocone_quotientFunctor`).

## Main definitions

* `TauCeti.absolutelyIntegrallyClosedSubrings.iSup`: union of a nonempty directed family in
  `absolutelyIntegrallyClosedSubrings γ` (with `iSup_val`, `le_iSup`, `iSup_le_iff`).
* `TauCeti.absolutelyIntegrallyClosedSubrings.iSupCocone`: cocone of inclusions from a monotone
  family `B : ι →o absolutelyIntegrallyClosedSubrings γ` into `iSup B` (with `iSupCocone_pt`,
  `iSupCocone_ι_app`).

## Main results

* `TauCeti.IsAbsolutelyIntegrallyClosed.iSup_of_directed`: a nonempty directed union of
  absolutely integrally closed subrings of a commutative ring is absolutely integrally closed.
* `TauCeti.absolutelyIntegrallyClosedSubrings.isColimit_mapCocone_quotientFunctor`: for any
  ideal `J` of `D`, `quotientFunctor J γ` sends `iSupCocone B` to a colimit cocone in
  `CommRingCat`.

## Provenance

Adapted and generalized from `New.Variety.absIntegrallyClosedSubrings.exists_cocone_iSup` in
`src/Lib/Cohomology/ProperBaseChange/Theorem.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `12e5ecd90f`, Apache 2.0, Copyright 2026
Anthropic, PBC), dropping `PreValuationRing D` via `Ideal.mem_map_iff_exists_sum_mul_map` and
generalizing `IsAbsolutelyIntegrallyClosed.iSup_of_directed` to arbitrary commutative rings.
-/

public section

universe u

namespace TauCeti

open CategoryTheory CommRingCat Ideal Limits Polynomial _root_.Subring

/-- A nonempty directed union of absolutely integrally closed subrings of a commutative ring is
again absolutely integrally closed. -/
theorem IsAbsolutelyIntegrallyClosed.iSup_of_directed {R ι : Type*} [CommRing R] [Nonempty ι]
    {S : ι → Subring R} (hdir : Directed (· ≤ ·) S)
    [∀ i, IsAbsolutelyIntegrallyClosed (S i)] :
    IsAbsolutelyIntegrallyClosed (⨆ i, S i : Subring R) where
  exists_root p hp hdeg := by
    classical
    choose idx hidx using fun n : ℕ ↦ (Subring.mem_iSup_of_directed hdir).mp (p.coeff n).property
    obtain ⟨j, hj⟩ := hdir.finset_le (p.support.image idx)
    have hmem (n : ℕ) : (p.coeff n : R) ∈ S j := by
      by_cases hn : n ∈ p.support
      · exact hj (idx n) (Finset.mem_image_of_mem idx hn) (hidx n)
      · rw [Polynomial.notMem_support_iff.mp hn]; exact (S j).zero_mem
    let inc : S j →+* ↥(⨆ i, S i : Subring R) := Subring.inclusion (le_iSup S j)
    let q : (S j)[X] := ⟨Finsupp.onFinset p.support (fun n ↦ ⟨(p.coeff n : R), hmem n⟩)
      fun n hn ↦ p.mem_support_iff.mpr fun h0 ↦ hn (Subtype.ext (by simp [h0]))⟩
    have hmap : q.map inc = p := by ext n; simp [q, inc, Polynomial.coeff_map]
    have hinc_inj : Function.Injective inc := Subring.inclusion_injective (le_iSup S j)
    have hq_monic : q.Monic := hinc_inj <| by
      rw [← Polynomial.leadingCoeff_map_of_injective hinc_inj, hmap, hp.leadingCoeff, map_one]
    have hq_deg : 0 < q.natDegree := by
      rwa [← Polynomial.natDegree_map_eq_of_injective hinc_inj, hmap]
    obtain ⟨a, ha⟩ := IsAbsolutelyIntegrallyClosed.exists_root q hq_monic hq_deg
    refine ⟨inc a, ?_⟩
    rw [← hmap, Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_at_apply, ha,
      map_zero]

namespace absolutelyIntegrallyClosedSubrings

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
@[expose]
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
    (iSupCocone B).ι.app i = homOfLE (le_iSup B B.monotone.directed_le i) := (rfl)

/-- For any ideal `J` of `D`, `quotientFunctor J γ` sends the directed-union cocone `iSupCocone B`
to a colimit cocone in `CommRingCat`. -/
noncomputable def isColimit_mapCocone_quotientFunctor (J : Ideal D) {ι : Type u} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] (B : ι →o absolutelyIntegrallyClosedSubrings γ) :
    IsColimit ((quotientFunctor J γ).mapCocone (iSupCocone B)) := by
  classical
  refine isColimitOfReflects (forget CommRingCat.{u})
    (Types.FilteredColimit.isColimitOf' _
      ((forget CommRingCat.{u}).mapCocone ((quotientFunctor J γ).mapCocone (iSupCocone B)))
      ?_ ?_)
  · intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨i, hi⟩ := (Subring.mem_iSup_of_directed B.monotone.directed_le).mp x.property
    exact ⟨i, Ideal.Quotient.mk (extendedIdeal J (B i)) ⟨x.val, hi⟩, rfl⟩
  · intro i x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hsub : Subring.inclusion (le_iSup B B.monotone.directed_le i) (x - y) ∈
        extendedIdeal J (iSup B B.monotone.directed_le) := by
      rw [map_sub, ← Ideal.Quotient.eq]; exact hxy
    obtain ⟨t, ht, c, hc⟩ := (Ideal.mem_map_iff_exists_sum_mul_map
      (toRingHom (iSup B B.monotone.directed_le)) (I := J)).mp hsub
    choose idx hidx using fun r : t ↦
      (Subring.mem_iSup_of_directed B.monotone.directed_le).mp (c r).property
    obtain ⟨k, hk⟩ := B.monotone.directed_le.finset_le (Finset.univ.image idx)
    obtain ⟨m, him, hkm⟩ := directed_of (· ≤ ·) i k
    refine ⟨m, homOfLE him, ?_⟩
    have hcm (r : t) : (c r : K) ∈ (B m).val :=
      B.monotone hkm (hk (idx r) (Finset.mem_image_of_mem idx (Finset.mem_univ r)) (hidx r))
    have hmem : Subring.inclusion (B.monotone him) (x - y) ∈ extendedIdeal J (B m) := by
      have hsum : Subring.inclusion (B.monotone him) (x - y) =
          ∑ r : t, ⟨(c r : K), hcm r⟩ * toRingHom (B m) r.val := by
        apply Subtype.ext; simpa [map_sum] using (congrArg Subtype.val hc).symm
      rw [hsum]
      exact Ideal.sum_mem _ fun r _ ↦
        Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (ht r.property))
    have hquot : Ideal.Quotient.mk (extendedIdeal J (B m)) (Subring.inclusion (B.monotone him) x) =
        Ideal.Quotient.mk (extendedIdeal J (B m)) (Subring.inclusion (B.monotone him) y) :=
      Ideal.Quotient.eq.mpr (by simpa only [map_sub] using hmem)
    exact hquot

end absolutelyIntegrallyClosedSubrings

end TauCeti
