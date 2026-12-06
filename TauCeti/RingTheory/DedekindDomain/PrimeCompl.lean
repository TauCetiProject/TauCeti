/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.RingTheory.ClassGroup.HeightOneSpectrum

/-!
# Prime-complement intersections and torsion ideal classes in Dedekind domains

Let `R` be a Dedekind domain and `w : IsDedekindDomain.HeightOneSpectrum R` a nonzero prime ideal.
Using the characterization of torsion classes in `ClassGroup R` via elements vanishing solely at
`w` (`TauCeti.RingTheory.ClassGroup.HeightOneSpectrum`), we show that subsets of
`HeightOneSpectrum R` are separated by the intersections of their prime complements
`⨅ u (_ : P u), u.asIdeal.primeCompl`.

## Main results

* `TauCeti.HeightOneSpectrum.disjoint_iInf_primeCompl_iff_of_isOfFinOrder` and
  `TauCeti.HeightOneSpectrum.iInf_primeCompl_le_primeCompl_iff_of_isOfFinOrder`: when `[w]` has
  finite order, `⨅ u (_ : P u), u.asIdeal.primeCompl` is disjoint from `w.asIdeal` (equivalently,
  contained in `w.asIdeal.primeCompl`) iff `P w` holds.
* `TauCeti.HeightOneSpectrum.disjoint_iInf_primeCompl_iff`: specialization to Dedekind domains with
  finite class group (in particular, rings of integers of number fields).
* `TauCeti.HeightOneSpectrum.iInf_primeCompl_le_iInf_primeCompl_iff` and
  `TauCeti.HeightOneSpectrum.iInf_primeCompl_injective`: when every height-one prime has finite
  order in `ClassGroup R`, subsets of `HeightOneSpectrum R` are uniquely determined by the
  intersection of their prime complements.

Adapted and generalized from `New.GaloisRep.disjoint_iInf_primeCompl_iff` in
`src/Lib/GaloisRep/Main/SeedRepresentation.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(commit `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.HeightOneSpectrum

open IsDedekindDomain
open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- When `[w]` has finite order in `ClassGroup R`, the submonoid of elements lying outside every
prime satisfying `P` is contained in `w.asIdeal.primeCompl` if and only if `P w` holds. -/
@[simp]
theorem iInf_primeCompl_le_primeCompl_iff_of_isOfFinOrder {P : HeightOneSpectrum R → Prop}
    {w : HeightOneSpectrum R}
    (hw : IsOfFinOrder (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)) :
    (⨅ (u : HeightOneSpectrum R) (_ : P u), u.asIdeal.primeCompl : Submonoid R) ≤
      w.asIdeal.primeCompl ↔ P w := by
  refine ⟨fun hle ↦ ?_, fun hPw ↦ iInf₂_le w hPw⟩
  by_contra hPw
  obtain ⟨y, -, hy⟩ := HeightOneSpectrum.exists_ne_zero_mem_iff_eq_of_isOfFinOrder hw
  have hy_mem :
      y ∈ (⨅ (u : HeightOneSpectrum R) (_ : P u), u.asIdeal.primeCompl : Submonoid R) := by
    simp only [Submonoid.mem_iInf, Ideal.mem_primeCompl_iff]
    exact fun u hPu hyu ↦ hPw ((hy u).mp hyu ▸ hPu)
  exact hle hy_mem ((hy w).mpr rfl)

/-- When `[w]` has finite order in `ClassGroup R`, the submonoid of elements lying outside every
prime satisfying `P` is disjoint from `w.asIdeal` if and only if `P w` holds. -/
@[simp]
theorem disjoint_iInf_primeCompl_iff_of_isOfFinOrder {P : HeightOneSpectrum R → Prop}
    {w : HeightOneSpectrum R}
    (hw : IsOfFinOrder (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)) :
    Disjoint (⨅ (u : HeightOneSpectrum R) (_ : P u), u.asIdeal.primeCompl : Submonoid R).carrier
        (w.asIdeal : Set R) ↔ P w := by
  simp only [Set.disjoint_left, ← iInf_primeCompl_le_primeCompl_iff_of_isOfFinOrder (P := P) hw,
    le_iff_mem_imp_mem, Submonoid.mem_carrier, SetLike.mem_coe, Ideal.mem_primeCompl_iff]

/-- In a Dedekind domain with finite class group, the submonoid of elements lying outside every
prime satisfying `P` is disjoint from `w.asIdeal` if and only if `P w` holds. -/
@[simp]
theorem disjoint_iInf_primeCompl_iff [Finite (ClassGroup R)]
    (P : HeightOneSpectrum R → Prop) (w : HeightOneSpectrum R) :
    Disjoint (⨅ (u : HeightOneSpectrum R) (_ : P u), u.asIdeal.primeCompl : Submonoid R).carrier
        (w.asIdeal : Set R) ↔ P w :=
  disjoint_iInf_primeCompl_iff_of_isOfFinOrder (isOfFinOrder_of_finite _)

/-- When every height-one prime class has finite order in `ClassGroup R`, inclusion of
prime-complement intersections reverses inclusion of the defining predicates. -/
@[simp]
theorem iInf_primeCompl_le_iInf_primeCompl_iff
    (hfin : ∀ w : HeightOneSpectrum R,
      IsOfFinOrder (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩))
    {P Q : HeightOneSpectrum R → Prop} :
    (⨅ (u : HeightOneSpectrum R) (_ : P u), u.asIdeal.primeCompl : Submonoid R) ≤
      (⨅ (u : HeightOneSpectrum R) (_ : Q u), u.asIdeal.primeCompl : Submonoid R) ↔
      ∀ w, Q w → P w := by
  simp only [le_iInf_iff, iInf_primeCompl_le_primeCompl_iff_of_isOfFinOrder (hfin _)]

/-- When every height-one prime class has finite order in `ClassGroup R`, the map sending a set of
height-one primes to the intersection of their prime complements is injective. -/
theorem iInf_primeCompl_injective
    (hfin : ∀ w : HeightOneSpectrum R,
      IsOfFinOrder (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)) :
    Function.Injective fun S : Set (HeightOneSpectrum R) ↦
      (⨅ u ∈ S, u.asIdeal.primeCompl : Submonoid R) := by
  intro S T hST
  ext w
  exact ⟨fun hw ↦ (iInf_primeCompl_le_iInf_primeCompl_iff hfin).mp hST.ge w hw,
    fun hw ↦ (iInf_primeCompl_le_iInf_primeCompl_iff hfin).mp hST.le w hw⟩

end TauCeti.HeightOneSpectrum
