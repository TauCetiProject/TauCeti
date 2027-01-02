/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import TauCeti.RingTheory.DedekindDomain.SInteger.Basic

/-!
# Finite sets of elements are `S`-integral for almost all `S`

Every finite subset of the fraction field `K` of a Dedekind domain `R` lies in the `S`-integers
for all `S` containing a suitable finite set of places
(`Finset.exists_finset_forall_subset_integer`), since each element of `K` is integral away from
finitely many places (`IsDedekindDomain.HeightOneSpectrum.Support.finite`).

If the Dedekind domain `B` is an algebra over a ring `A`, a finite subset of the fraction field of
`B` is integral at all the places of `B` above `v`, for almost all height one primes `v` of `A`
(`Finset.eventually_forall_liesOver_valuation_le_one`). This uses that a property of almost all
height one primes of `B` holds at all the primes above `v`, for almost all `v`
(`IsDedekindDomain.HeightOneSpectrum.eventually_forall_liesOver`).
-/

public section

namespace Finset

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Every finite set of elements of `K` lies in the `S`-integers for all `S` containing a suitable
finite set of places. -/
theorem exists_finset_forall_subset_integer (F : Finset K) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ S : Set (HeightOneSpectrum R), (S₀ : Set _) ⊆ S →
      (F : Set K) ⊆ S.integer K := by
  classical
  refine ⟨F.biUnion fun f ↦ (HeightOneSpectrum.Support.finite R f).toFinset, fun S hS f hf ↦ ?_⟩
  rw [SetLike.mem_coe, Set.mem_integer_iff]
  intro v hv
  by_contra h
  exact hv (hS (Finset.mem_biUnion.mpr ⟨f, hf, by simpa [HeightOneSpectrum.Support] using h⟩))

/-- A property of almost all height one primes of `B` holds, for almost all height one primes `v` of
`A`, at all primes of `B` above `v`. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.eventually_forall_liesOver {A B : Type*}
    [CommRing A] [CommRing B] [Algebra A B] {p : HeightOneSpectrum B → Prop}
    (h : ∀ᶠ w in Filter.cofinite, p w) :
    ∀ᶠ v : HeightOneSpectrum A in Filter.cofinite, ∀ w : HeightOneSpectrum B,
      w.asIdeal.LiesOver v.asIdeal → p w := by
  -- An exceptional `v` is determined by one of the finitely many exceptional `w`.
  refine Filter.eventually_cofinite.2 <|
    (((Filter.eventually_cofinite.1 h).image fun w ↦ w.asIdeal.under A).preimage
      fun _ _ _ _ ↦ HeightOneSpectrum.ext).subset fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq, not_forall] at hv
  obtain ⟨w, hw, hp⟩ := hv
  exact ⟨w, hp, hw.over.symm⟩

/-- Let `B` be a Dedekind domain with fraction field `L`, and let `A` be a ring over which `B` is an
algebra. For all but finitely many height one primes `v` of `A`, the elements of a finite subset of
`L` are integral at every place of `B` above `v`. -/
theorem eventually_forall_liesOver_valuation_le_one {A B L : Type*} [CommRing A] [CommRing B]
    [IsDedekindDomain B] [Algebra A B] [Field L] [Algebra B L] [IsFractionRing B L]
    (F : Finset L) :
    ∀ᶠ v : HeightOneSpectrum A in Filter.cofinite, ∀ w : HeightOneSpectrum B,
      w.asIdeal.LiesOver v.asIdeal → ∀ x ∈ F, w.valuation L x ≤ 1 := by
  have h (x : L) : ∀ᶠ v : HeightOneSpectrum A in Filter.cofinite, ∀ w : HeightOneSpectrum B,
      w.asIdeal.LiesOver v.asIdeal → w.valuation L x ≤ 1 :=
    HeightOneSpectrum.eventually_forall_liesOver <| Filter.eventually_cofinite.2 <| by
      simpa [HeightOneSpectrum.Support] using HeightOneSpectrum.Support.finite B x
  exact ((Filter.eventually_all_finset F).2 fun x _ ↦ h x).mono
    fun v hv w hw x hx ↦ hv x hx w hw

end Finset
