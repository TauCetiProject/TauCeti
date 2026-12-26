/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Order.IntermediateValue
public import TauCeti.Algebra.MvPolynomial.SignSets

/-!
# Topology of the sign sets and zero sets of multivariate polynomials

Over a linearly ordered topological ring whose order is closed (`OrderClosedTopology`), the sign
sets `MvPolynomial.posSet f` and `MvPolynomial.negSet f` of a multivariate polynomial `f` are open
(`MvPolynomial.isOpen_posSet`, `MvPolynomial.isOpen_negSet`), and over any topological ring in
which points are closed its zero set `MvPolynomial.zeroSet f` is closed
(`MvPolynomial.isClosed_zeroSet`).

Over a linearly ordered topological ring whose order is closed, the sign classes
`MvPolynomial.signClass f ε` of a finite family `f` of polynomials are open
(`MvPolynomial.isOpen_signClass`). Over such a ring, a preconnected set that does not
meet the zero set of a polynomial lies in its positive set or in its negative set
(`IsPreconnected.subset_posSet_or_subset_negSet`), so a preconnected set that meets the zero set
of no member of a family, finite or not, lies in one sign class
(`IsPreconnected.exists_subset_signClass`); for a finite family it is enough that the set does not
meet the zero set of the product
(`IsPreconnected.exists_subset_signClass_of_disjoint_zeroSet_prod`).
In particular every connected component of the set of
points at which no member of the family vanishes lies in one sign class. A curve along which the
members of the family vanish at `k` parameters at most meets at most `k + 1` sign classes
(`MvPolynomial.encard_setOf_exists_mem_signClass_le`).
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]

theorem isOpen_posSet [LinearOrder R] [OrderClosedTopology R] (f : MvPolynomial σ R) :
    IsOpen (posSet f) :=
  posSet_def f ▸ isOpen_lt continuous_const (continuous_eval f)

theorem isOpen_negSet [LinearOrder R] [OrderClosedTopology R] (f : MvPolynomial σ R) :
    IsOpen (negSet f) :=
  negSet_def f ▸ isOpen_lt (continuous_eval f) continuous_const

theorem isClosed_zeroSet [T1Space R] (f : MvPolynomial σ R) : IsClosed (zeroSet f) :=
  zeroSet_eq_preimage f ▸ isClosed_singleton.preimage (continuous_eval f)

section SignClass

variable {ι : Type*} [LinearOrder R] [OrderClosedTopology R]

/-- Over a linearly ordered topological semiring whose order is closed, the sign classes of a
finite family of polynomials are open. -/
theorem isOpen_signClass [Finite ι] (f : ι → MvPolynomial σ R) (ε : ι → Bool) :
    IsOpen (signClass f ε) := by
  rw [signClass_eq_iInter]
  refine isOpen_iInter_of_finite fun j => ?_
  split_ifs
  exacts [isOpen_posSet (f j), isOpen_negSet (f j)]

/-- Over a linearly ordered topological semiring whose order is closed, a preconnected set that
does not meet the zero set of a polynomial lies in its positive set or in its negative set. -/
theorem _root_.IsPreconnected.subset_posSet_or_subset_negSet {s : Set (σ → R)}
    (hs : IsPreconnected s) {f : MvPolynomial σ R} (h : Disjoint s (zeroSet f)) :
    s ⊆ posSet f ∨ s ⊆ negSet f :=
  (hs.mapsTo_Ioi_or_Iio (continuous_eval f).continuousOn fun _ hx h0 =>
    Set.disjoint_left.1 h hx (mem_zeroSet.2 h0)).imp
    (fun hpos _ hx => mem_posSet.2 (hpos hx)) fun hneg _ hx => mem_negSet.2 (hneg hx)

/-- Over a linearly ordered topological semiring whose order is closed, a preconnected set that
meets the zero set of no member of a family of polynomials lies in one sign class of the family. -/
theorem _root_.IsPreconnected.exists_subset_signClass {s : Set (σ → R)} (hs : IsPreconnected s)
    (f : ι → MvPolynomial σ R) (h : ∀ j, Disjoint s (zeroSet (f j))) :
    ∃ ε, s ⊆ signClass f ε := by
  classical
  refine ⟨fun j => decide (s ⊆ posSet (f j)), ?_⟩
  rw [signClass_eq_iInter]
  refine Set.subset_iInter fun j => ?_
  by_cases hj : s ⊆ posSet (f j)
  · simp [hj]
  · simpa [hj] using (hs.subset_posSet_or_subset_negSet (h j)).resolve_left hj

/-- Over a linearly ordered topological semiring whose order is closed, a preconnected set that
does not meet the zero set of the product of a finite family of polynomials lies in one sign class
of the family. -/
theorem _root_.IsPreconnected.exists_subset_signClass_of_disjoint_zeroSet_prod [Fintype ι]
    {s : Set (σ → R)} (hs : IsPreconnected s) (f : ι → MvPolynomial σ R)
    (h : Disjoint s (zeroSet (∏ j, f j))) : ∃ ε, s ⊆ signClass f ε :=
  hs.exists_subset_signClass f fun j => h.mono_right fun x hx => mem_zeroSet.2 <| by
    simpa using Finset.prod_eq_zero (f := fun i => eval x (f i)) (Finset.mem_univ j)
      (mem_zeroSet.1 hx)

/-- A curve meets at most one more sign class of a family of polynomials than it has parameters at
which some member of the family vanishes: if `γ` is continuous on an order-connected set `I` of
parameters and a finite set `Z` contains the parameters `t ∈ I` at which some `f j` vanishes at
`γ t`, then `γ` meets at most `#Z + 1` sign classes of `f` on `I`. -/
theorem encard_setOf_exists_mem_signClass_le {T : Type*} [ConditionallyCompleteLinearOrder T]
    [TopologicalSpace T] [OrderTopology T] [DenselyOrdered T] {I : Set T} (hI : I.OrdConnected)
    {γ : T → σ → R} (hγ : ContinuousOn γ I) (f : ι → MvPolynomial σ R) (Z : Finset T)
    (hZ : ∀ t ∈ I, ∀ j, eval (γ t) (f j) = 0 → t ∈ Z) :
    {ε | ∃ t ∈ I, γ t ∈ signClass f ε}.encard ≤ (Z.card + 1 : ℕ) := by
  classical
  have h (ε) (hε : ε ∈ {ε | ∃ t ∈ I, γ t ∈ signClass f ε}) : ∃ t ∈ I, γ t ∈ signClass f ε := hε
  choose! t htI ht using h
  have hne {ε} (hε : ε ∈ {ε | ∃ t ∈ I, γ t ∈ signClass f ε}) (j : ι) :
      eval (γ (t ε)) (f j) ≠ 0 := fun h0 =>
    Set.disjoint_left.1 (disjoint_signClass_zeroSet f ε j) (ht ε hε) (mem_zeroSet.2 h0)
  -- The class of `ε` is determined by the number of the points of `Z` to the left of `t ε`.
  have key {ε ε'} (hε : ε ∈ {ε | ∃ t ∈ I, γ t ∈ signClass f ε})
      (hε' : ε' ∈ {ε | ∃ t ∈ I, γ t ∈ signClass f ε}) (hle : t ε ≤ t ε')
      (hcard : (Z.filter (· < t ε)).card = (Z.filter (· < t ε')).card) : ε = ε' := by
    have hfilter : Z.filter (· < t ε) = Z.filter (· < t ε') :=
      Finset.eq_of_subset_of_card_le
        (Finset.monotone_filter_right Z fun _ _ hz => lt_of_lt_of_le hz hle) hcard.ge
    have hsub : Set.Icc (t ε) (t ε') ⊆ I := hI.out (htI ε hε) (htI ε' hε')
    -- So no member of the family vanishes on the arc between the two parameters.
    obtain ⟨δ, hδ⟩ := (isPreconnected_Icc.image γ (hγ.mono hsub)).exists_subset_signClass f
      fun j => Set.disjoint_left.2 <| by
        rintro _ ⟨s, hs, rfl⟩ h0
        have hsZ := hZ s (hsub hs) j (mem_zeroSet.1 h0)
        rcases hs.2.eq_or_lt with rfl | hlt
        · exact hne hε' j (mem_zeroSet.1 h0)
        · have : s ∈ Z.filter (· < t ε) := hfilter ▸ Finset.mem_filter.2 ⟨hsZ, hlt⟩
          exact hs.1.not_gt (Finset.mem_filter.1 this).2
    have heq {ε''} {s : T} (hs : s ∈ Set.Icc (t ε) (t ε')) (h : γ s ∈ signClass f ε'') : ε'' = δ :=
      (pairwise_disjoint_signClass f).eq
        (Set.not_disjoint_iff.2 ⟨γ s, h, hδ (Set.mem_image_of_mem γ hs)⟩)
    exact (heq (Set.left_mem_Icc.2 hle) (ht ε hε)).trans
      (heq (Set.right_mem_Icc.2 hle) (ht ε' hε')).symm
  refine (Set.encard_le_encard_of_injOn (t := (Finset.range (Z.card + 1) : Set ℕ))
    (f := fun ε => (Z.filter (· < t ε)).card) (fun ε _ => ?_) fun ε hε ε' hε' hcard => ?_).trans_eq
      (by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range])
  · simpa using Nat.lt_succ_of_le (Finset.card_filter_le Z _)
  · exact (le_total (t ε) (t ε')).elim (key hε hε' · hcard)
      fun hle => (key hε' hε hle hcard.symm).symm

end SignClass

end MvPolynomial
