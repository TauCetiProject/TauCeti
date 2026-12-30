/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HahnSeries.Summable
public import TauCeti.RingTheory.HahnSeries.PowerSeries
import TauCeti.Data.Finsupp.Fiber

/-!
# Constructions of summable families of Hahn series

Mathlib's `HahnSeries.SummableFamily.embDomain` extends a summable family by zero along an
embedding of index types. This file restricts a family along an embedding instead,
`HahnSeries.SummableFamily.comapDomain`. When the family vanishes outside the range of the
embedding, the restriction has the same sum (`HahnSeries.SummableFamily.hsum_comapDomain`).

Along an arbitrary map `f : α → β` of index types, the members with the same value of `f` can be
added up, `HahnSeries.SummableFamily.mapDomain`. This is the analogue of `Finsupp.mapDomain`, and it
does not change the sum of the family (`HahnSeries.SummableFamily.hsum_mapDomain`).

The file also reads a family of power series as a family of Hahn series,
`HahnSeries.SummableFamily.ofPowerSeries`. The family is summable when for each `n` only finitely
many of the power series have a nonzero coefficient at `Xⁿ`, and its sum is computed coefficient by
coefficient (`HahnSeries.SummableFamily.hsum_ofPowerSeries`).

## References

* C. Defant, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0). `HahnSeries.SummableFamily.ofPowerSeries`
  and its sum generalize the summable family constructed in the proof of
  `EnumerativeCombinatorics.exists_summableFamily_wordsOver_ringInverse_one_sub_X_smul` in
  `EnumerativeCombinatorics/NoncommutativeSeries/LaurentPolynomialPowers.lean`.
  `HahnSeries.SummableFamily.mapDomain` and its sum generalize
  `EnumerativeCombinatorics.pushSummable` and `EnumerativeCombinatorics.hsum_eq_of_pushSummable` in
  `EnumerativeCombinatorics/AlgebraicSeries/EvalOne.lean`.
-/

public section

namespace HahnSeries.SummableFamily

variable {Γ R α β : Type*} [PartialOrder Γ] [AddCommMonoid R]

/-- The restriction of a summable family along an embedding of index types. -/
def comapDomain (s : SummableFamily Γ R β) (e : α ↪ β) : SummableFamily Γ R α where
  toFun a := s (e a)
  isPWO_iUnion_support' :=
    s.isPWO_iUnion_support.mono <| Set.iUnion_subset fun a =>
      Set.subset_iUnion (fun b => (s b).support) (e a)
  finite_co_support' g := (s.finite_co_support g).preimage e.injective.injOn

@[simp] theorem comapDomain_apply (s : SummableFamily Γ R β) (e : α ↪ β) (a : α) :
    s.comapDomain e a = s (e a) :=
  (rfl)

/-- Extending a family by zero and restricting it again gives the family back. -/
@[simp] theorem comapDomain_embDomain (s : SummableFamily Γ R α) (e : α ↪ β) :
    (s.embDomain e).comapDomain e = s := by
  ext1 a
  simp

/-- A family that vanishes outside the range of an embedding is recovered from its restriction. -/
theorem embDomain_comapDomain (s : SummableFamily Γ R β) (e : α ↪ β)
    (h : ∀ b ∉ Set.range e, s b = 0) : (s.comapDomain e).embDomain e = s := by
  ext1 b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    simp
  · rw [embDomain_of_notMem_range _ _ hb, h b hb]

/-- Restricting a summable family along an embedding does not change its sum when the family
vanishes outside the range of the embedding. -/
theorem hsum_comapDomain (s : SummableFamily Γ R β) (e : α ↪ β)
    (h : ∀ b ∉ Set.range e, s b = 0) : (s.comapDomain e).hsum = s.hsum := by
  rw [← hsum_embDomain _ e, embDomain_comapDomain s e h]

/-- An exponent of a sum over a fibre of `f` is an exponent of one of the summands. -/
private theorem mem_iUnion_support_of_mapDomain_ne_zero {s : SummableFamily Γ R α} {f : α → β}
    {g : Γ} {b : β} (h : (s.coeff g).mapDomain f b ≠ 0) : g ∈ ⋃ a, (s a).support := by
  contrapose h
  have h0 : s.coeff g = 0 := by
    ext a
    simpa using fun ha => h (Set.mem_iUnion.mpr ⟨a, ha⟩)
  simp [h0]

/-- The summable family obtained from `s` by grouping the indices along `f : α → β`: its member at
`b` is the formal sum of the `s a` with `f a = b`. The fibres of `f` need not be finite. -/
noncomputable def mapDomain (f : α → β) (s : SummableFamily Γ R α) : SummableFamily Γ R β where
  toFun b :=
    { coeff g := (s.coeff g).mapDomain f b
      isPWO_support' :=
        s.isPWO_iUnion_support.mono fun _ => mem_iUnion_support_of_mapDomain_ne_zero }
  isPWO_iUnion_support' := s.isPWO_iUnion_support.mono <|
    Set.iUnion_subset fun _ _ => mem_iUnion_support_of_mapDomain_ne_zero
  finite_co_support' g := ((s.coeff g).mapDomain f).hasFiniteSupport

/-- The coefficients at `g` of the grouped family, as a finitely supported function of the index,
are grouped by `Finsupp.mapDomain`. -/
@[simp] theorem coeff_mapDomain (f : α → β) (s : SummableFamily Γ R α) (g : Γ) :
    (s.mapDomain f).coeff g = (s.coeff g).mapDomain f :=
  Finsupp.ext fun _ => (rfl)

@[simp] theorem coeff_mapDomain_apply (f : α → β) (s : SummableFamily Γ R α) (b : β) (g : Γ) :
    (s.mapDomain f b).coeff g = (s.coeff g).mapDomain f b :=
  (rfl)

/-- When the fibre of `f` over `b` is finite, the member of `s.mapDomain f` at `b` is the sum of the
members of `s` over the fibre. -/
theorem mapDomain_apply_eq_sum (f : α → β) (s : SummableFamily Γ R α) {b : β} {t : Finset α}
    (ht : ∀ a, a ∈ t ↔ f a = b) : s.mapDomain f b = ∑ a ∈ t, s a := by
  ext g
  rw [coeff_mapDomain_apply, Finsupp.mapDomain_apply_eq_finsum, HahnSeries.coeff_sum,
    finsum_cond_eq_sum_of_cond_iff _ (t := t) fun _ => (ht _).symm]
  simp only [coeff_def]

@[simp] theorem mapDomain_id (s : SummableFamily Γ R α) : s.mapDomain id = s := by
  ext a g
  simp

@[simp] theorem mapDomain_zero (f : α → β) : (0 : SummableFamily Γ R α).mapDomain f = 0 := by
  ext b g
  have h : (0 : SummableFamily Γ R α).coeff g = 0 := by ext; simp
  simp [h]

@[simp] theorem mapDomain_add (f : α → β) (s t : SummableFamily Γ R α) :
    (s + t).mapDomain f = s.mapDomain f + t.mapDomain f := by
  ext b g
  have h : (s + t).coeff g = s.coeff g + t.coeff g := by ext; simp
  simp [h, Finsupp.mapDomain_add]

/-- Grouping the indices along `f` and then along `g` is grouping them along `g ∘ f`. -/
theorem mapDomain_comp {γ : Type*} (f : α → β) (g : β → γ) (s : SummableFamily Γ R α) :
    s.mapDomain (g ∘ f) = (s.mapDomain f).mapDomain g := by
  ext c i
  simp only [coeff_mapDomain_apply, coeff_mapDomain, Finsupp.mapDomain_comp]

/-- Extending a family by zero along an embedding is grouping its indices along it. This is the
analogue of `Finsupp.embDomain_eq_mapDomain`. -/
theorem embDomain_eq_mapDomain (e : α ↪ β) (s : SummableFamily Γ R α) :
    s.embDomain e = s.mapDomain e := by
  ext b g
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    simp [Finsupp.mapDomain_apply_of_injective e.injective]
  · simp [embDomain_of_notMem_range _ _ hb, Finsupp.mapDomain_of_notMem_range _ _ hb]

/-- Grouping the indices of a summable family does not change its sum. -/
@[simp] theorem hsum_mapDomain (f : α → β) (s : SummableFamily Γ R α) :
    (s.mapDomain f).hsum = s.hsum := by
  ext g
  simp only [coeff_hsum_eq_sum, coeff_mapDomain, coeff_mapDomain_apply]
  simpa only [Finsupp.sum, AddMonoidHom.id_apply, coeff_def] using
    Finsupp.sum_mapDomain_index_addMonoidHom (f := f) (s := s.coeff g) fun _ => .id R

section PowerSeries

variable {Γ R α : Type*} [Semiring Γ] [PartialOrder Γ] [IsStrictOrderedRing Γ] [Semiring R]
variable {f : α → PowerSeries R}

variable (Γ) in
/-- A family of power series, read as a summable family of Hahn series. The hypothesis is that for
each `n` only finitely many of the power series have a nonzero coefficient at `Xⁿ`. -/
noncomputable def ofPowerSeries (f : α → PowerSeries R)
    (hf : ∀ n, {a | PowerSeries.coeff n (f a) ≠ 0}.Finite) : SummableFamily Γ R α where
  toFun a := HahnSeries.ofPowerSeries Γ R (f a)
  isPWO_iUnion_support' := by
    -- All the supports consist of natural numbers.
    refine ((Set.isPWO_of_wellQuasiOrderedLE Set.univ).image_of_monotone
      (Nat.mono_cast (α := Γ))).mono (Set.iUnion_subset fun a g hg => ?_)
    by_contra h
    exact hg (ofPowerSeries_apply_coeff_of_forall_ne (f a) (by simpa using h))
  finite_co_support' g := by
    by_cases hg : ∃ n : ℕ, (n : Γ) = g
    · obtain ⟨n, rfl⟩ := hg
      simpa only [ofPowerSeries_apply_coeff] using hf n
    · simp [ofPowerSeries_apply_coeff_of_forall_ne _ (not_exists.1 hg)]

@[simp] theorem ofPowerSeries_apply (hf : ∀ n, {a | PowerSeries.coeff n (f a) ≠ 0}.Finite) (a : α) :
    ofPowerSeries Γ f hf a = HahnSeries.ofPowerSeries Γ R (f a) :=
  (rfl)

/-- The sum of a summable family of power series is the power series whose coefficients are the
sums of the coefficients of the family. -/
@[simp] theorem hsum_ofPowerSeries (hf : ∀ n, {a | PowerSeries.coeff n (f a) ≠ 0}.Finite) :
    (ofPowerSeries Γ f hf).hsum =
      HahnSeries.ofPowerSeries Γ R (.mk fun n => ∑ᶠ a, PowerSeries.coeff n (f a)) := by
  ext g
  by_cases hg : ∃ n : ℕ, (n : Γ) = g
  · obtain ⟨n, rfl⟩ := hg
    simp [ofPowerSeries_apply_coeff]
  · simp [ofPowerSeries_apply_coeff_of_forall_ne _ (not_exists.1 hg)]

end PowerSeries

end HahnSeries.SummableFamily
