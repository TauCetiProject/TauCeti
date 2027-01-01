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

A summable family can also be pushed forward along a map with finite fibres, summing its members
over each fibre, `HahnSeries.SummableFamily.mapDomain`; this does not change its sum
(`HahnSeries.SummableFamily.hsum_mapDomain`).

It also reads a family of power series as a family of Hahn series,
`HahnSeries.SummableFamily.ofPowerSeries`. The family is summable when for each `n` only finitely
many of the power series have a nonzero coefficient at `Xⁿ`, and its sum is computed coefficient by
coefficient (`HahnSeries.SummableFamily.hsum_ofPowerSeries`).

## References

* C. Defant, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0). `HahnSeries.SummableFamily.ofPowerSeries`
  and its sum generalize the summable family constructed in the proof of
  `EnumerativeCombinatorics.exists_summableFamily_wordsOver_ringInverse_one_sub_X_smul` in
  `EnumerativeCombinatorics/NoncommutativeSeries/LaurentPolynomialPowers.lean`.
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

section MapDomain

variable {γ : Type*}

/-- The push-forward of a summable family along a map `f` with finite fibres: its member at `c` is
the sum of the members of `s` over the fibre of `f` at `c`. -/
noncomputable def mapDomain (s : SummableFamily Γ R α) (f : α → γ)
    (hf : ∀ c, (f ⁻¹' {c}).Finite) : SummableFamily Γ R γ where
  toFun c := ∑ a ∈ (hf c).toFinset, s a
  isPWO_iUnion_support' := s.isPWO_iUnion_support.mono <| Set.iUnion_subset fun c g hg => by
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero <| by
      rwa [HahnSeries.mem_support, HahnSeries.coeff_sum] at hg
    exact Set.mem_iUnion.2 ⟨a, ha⟩
  finite_co_support' g := ((s.finite_co_support g).image f).subset fun c hc => by
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero <| by
      rwa [Set.mem_ofPred_eq, HahnSeries.coeff_sum] at hc
    exact ⟨a, hne, by simpa using ha⟩

/-- The member of the push-forward at `c` is the sum over any finite set that is the fibre at `c`.
-/
theorem mapDomain_apply (s : SummableFamily Γ R α) {f : α → γ} (hf : ∀ c, (f ⁻¹' {c}).Finite)
    {c : γ} {t : Finset α} (ht : ∀ a, a ∈ t ↔ f a = c) : s.mapDomain f hf c = ∑ a ∈ t, s a := by
  refine Finset.sum_congr (Finset.ext fun a => ?_) fun _ _ => rfl
  simp [ht]

/-- The coefficients of the push-forward of a summable family are the push-forwards of its
coefficients. -/
theorem coeff_mapDomain (s : SummableFamily Γ R α) {f : α → γ} (hf : ∀ c, (f ⁻¹' {c}).Finite)
    (g : Γ) : (s.mapDomain f hf).coeff g = Finsupp.mapDomain f (s.coeff g) := by
  ext c
  rw [coeff_def, Finsupp.mapDomain_apply_eq_finsum,
    finsum_cond_eq_sum_of_cond_iff _ (t := (hf c).toFinset) fun _ => by simp]
  exact HahnSeries.coeff_sum g

/-- Pushing a summable family forward along a map with finite fibres does not change its sum. -/
@[simp] theorem hsum_mapDomain (s : SummableFamily Γ R α) {f : α → γ}
    (hf : ∀ c, (f ⁻¹' {c}).Finite) : (s.mapDomain f hf).hsum = s.hsum := by
  ext g
  simp only [coeff_hsum_eq_sum, ← coeff_def, coeff_mapDomain]
  exact Finsupp.sum_mapDomain_index (h := fun _ x => x) (fun _ => rfl) fun _ _ _ => rfl

end MapDomain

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
