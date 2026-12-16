/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.Factorization
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
public import TauCeti.RingTheory.DedekindDomain.Ideal.Squarefree
public import Mathlib.Data.Finset.Grade

/-!
# Squarefree conductors supported on a set of primes

The indices of Kolyvagin systems are squarefree products of auxiliary primes
(Mazur and Rubin, *Kolyvagin systems*, Chapter 3, and *Controlling Selmer groups in the
higher core rank case*, Definition 4.1). The auxiliary set may be infinite.

`Set.squarefreeConductorOrderIso` identifies finite subsets of the allowed primes with
these ideals ordered by divisibility, the reverse of ideal inclusion. In particular one
can index families by finite sets, use their cardinalities for the number of prime factors,
and still express the edges of the Selmer graph by ideal multiplication.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace Set

variable {R : Type*} [CommRing R]
  {P Q : Set (HeightOneSpectrum R)} {I J : Ideal R} {v w : HeightOneSpectrum R}

/-- The squarefree conductors supported on `P`, including the unit ideal. -/
def squarefreeConductors (P : Set (HeightOneSpectrum R)) : Set (Ideal R) :=
  {I | Squarefree I ∧ ∀ v : HeightOneSpectrum R, v.asIdeal ∣ I → v ∈ P}

theorem mem_squarefreeConductors_iff :
    I ∈ P.squarefreeConductors ↔ Squarefree I ∧
      ∀ v : HeightOneSpectrum R, v.asIdeal ∣ I → v ∈ P := Iff.rfl

/-- Restricting the allowed prime set restricts the conductors. -/
@[gcongr] theorem squarefreeConductors_mono (h : P ⊆ Q) :
    P.squarefreeConductors ⊆ Q.squarefreeConductors :=
  fun _ hI ↦ ⟨hI.1, fun v hv ↦ h (hI.2 v hv)⟩

/-- Every divisor of an allowed conductor is allowed. -/
theorem mem_squarefreeConductors_of_dvd (hJ : J ∈ P.squarefreeConductors) (h : I ∣ J) :
    I ∈ P.squarefreeConductors :=
  ⟨hJ.1.squarefree_of_dvd h, fun v hv ↦ hJ.2 v (hv.trans h)⟩

/-- Primes in an excluded set (for example, the support of a Selmer structure) cannot
divide an allowed conductor. -/
theorem not_dvd_of_mem_squarefreeConductors (hI : I ∈ P.squarefreeConductors)
    (h : Disjoint P Q) (hv : v ∈ Q) : ¬ v.asIdeal ∣ I :=
  fun hd ↦ Set.disjoint_left.mp h (hI.2 v hd) hv

@[simp] theorem top_mem_squarefreeConductors : (⊤ : Ideal R) ∈ P.squarefreeConductors := by
  rw [← Ideal.one_eq_top]
  exact
    ⟨squarefree_one, fun v h ↦
      (v.isPrime.ne_top (Ideal.isUnit_iff.mp (isUnit_of_dvd_one h))).elim⟩

@[simp] theorem sq_asIdeal_notMem_squarefreeConductors :
    v.asIdeal ^ 2 ∉ P.squarefreeConductors := by
  rw [sq]
  exact fun h ↦ v.isPrime.ne_top (Ideal.isUnit_iff.mp (h.1 _ dvd_rfl))

/-- A squarefree conductor is prime to every prime outside the allowed set. -/
theorem mem_squarefreeConductors_iff_isPrimeTo [Nontrivial R] :
    I ∈ P.squarefreeConductors ↔ Squarefree I ∧ Ideal.IsPrimeTo I Pᶜ := by
  refine ⟨fun h ↦ ⟨h.1, Ideal.isPrimeTo_iff.mpr
    ⟨h.1.ne_zero, fun v hv hd ↦ hv (h.2 v hd)⟩⟩, ?_⟩
  exact fun h ↦ ⟨h.1, fun _ hd ↦ Classical.byContradiction fun hv ↦ h.2.not_dvd hv hd⟩

variable [IsDedekindDomain R]

@[simp] theorem asIdeal_mem_squarefreeConductors_iff :
    v.asIdeal ∈ P.squarefreeConductors ↔ v ∈ P := by
  simp [mem_squarefreeConductors_iff_isPrimeTo, v.prime.squarefree]

/-- A product is allowed precisely when its factors are allowed and relatively prime. -/
theorem mul_mem_squarefreeConductors_iff :
    I * J ∈ P.squarefreeConductors ↔
      I ∈ P.squarefreeConductors ∧ J ∈ P.squarefreeConductors ∧ IsRelPrime I J := by
  simp only [mem_squarefreeConductors_iff_isPrimeTo, squarefree_mul_iff, Ideal.isPrimeTo_mul_iff]
  tauto

/-- A step by one prime must use a new prime from the auxiliary set. -/
@[simp] theorem mul_asIdeal_mem_squarefreeConductors_iff :
    I * v.asIdeal ∈ P.squarefreeConductors ↔
      I ∈ P.squarefreeConductors ∧ v ∈ P ∧ ¬ v.asIdeal ∣ I := by
  rw [mul_mem_squarefreeConductors_iff, asIdeal_mem_squarefreeConductors_iff,
    isRelPrime_comm, v.prime.irreducible.isRelPrime_iff_not_dvd]

/-- The finite-set presentation of the conductor index set. -/
theorem mem_squarefreeConductors_iff_exists_finset :
    I ∈ P.squarefreeConductors ↔
      ∃ s : Finset (HeightOneSpectrum R), ↑s ⊆ P ∧ ∏ v ∈ s, v.asIdeal = I := by
  constructor
  · intro h
    have hf := Ideal.finite_factors h.1.ne_zero
    exact ⟨hf.toFinset, fun v hv ↦ h.2 v (hf.mem_toFinset.mp hv),
      Ideal.prod_asIdeal_eq_of_squarefree I h.1 fun _ ↦ hf.mem_toFinset⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨squarefree_prod_asIdeal s, fun _ hv ↦ hs (asIdeal_dvd_prod_asIdeal_iff.mp hv)⟩

@[simp] theorem squarefreeConductors_empty :
    squarefreeConductors (∅ : Set (HeightOneSpectrum R)) = {1} := by
  ext I
  rw [mem_squarefreeConductors_iff_isPrimeTo, compl_empty, Ideal.isPrimeTo_univ_iff,
    ← Ideal.one_eq_top, mem_singleton_iff]
  exact and_iff_right_of_imp (by rintro rfl; exact squarefree_one)

/-- Adjoining a new prime adds exactly the multiples of the old conductors by that prime. -/
theorem squarefreeConductors_insert (hv : v ∉ P) :
    squarefreeConductors (insert v P) =
      P.squarefreeConductors ∪ (· * v.asIdeal) '' P.squarefreeConductors := by
  have restrict {J : Ideal R} (h : J ∈ (insert v P).squarefreeConductors)
      (hd : ¬ v.asIdeal ∣ J) : J ∈ P.squarefreeConductors := by
    rw [mem_squarefreeConductors_iff_isPrimeTo] at h ⊢
    rw [show Pᶜ = insert v (insert v P)ᶜ by ext; simp; grind, Ideal.isPrimeTo_insert_iff]
    exact ⟨h.1, h.2, hd⟩
  ext I
  constructor
  · intro h
    by_cases hd : v.asIdeal ∣ I
    · obtain ⟨J, rfl⟩ := hd
      rw [mul_comm] at h ⊢
      obtain ⟨hJ, -, hn⟩ := mul_asIdeal_mem_squarefreeConductors_iff.mp h
      exact Or.inr ⟨J, restrict hJ hn, rfl⟩
    · exact Or.inl (restrict h hd)
  · rintro (h | ⟨J, hJ, rfl⟩)
    · exact squarefreeConductors_mono (subset_insert _ _) h
    · exact mul_asIdeal_mem_squarefreeConductors_iff.mpr
        ⟨squarefreeConductors_mono (subset_insert _ _) hJ, mem_insert _ _, fun h ↦ hv (hJ.2 v h)⟩

/-- The four conductors supported on two distinct primes. -/
theorem squarefreeConductors_pair (h : v ≠ w) :
    squarefreeConductors {v, w} = {1, v.asIdeal, w.asIdeal, v.asIdeal * w.asIdeal} := by
  rw [squarefreeConductors_insert (by simpa using h),
    ← insert_empty_eq w, squarefreeConductors_insert (notMem_empty _), squarefreeConductors_empty]
  ext I
  simp [mul_comm]
  tauto

open OrderDual

/-- Finite subsets of the auxiliary primes, ordered by inclusion, correspond to
squarefree conductors ordered by divisibility. -/
noncomputable def squarefreeConductorOrderIso (P : Set (HeightOneSpectrum R)) :
    Finset P ≃o (P.squarefreeConductors)ᵒᵈ := by
  classical
  refine OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun s ↦ toDual (⟨∏ p ∈ s, p.val.asIdeal, ?_⟩ : P.squarefreeConductors)) ?_) ?_
  · exact mem_squarefreeConductors_iff_exists_finset.mpr
      ⟨_, s.map_subtype_subset, Finset.prod_map _ _ _⟩
  · intro s t
    rw [toDual_le_toDual, Subtype.mk_le_mk, ← Ideal.dvd_iff_le]
    refine ⟨fun h q hq ↦ asIdeal_dvd_prod_subtype_iff.mp ?_,
      Finset.prod_dvd_prod_of_subset s t _⟩
    exact (asIdeal_dvd_prod_subtype_iff.mpr hq).trans h
  · intro J
    obtain ⟨s, hs, he⟩ := mem_squarefreeConductors_iff_exists_finset.mp (ofDual J).property
    refine ⟨s.subtype (· ∈ P), ofDual.injective (Subtype.ext ?_)⟩
    rw [← Finset.subtype_map_of_mem (p := (· ∈ P)) (fun _ h ↦ hs h), Finset.prod_map] at he
    exact he

@[simp] theorem squarefreeConductorOrderIso_apply (s : Finset P) :
    (ofDual (P.squarefreeConductorOrderIso s)).val = ∏ p ∈ s, p.val.asIdeal := (rfl)

/-- The inverse recovers the prime divisors of the conductor. -/
@[simp] theorem mem_squarefreeConductorOrderIso_symm_iff
    {J : (P.squarefreeConductors)ᵒᵈ} {q : P} :
    q ∈ P.squarefreeConductorOrderIso.symm J ↔ q.val.asIdeal ∣ (ofDual J).val := by
  obtain ⟨s, rfl⟩ := P.squarefreeConductorOrderIso.surjective J
  simp

/-- Covers of indices are precisely the single-prime steps of the Selmer graph. -/
theorem _root_.Finset.covBy_iff_exists_mul_asIdeal {s t : Finset P} :
    s ⋖ t ↔ ∃ q : P, (∏ p ∈ s, p.val.asIdeal) * q.val.asIdeal = ∏ p ∈ t, p.val.asIdeal := by
  classical
  rw [Finset.covBy_iff_exists_insert]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, by rw [Finset.prod_insert hq, mul_comm]⟩
  · rintro ⟨q, h⟩
    have ht := (ofDual (P.squarefreeConductorOrderIso t)).property
    rw [squarefreeConductorOrderIso_apply, ← h, mul_asIdeal_mem_squarefreeConductors_iff,
      asIdeal_dvd_prod_subtype_iff] at ht
    refine ⟨q, ht.2.2, P.squarefreeConductorOrderIso.injective
      (ofDual.injective (Subtype.ext ?_))⟩
    rw [squarefreeConductorOrderIso_apply, squarefreeConductorOrderIso_apply,
      Finset.prod_insert ht.2.2, mul_comm, h]

end Set
