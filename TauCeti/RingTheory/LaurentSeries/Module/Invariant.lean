/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Invariant
import TauCeti.RingTheory.HahnSeries.Multiplication

/-!
# Invariant submodules of module-valued Laurent series

A family of diagonal operators separates degrees if for each pair of distinct
degrees some operator has eigenvalues differing by a unit. Membership in the
closure of an invariant submodule can then be checked one coefficient at a time.
-/

public section

open TauCeti.HahnModule HahnSeries

namespace HahnModule

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (P : Submodule R (HahnModule ℤ R V))

variable {ι : Type*} {T : ι → Module.End R (HahnModule ℤ R V)} {μ : ℤ → ι → R}
  (hT : ∀ i x k, ((of R).symm (T i x)).coeff k = μ k i • ((of R).symm x).coeff k)
  (hP : ∀ i, Set.MapsTo (T i) P P)

include hT hP in
/-- Each homogeneous term of a finite truncation belongs to the image of the
invariant submodule whenever the truncation does. Only degrees in the window
from the order of the series up to the cutoff need to be separated. -/
theorem single_mem_sup_lattice_of_invariant (x : HahnModule ℤ R V) (b : ℤ)
    (hμ : (Set.Ico ((of R).symm x).order b).Pairwise fun j k ↦ ∃ i, IsUnit (μ j i - μ k i))
    (hx : x ∈ P ⊔ lattice R V b) (k : ℤ) :
    of R (single k (((of R).symm x).coeff k)) ∈ P ⊔ lattice R V b := by
  by_cases hk : k ∈ Finset.Ico ((of R).symm x).order b
  · have hs (i : ι) : Set.MapsTo (T i) (P ⊔ lattice R V b : Submodule R _)
        (P ⊔ lattice R V b : Submodule R _) := by
      refine Module.End.invtSubmodule.sup_mem (f := T i) (p := P) (q := lattice R V b) (hP i) ?_
      intro v hv
      apply (mem_lattice_iff R V).mpr
      intro n hn
      rw [hT, (mem_lattice_iff R V).mp hv n hn, smul_zero]
    have hsum := (P ⊔ lattice R V b).sub_mem hx
      (Submodule.mem_sup_right (x.sub_sum_single_mem_lattice b))
    rw [sub_sub_cancel] at hsum
    refine (P ⊔ lattice R V b).mem_of_sum_mem_iInf_eigenspace_of_isUnit_sub hs
      (g := μ) (by simpa using hμ) ?_ hsum hk
    intro j _
    refine (Submodule.mem_iInf _).mpr fun i ↦ Module.End.mem_eigenspace_iff.mpr ?_
    apply (of R).symm.injective
    ext n
    rw [hT, Equiv.symm_apply_apply]
    rw [of_symm_smul', HahnSeries.coeff_smul, Equiv.symm_apply_apply]
    by_cases hn : n = j
    · rw [hn]
    · rw [coeff_single_of_ne hn, smul_zero, smul_zero]
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
  rcases hk with h|h
  · simp [coeff_eq_zero_of_lt_order h]
  · exact Submodule.mem_sup_right (of_single_mem_lattice R V h _)

variable (hμ : Pairwise fun j k ↦ ∃ i, IsUnit (μ j i - μ k i))

include hT hP hμ in
/-- Each coefficient may be realized by a different member of the submodule. -/
theorem mem_closure_iff_forall_exists_coeff_of_invariant (x : HahnModule ℤ R V) :
    x ∈ closure (P : Set (HahnModule ℤ R V)) ↔
      ∀ k : ℤ, ∃ y ∈ P, ((of R).symm y).coeff k = ((of R).symm x).coeff k := by
  rw [mem_closure_iff_forall_mem_sup_lattice]
  constructor
  · intro h k
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (h (k + 1))
    refine ⟨y, hy, ?_⟩
    rw [of_symm_add, coeff_add, (mem_lattice_iff R V).mp hz k (by omega), add_zero]
  · intro h b
    have hs (k : ℤ) :
        of R (single k (((of R).symm x).coeff k)) ∈ P ⊔ lattice R V b := by
      obtain ⟨y, hy, he⟩ := h k
      rw [← he]
      exact single_mem_sup_lattice_of_invariant P hT hP y b
        (fun _ _ _ _ hne ↦ hμ hne) (Submodule.mem_sup_left hy) k
    have hx := Submodule.mem_sup_right (S := P) (x.sub_sum_single_mem_lattice b)
    simpa using (P ⊔ lattice R V b).add_mem hx
      ((P ⊔ lattice R V b).sum_mem (t := Finset.Ico ((of R).symm x).order b) fun k _ ↦ hs k)

include hT hP hμ in
/-- For closed invariant submodules, membership can be tested degree by degree. -/
theorem mem_iff_forall_exists_coeff_of_invariant
    (hc : IsClosed (P : Set (HahnModule ℤ R V))) (x : HahnModule ℤ R V) :
    x ∈ P ↔ ∀ k : ℤ, ∃ y ∈ P, ((of R).symm y).coeff k = ((of R).symm x).coeff k := by
  simpa only [hc.closure_eq, SetLike.mem_coe] using
    mem_closure_iff_forall_exists_coeff_of_invariant P hT hP hμ x

include hT hP hμ in
/-- Under separation, a closed invariant submodule contains a series exactly
when it contains all its homogeneous terms. -/
theorem mem_iff_forall_single_of_invariant
    (hc : IsClosed (P : Set (HahnModule ℤ R V))) (x : HahnModule ℤ R V) :
    x ∈ P ↔ ∀ k : ℤ, of R (single k (((of R).symm x).coeff k)) ∈ P := by
  constructor
  · intro hx k
    change _ ∈ (P : Set (HahnModule ℤ R V))
    rw [← hc.closure_eq, mem_closure_iff_forall_mem_sup_lattice]
    exact fun b ↦ single_mem_sup_lattice_of_invariant P hT hP x b
      (fun _ _ _ _ hne ↦ hμ hne) (Submodule.mem_sup_left hx) k
  · intro h
    refine (mem_iff_forall_exists_coeff_of_invariant P hT hP hμ hc x).mpr fun k ↦ ?_
    exact ⟨_, h k, by rw [Equiv.symm_apply_apply, coeff_single_same]⟩

include hT hP hμ in
/-- Every diagonal operator preserves a closed invariant submodule as soon as the
original family separates the degrees. The new scalars need not be units. -/
theorem mem_of_coeff_eq_smul_of_invariant
    (hc : IsClosed (P : Set (HahnModule ℤ R V))) {x y : HahnModule ℤ R V} (hx : x ∈ P)
    (h : ∀ k : ℤ, ∃ r : R, ((of R).symm y).coeff k = r • ((of R).symm x).coeff k) :
    y ∈ P := by
  refine (mem_iff_forall_exists_coeff_of_invariant P hT hP hμ hc y).mpr fun k ↦ ?_
  obtain ⟨r, hr⟩ := h k
  refine ⟨r • x, P.smul_mem r hx, ?_⟩
  rw [of_symm_smul', HahnSeries.coeff_smul, hr]

end HahnModule
