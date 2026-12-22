/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.CosetDecomposition
public import TauCeti.Topology.LocallyConstant.CompactSupport
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Coset expansions of test functions on the finite adeles

Let `R` be a Dedekind domain with fraction field `K`, `𝔸_f` its finite adeles and `Ô` the
integral finite adeles. The adelic ideals `t Ô`, for finite ideles `t`, form a basis of
neighbourhoods of `0`
(`IsDedekindDomain.FiniteAdeleRing.exists_finiteAdelicIdeal_subset_of_mem_nhds_zero`). So a
locally constant compactly supported function on `𝔸_f`, which is invariant under translation by an
open subgroup, is invariant under translation by some `t Ô`
(`IsDedekindDomain.FiniteAdeleRing.exists_finiteAdelicIdeal_forall_add_eq`), and is then a finite
sum of indicators of cosets of `t Ô` with coefficients its values
(`IsDedekindDomain.FiniteAdeleRing.exists_eq_sum_indicator_finiteAdelicIdeal`). In the same way
a locally constant compactly supported function on `𝔸_f^ι`, for a finite type `ι`, is a finite sum
of products `∏ᵢ 1_{yᵢ + tᵢ Ô} (xᵢ)` of coset indicators, with coefficients its values
(`IsDedekindDomain.FiniteAdeleRing.exists_eq_sum_prod_indicator_finiteAdelicIdeal`).

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §3.2.
-/

public section
noncomputable section

open Function Set

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **A test function on the finite adeles has an adelic ideal of periods.** A locally constant
compactly supported function on the finite adeles is invariant under translation by `t Ô` for some
finite idele `t`. -/
theorem exists_finiteAdelicIdeal_forall_add_eq {M : Type*} [Zero M] {g : FiniteAdeleRing R K → M}
    (hg : IsLocallyConstant g) (hgc : HasCompactSupport g) :
    ∃ t : (FiniteAdeleRing R K)ˣ, ∀ u ∈ finiteAdelicIdeal (toFractionalIdeal t), ∀ x,
      g (x + u) = g x := by
  have hopen := TauCeti.isOpen_addRightTranslationStabilizer_of_hasCompactSupport hg hgc
  obtain ⟨t, ht⟩ := exists_finiteAdelicIdeal_subset_of_mem_nhds_zero
    (hopen.mem_nhds (zero_mem (TauCeti.addRightTranslationStabilizer g)))
  exact ⟨t, fun u hu ↦ TauCeti.mem_addRightTranslationStabilizer.mp (ht hu)⟩

open scoped Classical in
/-- **Coset expansion of a test function on the finite adeles.** A locally constant compactly
supported function on the finite adeles is a finite sum of indicators of cosets `y + t Ô` of one
adelic ideal, with coefficients its values. -/
theorem exists_eq_sum_indicator_finiteAdelicIdeal {M : Type*} [AddCommMonoid M]
    {g : FiniteAdeleRing R K → M} (hg : IsLocallyConstant g) (hgc : HasCompactSupport g) :
    ∃ (t : (FiniteAdeleRing R K)ˣ) (s : Finset (FiniteAdeleRing R K)), ∀ x, g x = ∑ y ∈ s,
      (finiteAdelicIdeal (toFractionalIdeal t) : Set (FiniteAdeleRing R K)).indicator
        (fun _ ↦ g y) (x - y) := by
  obtain ⟨t, ht⟩ := exists_finiteAdelicIdeal_forall_add_eq hg hgc
  let H : OpenAddSubgroup (FiniteAdeleRing R K) :=
    ⟨(finiteAdelicIdeal (toFractionalIdeal t)).toAddSubgroup, isOpen_finiteAdelicIdeal _⟩
  have hsupp : IsCompact (support g) :=
    (LocallyConstant.hasCompactSupport_iff_isCompact_support (f := ⟨g, hg⟩)).mp hgc
  obtain ⟨s, -, -, hs⟩ := H.exists_eq_sum_indicator_sub_mem (fun x _ u hu ↦ ht u hu x)
    (ContinuousMap.id _) (fun x ↦ by simp [H]) (by simpa using hsupp)
  -- Membership in `H` is membership in `t Ô`, by definition of `H`.
  have hH (z : FiniteAdeleRing R K) : z ∈ H ↔ z ∈ finiteAdelicIdeal (toFractionalIdeal t) :=
    Iff.rfl
  refine ⟨t, s, fun x ↦ (hs x).trans (Finset.sum_congr rfl fun y _ ↦ ?_)⟩
  simp only [hH, Set.indicator_apply, SetLike.mem_coe]

/-- **Coset expansion of a test function on `𝔸_f^ι`.** A locally constant compactly supported
function on `𝔸_f^ι` is a finite sum of products `∏ᵢ 1_{yᵢ + tᵢ Ô} (xᵢ)` of indicators of cosets of
adelic ideals, with coefficients its values. -/
theorem exists_eq_sum_prod_indicator_finiteAdelicIdeal {ι M : Type*} [Fintype ι] [CommSemiring M]
    {g : (ι → FiniteAdeleRing R K) → M} (hg : IsLocallyConstant g) (hgc : HasCompactSupport g) :
    ∃ (t : ι → (FiniteAdeleRing R K)ˣ) (s : Finset (ι → FiniteAdeleRing R K)), ∀ x,
      g x = ∑ y ∈ s, g y * ∏ i,
        (finiteAdelicIdeal (toFractionalIdeal (t i)) : Set (FiniteAdeleRing R K)).indicator 1
          (x i - y i) := by
  have hmem : (TauCeti.addRightTranslationStabilizer g : Set (ι → FiniteAdeleRing R K)) ∈
      nhds 0 :=
    (TauCeti.isOpen_addRightTranslationStabilizer_of_hasCompactSupport hg hgc).mem_nhds
      (zero_mem _)
  rw [nhds_pi, Filter.mem_pi] at hmem
  obtain ⟨I, -, U, hU, hIU⟩ := hmem
  choose t ht using fun i ↦ exists_finiteAdelicIdeal_subset_of_mem_nhds_zero (hU i)
  let S (i : ι) : AddSubgroup (FiniteAdeleRing R K) :=
    (finiteAdelicIdeal (toFractionalIdeal (t i))).toAddSubgroup
  let H : OpenAddSubgroup (ι → FiniteAdeleRing R K) :=
    ⟨AddSubgroup.pi univ S, by
      convert isOpen_set_pi finite_univ fun i _ ↦
        isOpen_finiteAdelicIdeal (toFractionalIdeal (t i)) using 1
      ext z
      simp [AddSubgroup.mem_pi, S]⟩
  have hH (z : ι → FiniteAdeleRing R K) : z ∈ H ↔ ∀ i, z i ∈ S i := by
    rw [← OpenAddSubgroup.mem_toAddSubgroup]
    simp [H, AddSubgroup.mem_pi]
  have hper (x : ι → FiniteAdeleRing R K) (u : ι → FiniteAdeleRing R K) (hu : u ∈ H) :
      g (x + u) = g x :=
    TauCeti.mem_addRightTranslationStabilizer.mp (hIU fun i _ ↦ ht i ((hH u).1 hu i)) x
  have hsupp : IsCompact (support g) :=
    (LocallyConstant.hasCompactSupport_iff_isCompact_support (f := ⟨g, hg⟩)).mp hgc
  obtain ⟨s, -, -, hs⟩ := H.exists_eq_sum_indicator_sub_mem (fun x _ u hu ↦ hper x u hu)
    (ContinuousMap.id _) (fun x ↦ by simp) (by simpa using hsupp)
  refine ⟨t, s, fun x ↦ (hs x).trans (Finset.sum_congr rfl fun y _ ↦ ?_)⟩
  split_ifs with hxy
  · rw [Finset.prod_eq_one fun i _ ↦ indicator_of_mem ((hH _).1 hxy i) _, mul_one]
  · obtain ⟨i, hi⟩ := not_forall.1 fun h ↦ hxy ((hH _).2 h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), mul_zero]

end IsDedekindDomain.FiniteAdeleRing
