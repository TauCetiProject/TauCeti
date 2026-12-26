/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Extended
public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis.Completion
public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis.Quotient
public import TauCeti.RingTheory.Prismatic.NygaardBasis
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Completing a weighted Frobenius calculation

For the q-divided power algebra, the ideal `I = (p, [p]_q)` used for completion
differs from the ideal `([p]_q)` defining the Nygaard filtration. Only the former
needs to be stable under Frobenius. We extend the semilinear endomorphism, construct
the topological basis, and compute the graded image as a closed span in the reduction.

This is the passage from the algebraic calculation in Bhatt and Scholze, *Prisms and
prismatic cohomology*, equation (10), to the topological one of Lemma 12.7.
-/

public section

open Ideal Filter AdicCompletion

variable {A B ι : Type*} [CommRing A] [CommRing B] [Algebra A B] {I : Ideal A} {d : A}

/-- A scalar with continuous division on its image generates a closed ideal in
an adically complete ring. The precision required to divide can depend on the
desired output precision. -/
theorem IsHausdorff.quotient_span_singleton_of_continuous_division [IsAdicComplete I A]
    (hdiv : ∀ k : ℕ, ∃ l : ℕ, ∀ a, d * a ∈ I ^ l → a ∈ I ^ k) :
    IsHausdorff I (A ⧸ span {d}) := by
  rw [← IsHausdorff.map_algebraMap_iff (S := A ⧸ span {d})]
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy (n : ℕ) : ∃ a : A, y - d * a ∈ I ^ n := by
    have h := hx n
    rw [SModEq.zero, smul_eq_mul, mul_top, ← Ideal.map_pow,
      Ideal.Quotient.algebraMap_eq, mem_quotient_iff_mem_sup, Submodule.mem_sup] at h
    obtain ⟨t, ht, s, hs, he⟩ := h
    obtain ⟨a, ha⟩ := mem_span_singleton.mp hs
    exact ⟨a, by rwa [← he, ← ha, add_sub_cancel_right]⟩
  choose a ha using hy
  have hc (n : ℕ) : ∃ l, ∀ k, l ≤ k → a k - a l ∈ I ^ n • (⊤ : Submodule A A) := by
    obtain ⟨l, hl⟩ := hdiv n
    refine ⟨l, fun k hk ↦ ?_⟩
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    apply hl
    rw [mul_sub]
    simpa only [sub_sub_sub_cancel_left] using sub_mem (ha l) (Ideal.pow_le_pow_right hk (ha k))
  obtain ⟨z, hz⟩ := IsPrecomplete.exists_eventually_sub_mem hc
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
  refine ⟨z, (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_⟩
  obtain ⟨k, hk, hk'⟩ := ((eventually_ge_atTop n).and (hz n)).exists
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at hk'
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, ← sub_add_sub_cancel _ (d * a k),
    ← mul_sub]
  exact add_mem (Ideal.pow_le_pow_right hk (ha k)) (Ideal.mul_mem_left _ _ hk')

/-- If division by a scalar on its image is continuous in the coefficient ring, then
reduction by that scalar preserves adic separatedness of a complete algebra with a
topological basis. -/
theorem TauCeti.AdicBasis.isHausdorff_reduction (c : TauCeti.AdicBasis ι I B)
    [IsAdicComplete I B] [IsAdicComplete I A]
    (hdiv : ∀ k : ℕ, ∃ l : ℕ, ∀ a, d * a ∈ I ^ l → a ∈ I ^ k) :
    IsHausdorff I (B ⧸ span {algebraMap A B d}) := by
  have := IsHausdorff.quotient_span_singleton_of_continuous_division hdiv
  refine ⟨fun y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hc : ∀ i, d ∣ c.coord i x := by
    intro i
    refine (c.mk_mem_closedSpan_iff (d := d) ∅ x).mp ?_ i (Set.notMem_empty _)
    exact fun k ↦ Submodule.mem_sup_right (SModEq.zero.mp (hy k))
  obtain ⟨z, hz⟩ := (c.exists_mul_coord_iff hdiv (fun _ ↦ d) (fun _ ↦ dvd_refl _) x).mpr hc
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
  refine ⟨z, c.eq_of_forall_coord_eq fun i ↦ ?_⟩
  rw [← Algebra.smul_def, map_smul, smul_eq_mul, hz]

namespace TauCeti.Prismatic.Nygaard

variable {φ : A ≃+* A} {Φ : B →+* B}
  (hφ : ∀ a, Φ (algebraMap A B a) = algebraMap A B (φ a))
  (hle : I.map φ ≤ I)

local notation "J" => I.map (algebraMap A B)
local notation "C" => AdicCompletion J B
local notation "ιB" => algebraMap B C

include hφ hle in
private theorem map_le_comap_extension : J ≤ (J).comap Φ := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map,
    show Φ.comp (algebraMap A B) = (algebraMap A B).comp φ.toRingHom from RingHom.ext hφ,
    ← Ideal.map_map]
  exact Ideal.map_mono hle

/-- Extend a semilinear ring endomorphism to the completion along the extended ideal. -/
noncomputable def extension : C →+* C :=
  (mapₐ Φ.toIntAlgHom (map_le_comap_extension hφ hle)).toRingHom

@[simp]
theorem extension_algebraMap (x : B) : extension hφ hle (ιB x) = ιB (Φ x) :=
  mapₐ_of Φ.toIntAlgHom (map_le_comap_extension hφ hle) x

/-- The extended endomorphism still acts on scalars by the base automorphism. -/
theorem extension_algebraMap_base (a : A) :
    extension hφ hle (algebraMap A C a) = algebraMap A C (φ a) := by
  rw [IsScalarTower.algebraMap_apply A B C, extension_algebraMap, hφ,
    ← IsScalarTower.algebraMap_apply]

variable (b : Module.Basis ι A B) (hI : I.FG) [IsAdicComplete I A]

/-- The original basis in the completed algebra, with its completed coordinates. -/
noncomputable def extendedBasis : AdicBasis ι I C :=
  (b.adicBasis hI).map (mapAlgebraMapLinearEquiv I B B)

@[simp]
theorem extendedBasis_b (i : ι) :
    (extendedBasis b hI).b i = ιB (b i) := by
  rw [extendedBasis, AdicBasis.map_b, Module.Basis.adicBasis_b, mapAlgebraMapLinearEquiv_of]
  rfl

@[simp]
theorem extendedBasis_coord_algebraMap (i : ι) (x : B) :
    (extendedBasis b hI).coord i (ιB x) = b.repr x i := by
  change (extendedBasis b hI).coord i (of J B x) = _
  rw [extendedBasis, AdicBasis.map_coord_apply, mapAlgebraMapLinearEquiv_symm_of,
    Module.Basis.adicBasis_coord, Module.Basis.adicCompletionCoord_of]

variable {σ : Equiv.Perm ι} {w : ι → ℕ}
  (hΦ : ∀ i, ∃ u : Aˣ, Φ (b i) = ((u : A) * d ^ w i) • b (σ i))
  (hdiv : ∀ k : ℕ, ∃ l : ℕ, ∀ a, d * a ∈ I ^ l → a ∈ I ^ k)

include hΦ in
/-- Extension preserves the permutation, the weights and the scalar units. -/
theorem extension_basis (i : ι) :
    ∃ u : Aˣ, extension hφ hle ((extendedBasis b hI).b i) =
      ((u : A) * d ^ w i) • (extendedBasis b hI).b (σ i) := by
  obtain ⟨u, hu⟩ := hΦ i
  refine ⟨u, ?_⟩
  rw [extendedBasis_b, extension_algebraMap, hu, extendedBasis_b, Algebra.smul_def,
    map_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply A B C]

omit [IsAdicComplete I A] in
include hI in
private theorem complete : IsAdicComplete I C :=
  (IsAdicComplete.map_algebraMap_iff I C (S := B)).mp
    (AdicCompletion.isAdicComplete (hI.map _))

include hI hΦ hdiv in
/-- The completed Nygaard step is the completed sum with the indicated scalar on
each basis line. In particular the divided coefficients still tend to zero. -/
theorem mem_fil_extension_iff {r : ℕ} (hinv : I ^ r ≤ I.map φ) {n : ℕ} {x : C} :
    x ∈ fil (extension hφ hle) (span {algebraMap A C d}) n ↔
      ∃! z, ∀ i, (extendedBasis b hI).coord i x =
        φ.symm d ^ (n - w i) * (extendedBasis b hI).coord i z := by
  have := complete (B := B) hI
  exact mem_fil_iff_existsUnique_coord (extendedBasis b hI) (extension_algebraMap_base hφ hle)
    hdiv (extension_basis hφ hle b hI hΦ) (φ.apply_symm_apply d) hle hinv

include hI hΦ hdiv in
/-- The graded divided Frobenius on the completed algebra has image the adically
closed span of the reductions of the permuted basis vectors of source weight at most
`n`. Here the completion ideal may differ from the prism ideal. -/
theorem range_grDividedFrobenius_extension {r : ℕ} (hinv : I ^ r ≤ I.map φ)
    (hD : IsRegular (algebraMap A C d)) (n : ℕ) :
    let π := Ideal.Quotient.mk (span {algebraMap A C d})
    Set.range (grDividedFrobenius (extension hφ hle) hD n) =
      (↑(⨅ k : ℕ, Submodule.span A ((fun i ↦ π (ιB (b i))) '' (σ '' {i | w i ≤ n})) ⊔
        I ^ k • (⊤ : Submodule A (C ⧸ span {algebraMap A C d}))) :
          Set (C ⧸ span {algebraMap A C d})) := by
  have := complete (B := B) hI
  have := IsHausdorff.quotient_span_singleton_of_continuous_division hdiv
  intro π
  ext y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [mk_mem_range_grDividedFrobenius_iff_forall_coord (extendedBasis b hI)
    (extension_algebraMap_base hφ hle) hdiv (extension_basis hφ hle b hI hΦ) hinv,
    SetLike.mem_coe, Submodule.mem_iInf]
  have h := (extendedBasis b hI).mk_mem_closedSpan_iff (d := d) (σ '' {i | w i ≤ n}) x
  simp only [extendedBasis_b] at h
  refine Iff.trans ?_ h.symm
  rw [σ.surjective.forall (p := fun i ↦ i ∉ σ '' {i | w i ≤ n} →
    d ∣ (extendedBasis b hI).coord i x)]
  simp

end TauCeti.Prismatic.Nygaard
