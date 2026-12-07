/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Fractional ideals spanned by the coordinates of a vector

Let `A` be a domain with fraction field `K`. A vector `v ∈ K^ι` spans the fractional ideal
`spanFinset A univ v = ∑ᵢ A vᵢ`. Rescaling `v` by `t ∈ K` multiplies this ideal by the principal
ideal `(t)`, a matrix with entries in `A` can only shrink it, and so an element of `GL(ι, A)` does
not change it. When the ideal `𝔟` spanned by `v ∈ K²` is invertible, for instance when `A` is a
Dedekind domain and `v ≠ 0`, there is a Bézout identity `1 = a₀ v₀ + a₁ v₁` with coefficients in
`𝔟⁻¹`.

## Main results

* `FractionalIdeal.spanFinset_smul`: rescaling a family of generators rescales the fractional
  ideal they span.
* `FractionalIdeal.spanFinset_univ_map_smul`: an element of `GL(ι, A)` does not change the
  fractional ideal spanned by the coordinates of a vector.
* `FractionalIdeal.spanFinset_univ_algebraMap_pair`: the vector `(a, b)` of elements of `A` spans
  the image of the ideal `(a, b)`.
* `FractionalIdeal.exists_mem_inv_mul_add_mul_eq_one`: the Bézout identity over an invertible
  fractional ideal spanned by a vector of `K²`.
-/

public section

open Matrix
open scoped nonZeroDivisors

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]

namespace FractionalIdeal

/-- Each generator lies in the fractional ideal spanned by the family. -/
theorem mem_spanFinset_of_mem {ι : Type*} {s : Finset ι} (f : ι → K) {i : ι} (hi : i ∈ s) :
    f i ∈ spanFinset A s f := by
  rw [← mem_coeToSubmodule, coeToSubmodule_spanFinset]
  exact Submodule.subset_span ⟨i, Finset.mem_coe.2 hi, rfl⟩

/-- Rescaling a family of generators rescales the fractional ideal they span. -/
theorem spanFinset_smul {ι : Type*} (s : Finset ι) (t : K) (f : ι → K) :
    spanFinset A s (t • f) = spanSingleton A⁰ t * spanFinset A s f := by
  rw [← coeToSubmodule_inj, coeToSubmodule_mul, coeToSubmodule_spanSingleton,
    coeToSubmodule_spanFinset, coeToSubmodule_spanFinset, Submodule.span_mul_span,
    Set.singleton_mul, Set.image_image]
  simp only [Pi.smul_apply, smul_eq_mul]

/-- The coordinates of a nonzero vector span a nonzero fractional ideal. -/
theorem spanFinset_univ_ne_zero {ι : Type*} [Fintype ι] {v : ι → K} (hv : v ≠ 0) :
    spanFinset A Finset.univ v ≠ 0 :=
  spanFinset_ne_zero.2 <| by simpa using Function.ne_iff.1 hv

/-- An `A`-integral matrix sends a vector into the fractional ideal spanned by its coordinates. -/
theorem spanFinset_univ_mulVec_le {ι : Type*} [Fintype ι] (M : Matrix ι ι A)
    (v : ι → K) : spanFinset A Finset.univ (M.map (algebraMap A K) *ᵥ v) ≤
      spanFinset A Finset.univ v := by
  rw [← coeToSubmodule_le_coeToSubmodule, coeToSubmodule_spanFinset, coeToSubmodule_spanFinset,
    Submodule.span_le]
  rintro _ ⟨i, -, rfl⟩
  simp only [mulVec, dotProduct, map_apply, ← Algebra.smul_def]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (mem_spanFinset_of_mem v (Finset.mem_univ j))

/-- An element of `GL(ι, A)` does not change the fractional ideal spanned by the coordinates of
a vector. -/
@[simp]
theorem spanFinset_univ_map_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (g : GL ι A)
    (v : ι → K) :
    spanFinset A Finset.univ (GeneralLinearGroup.map (algebraMap A K) g • v) =
      spanFinset A Finset.univ v := by
  have key (h : GL ι A) (w : ι → K) :
      spanFinset A Finset.univ (GeneralLinearGroup.map (algebraMap A K) h • w) ≤
        spanFinset A Finset.univ w := by
    rw [Units.smul_def, smul_eq_mulVec, GeneralLinearGroup.val_map_apply]
    exact spanFinset_univ_mulVec_le _ w
  refine (key g v).antisymm ?_
  calc spanFinset A Finset.univ v
      = spanFinset A Finset.univ (GeneralLinearGroup.map (algebraMap A K) g⁻¹ •
          GeneralLinearGroup.map (algebraMap A K) g • v) := by
        rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    _ ≤ _ := key _ _

/-- The vector `(a, b)` of images of elements of `A` spans the image of the ideal `(a, b)`. -/
theorem spanFinset_univ_algebraMap_pair (a b : A) :
    spanFinset A Finset.univ ![algebraMap A K a, algebraMap A K b] =
      ((Ideal.span {a, b} : Ideal A) : FractionalIdeal A⁰ K) := by
  rw [← coeToSubmodule_inj, coeToSubmodule_spanFinset, coeToSubmodule_coeIdeal,
    IsLocalization.coeSubmodule_span]
  congr 1
  ext
  simp [or_comm]

/-- **Bézout over a fractional ideal.** If the fractional ideal `𝔟` spanned by the coordinates of
`v ∈ K²` is invertible, then `1 = a₀ v₀ + a₁ v₁` for some `a₀, a₁ ∈ 𝔟⁻¹`. -/
theorem exists_mem_inv_mul_add_mul_eq_one [IsDomain A] {v : Fin 2 → K}
    (hv : IsUnit (spanFinset A Finset.univ v)) :
    ∃ a : Fin 2 → K, (∀ i, a i ∈ (spanFinset A Finset.univ v)⁻¹) ∧
      a 0 * v 0 + a 1 * v 1 = 1 := by
  have h1 : (1 : K) ∈ (spanFinset A Finset.univ v)⁻¹ * spanFinset A Finset.univ v := by
    rw [mul_comm, (mul_inv_cancel_iff_isUnit K).2 hv]
    exact one_mem_one _
  have hspan : (spanFinset A Finset.univ v : Submodule A K) = .span A {v 0} ⊔ .span A {v 1} := by
    rw [coeToSubmodule_spanFinset, ← Submodule.span_insert]
    congr 1
    ext
    simp [Fin.exists_fin_two, eq_comm]
  rw [← mem_coeToSubmodule, coeToSubmodule_mul, hspan, Submodule.mul_sup, Submodule.mem_sup] at h1
  obtain ⟨_, h0, _, h1, hsum⟩ := h1
  obtain ⟨a₀, ha₀, rfl⟩ := Submodule.mem_mul_span_singleton.1 h0
  obtain ⟨a₁, ha₁, rfl⟩ := Submodule.mem_mul_span_singleton.1 h1
  refine ⟨![a₀, a₁], fun i ↦ ?_, by simpa using hsum⟩
  fin_cases i
  exacts [ha₀, ha₁]

end FractionalIdeal
