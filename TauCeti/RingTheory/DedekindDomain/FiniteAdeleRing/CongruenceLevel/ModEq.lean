/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ModEq

/-!
# Scaled integrality on a principal level of a principal ideal

For `r` in a Dedekind domain `R`, an element `g` of the principal level `K(rR)` of `GL_n(𝔸_f)` has
`r⁻¹ (g - 1)` integral
(`IsDedekindDomain.FiniteAdeleRing.algebraMap_inv_mul_sub_one_mem_of_mem_principalLevel`). This is
the congruence `g ≡ 1` in the form `IsDedekindDomain.FiniteAdeleRing.modEq_iff_inv_mul_mem` when
`r ≠ 0`. For `r = 0`, the scaled matrix is zero by `inv_zero`, so its entries are integral.

The statement holds entry by entry: a matrix of `GL_n(Ô)` whose `(i, j)` entry is congruent to that
of `1` modulo `r` has an integral `(i, j)` entry in `r⁻¹ (g - 1)`
(`IsDedekindDomain.FiniteAdeleRing.algebraMap_inv_mul_integralGL_sub_one_mem`). This form also
serves levels that constrain only some of the entries.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K n : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Fintype n] [DecidableEq n]

/-- If the `(i, j)` entry of `g ∈ GL_n(Ô)` is congruent to that of `1` modulo `r`, then the
`(i, j)` entry of `r⁻¹ (g - 1)` is integral. -/
theorem algebraMap_inv_mul_integralGL_sub_one_mem {r : R}
    {g : Matrix.GeneralLinearGroup n (integralAdeles R K)} {i j : n}
    (hg : (g : Matrix n n (integralAdeles R K)) i j - (1 : Matrix n n (integralAdeles R K)) i j ∈
      completedIdeal K (Ideal.span {r})) :
    algebraMap K (FiniteAdeleRing R K) (algebraMap R K r)⁻¹ *
      ((integralGL K n g : Matrix n n (FiniteAdeleRing R K)) - 1) i j ∈ integralAdeles R K := by
  rcases eq_or_ne r 0 with rfl | h0
  · rw [map_zero, inv_zero, map_zero, zero_mul]
    exact zero_mem _
  have h := (modEq_iff_inv_mul_mem h0).mp ((modEq_iff_sub_mem_completedIdeal _ _).mpr hg)
  have h_one : (((1 : Matrix n n (integralAdeles R K)) i j : integralAdeles R K) :
      FiniteAdeleRing R K) = (1 : Matrix n n (FiniteAdeleRing R K)) i j :=
    congrFun₂ (Matrix.map_one Subtype.val rfl rfl) i j
  rwa [h_one, ← integralGL_apply, ← Matrix.sub_apply] at h

/-- On the principal level of `r`, the entries of `r⁻¹ (g - 1)` are integral. -/
theorem algebraMap_inv_mul_sub_one_mem_of_mem_principalLevel {r : R}
    {g : Matrix.GeneralLinearGroup n (FiniteAdeleRing R K)}
    (hg : g ∈ principalLevel K n (Ideal.span {r})) (i j : n) :
    algebraMap K (FiniteAdeleRing R K) (algebraMap R K r)⁻¹ *
      ((g : Matrix n n (FiniteAdeleRing R K)) - 1) i j ∈ integralAdeles R K := by
  rw [principalLevel_eq_map_ker] at hg
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hg
  exact algebraMap_inv_mul_integralGL_sub_one_mem
    (Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff _ |>.mp hh i j)

end IsDedekindDomain.FiniteAdeleRing
