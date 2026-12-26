/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel

import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ModEq

/-!
# Scaled integrality on a principal level of a principal ideal

For `r` in a Dedekind domain `R`, an element `g` of the principal level `K(rR)` of `GL_n(𝔸_f)` has
`r⁻¹ (g - 1)` integral
(`IsDedekindDomain.FiniteAdeleRing.algebraMap_inv_mul_sub_one_mem_of_mem_principalLevel`). This is
the congruence `g ≡ 1` in the form `IsDedekindDomain.FiniteAdeleRing.modEq_iff_inv_mul_mem` when
`r ≠ 0`. For `r = 0`, the scaled matrix is zero by `inv_zero`, so its entries are integral.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K n : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Fintype n] [DecidableEq n]

/-- On the principal level of `r`, the entries of `r⁻¹ (g - 1)` are integral. -/
theorem algebraMap_inv_mul_sub_one_mem_of_mem_principalLevel {r : R}
    {g : Matrix.GeneralLinearGroup n (FiniteAdeleRing R K)}
    (hg : g ∈ principalLevel K n (Ideal.span {r})) (i j : n) :
    algebraMap K (FiniteAdeleRing R K) (algebraMap R K r)⁻¹ *
      ((g : Matrix n n (FiniteAdeleRing R K)) - 1) i j ∈ integralAdeles R K := by
  rcases eq_or_ne r 0 with rfl | h0
  · rw [map_zero, inv_zero, map_zero, zero_mul]
    exact zero_mem _
  obtain ⟨hg_int, -, hN⟩ := mem_principalLevel_iff.mp hg
  have h := (modEq_iff_inv_mul_mem h0).mp ((modEq_iff_sub_mem_completedIdeal _ _).mpr (hN i j))
  have h_one : (((1 : Matrix n n (integralAdeles R K)) i j : integralAdeles R K) :
      FiniteAdeleRing R K) = (1 : Matrix n n (FiniteAdeleRing R K)) i j :=
    congrFun₂ (Matrix.map_one Subtype.val rfl rfl) i j
  rwa [h_one, ← Matrix.sub_apply] at h

end IsDedekindDomain.FiniteAdeleRing
