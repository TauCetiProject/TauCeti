/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubringCongruence
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ReadsAt

/-!
# Congruence subgroups read at a set of places

Let `𝔸_f` be the finite adeles of a Dedekind domain, `Ô` its integral finite adeles, and
`π : 𝔸_f → F` a ring homomorphism to a commutative ring that reads a set `A` of finite places, with
integers `O ⊆ F` (`TauCeti.ReadsAt O A π`). For a finite adele `k`, the congruence subgroup of `k`
over `Ô` (`TauCeti.subringCongruenceSubgroup`) consists of the invertible matrices `g` such that
`g`, `g⁻¹` and `k (g - 1)` have entries in `Ô`. When `k` is integral outside `A`, for instance
`k = u⁻¹` for a finite idele `u` that is a unit outside `A`, the condition on `k (g - 1)` outside
`A` follows from the integrality of `g`. So the congruence condition can be read through `π`.

## Main results

* `TauCeti.ReadsAt.mem_subringCongruenceSubgroup_iff`: when `k` is integral outside `A`, an
  invertible matrix `g` lies in the congruence subgroup of `k` over `Ô` exactly when `g` and `g⁻¹`
  are integral outside `A` and `π g` lies in the congruence subgroup of `π k` over `O`.

## Attribution

Adapted from `New.Filling.mem_unitaryLevel_iff` in `src/New/Spanning/MainTerm/FillingLevel.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0), which
descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC). The
source states it for the unitary group of a filling and the completions at finitely many places.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix

namespace TauCeti.ReadsAt

variable {R K F : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing F] [TopologicalSpace F] {O : Subring F}
  {A : Set (HeightOneSpectrum R)} {π : FiniteAdeleRing R K →+* F} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **The congruence condition is read at `A`.** Let `π` read `A`, and let `k` be a finite adele
that is integral outside `A`. An invertible matrix `g` over the finite adeles is integral with
integral inverse and with `k (g - 1)` integral, if and only if `g` and `g⁻¹` are integral outside
`A` and the matrix `π g` satisfies the same three conditions for `O` and `π k`. -/
theorem mem_subringCongruenceSubgroup_iff (h : ReadsAt O A π) {k : FiniteAdeleRing R K}
    (hk : k ∈ sIntegralAdeles R K A) {g : GL ι (FiniteAdeleRing R K)} :
    g ∈ subringCongruenceSubgroup ι (integralAdeles R K).toSubring k ↔
      (∀ i j, g.val i j ∈ sIntegralAdeles R K A ∧ g⁻¹.val i j ∈ sIntegralAdeles R K A) ∧
      GeneralLinearGroup.map π g ∈ subringCongruenceSubgroup ι O (π k) := by
  -- Outside `A` the congruence follows from integrality, as `k` is integral there.
  have h_off (hg : ∀ i j, g.val i j ∈ sIntegralAdeles R K A) (i j : ι) :
      k * (g.val i j - (1 : Matrix ι ι (FiniteAdeleRing R K)) i j) ∈ sIntegralAdeles R K A := by
    refine mul_mem hk (sub_mem (hg i j) ?_)
    rw [Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  have h_one (i j : ι) :
      π ((1 : Matrix ι ι (FiniteAdeleRing R K)) i j) = (1 : Matrix ι ι F) i j := by
    simp [Matrix.one_apply, apply_ite π]
  simp only [mem_subringCongruenceSubgroup, Subring.mem_matrix, Subalgebra.mem_toSubring,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, h.mem_integralAdeles_iff_mem_sIntegralAdeles,
    ← map_inv, GeneralLinearGroup.map_apply, map_mul, map_sub, h_one]
  grind

end TauCeti.ReadsAt
