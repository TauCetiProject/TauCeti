/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Adjoin.PowerBasis

/-!
# Augmented algebras with nilpotent generators and local dual factorization

This file records three structural facts about augmented `k`-algebras `z : B →ₐ[k] k`:

* `Algebra.adjoin_eq_top_of_nilpotent_dvd_ker`: over any commutative ring `k`, if a nilpotent
  element `τ` of a `k`-algebra `B` divides every element of `ker z`, then `τ` generates `B` as a
  `k`-algebra (`Algebra.adjoin k {τ} = ⊤`).
* `Algebra.exists_algHom_eq_smul_of_nilpotent_dvd_ker`: over a field `k`, under the same
  hypotheses on a commutative `k`-algebra `B`, every scaling `τ ↦ a • τ` extends to a `k`-algebra
  endomorphism of `B`.
* `IsLocalRing.exists_dual_mul_eq`: in a local `k`-algebra `B` over a field `k` with an
  augmentation `z : B →ₐ[k] k`, for every `t ≠ 0` the functional `z` factors through left
  multiplication by `t`: there exists `γ : Module.Dual k B` such that `γ (t * b) = z b` for all
  `b : B`.
-/

public section

open Algebra Polynomial Submodule

namespace Algebra

/-- If a nilpotent element `τ` of an augmented `k`-algebra `(B, z)` divides every element of the
augmentation ideal `ker z`, then `τ` generates `B` as a `k`-algebra.

Adapted from `New.Variety.adjoin_eq_top_and_exists_algHom_eq_smul` in
`grh/src/Lib/Shimura/Deformation/TangentCount.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem adjoin_eq_top_of_nilpotent_dvd_ker {k B : Type*} [CommRing k] [Ring B] [Algebra k B]
    (z : B →ₐ[k] k) {τ : B} {N : ℕ} (hN : τ ^ N = 0) (h_dvd : ∀ b : B, z b = 0 → τ ∣ b) :
    adjoin k ({τ} : Set B) = ⊤ := by
  have h_desc (m : ℕ) (h_mem : ∀ b : B, τ ^ m * b ∈ adjoin k ({τ} : Set B)) :
      adjoin k ({τ} : Set B) = ⊤ := by
    induction m with
    | zero =>
      ext b
      simpa using h_mem b
    | succ m ih =>
      refine ih fun b ↦ ?_
      obtain ⟨d, hd⟩ := h_dvd (b - z b • 1) (by simp)
      rw [eq_add_of_sub_eq hd, mul_add, ← mul_assoc, ← pow_succ]
      refine add_mem (h_mem d) ?_
      rw [mul_smul_comm, mul_one]
      exact Subalgebra.smul_mem _ (pow_mem (subset_adjoin (Set.mem_singleton τ)) m) _
  exact h_desc N fun b ↦ by simp [hN]

/-- If a nilpotent element `τ` of an augmented commutative `k`-algebra `(B, z)` over a field `k`
divides every element of `ker z`, then every scaling `τ ↦ a • τ` extends to a `k`-algebra
endomorphism of `B`.

Adapted from `New.Variety.adjoin_eq_top_and_exists_algHom_eq_smul` in
`grh/src/Lib/Shimura/Deformation/TangentCount.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem exists_algHom_eq_smul_of_nilpotent_dvd_ker {k B : Type*} [Field k] [CommRing B]
    [Algebra k B] (z : B →ₐ[k] k) {τ : B} {N : ℕ} (hN : τ ^ N = 0)
    (h_dvd : ∀ b : B, z b = 0 → τ ∣ b) (a : k) :
    ∃ σ : B →ₐ[k] B, σ τ = a • τ := by
  have h_top : adjoin k ({τ} : Set B) = ⊤ :=
    adjoin_eq_top_of_nilpotent_dvd_ker z hN h_dvd
  obtain ⟨m, -, hm⟩ :=
    (dvd_prime_pow Polynomial.prime_X N).mp (minpoly.dvd k τ (by simp [hN]))
  have h_minpoly_ne : minpoly k τ ≠ 0 := by simp [hm.eq_zero_iff]
  let pb : PowerBasis k B := PowerBasis.ofAdjoinEqTop (minpoly.ne_zero_iff.mp h_minpoly_ne) h_top
  have hτ : τ ^ m = 0 := by simpa [minpoly.dvd_iff] using hm.dvd
  have h_aeval : aeval (a • τ) (X ^ m : k[X]) = 0 := by simp [smul_pow, hτ]
  exact ⟨pb.lift (a • τ) (aeval_eq_zero_of_dvd_aeval_eq_zero hm.dvd' h_aeval), pb.lift_gen _ _⟩

end Algebra

namespace IsLocalRing

/-- In a local `k`-algebra `B` over a field `k` with an augmentation `z : B →ₐ[k] k`, for every
nonzero `t : B` there exists a `k`-linear functional `γ` on `B` satisfying `γ (t * b) = z b` for
all `b : B`.

Adapted from `New.Variety.exists_dual_mul_eq` in
`grh/src/Lib/Shimura/Deformation/TangentCount.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem exists_dual_mul_eq {k B : Type*} [Field k] [Ring B] [Algebra k B] [IsLocalRing B]
    (z : B →ₐ[k] k) {t : B} (ht : t ≠ 0) :
    ∃ γ : Module.Dual k B, ∀ b : B, γ (t * b) = z b := by
  have h_ann (a : B) (ha : t * a = 0) : z a = 0 := by
    by_contra hza
    have h1 : ¬IsUnit (1 - (z a)⁻¹ • a) := fun hu ↦
      (hu.map z).ne_zero (by simp [hza])
    have hca : IsUnit ((z a)⁻¹ • a) :=
      (IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_right h1
    have hta : t * ((z a)⁻¹ • a) = 0 := by rw [mul_smul_comm, ha, smul_zero]
    exact ht (hca.mul_left_eq_zero.mp hta)
  have h_mem : z.toLinearMap ∈ LinearMap.range (LinearMap.mulLeft k t).dualMap :=
    (LinearMap.mulLeft k t).range_dualMap_eq_dualAnnihilator_ker.ge
      ((Submodule.mem_dualAnnihilator z.toLinearMap).mpr h_ann)
  obtain ⟨γ, hγ⟩ := h_mem
  exact ⟨γ, fun b ↦ DFunLike.congr_fun hγ b⟩

end IsLocalRing
