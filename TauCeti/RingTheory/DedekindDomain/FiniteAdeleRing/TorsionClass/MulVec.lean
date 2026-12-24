/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass

/-!
# Matrices over the finite adeles acting on the classes of `(𝔸_f/Ô)ⁿ`

Let `R` be a Dedekind domain with fraction field `K`, `𝔸_f` its finite adeles, `Ô` the integral
ones, and write `[z] ∈ (𝔸_f/Ô)ⁿ` for the class of `z ∈ 𝔸_fⁿ`. A matrix `M` over `𝔸_f` with entries
in `Ô` induces a map `[z] ↦ [M z]`. This file describes how the class `[M z]` depends on the
components of `M` and `z` at the finite places.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.smul_mk_comp_eq_zero_iff_intValuation_mul_le`: `a • [z] = 0`
  exactly when `|a|_u |z_i|_u ≤ 1` for all coordinates `i` and all finite places `u`.
* `IsDedekindDomain.FiniteAdeleRing.valued_apply_le_one_of_smul_mk_comp_eq_zero`: if `a • [z] = 0`,
  then `z` is integral at every place that does not contain `a`.
* `IsDedekindDomain.FiniteAdeleRing.mk_comp_mulVec_eq_zero`: an integral matrix maps classes that
  vanish to classes that vanish.
* `IsDedekindDomain.FiniteAdeleRing.mk_comp_mulVec_eq_self`: `[M z] = [z]` when at every place `M`
  is trivial or `z` is integral.
* `IsDedekindDomain.FiniteAdeleRing.forall_mk_comp_mulVec_eq_iff`: matrices `M`, `M'` with
  `[M z] = [M' z]` for all `z` are equal.

## Attribution

Adapted from `New.Variety.smul_torsionClass_eq_zero_iff` and
`New.Variety.torsionClass_inv_mulVec_eq_of_mem_levelTorsion` in
`src/Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean`, and
`New.Variety.eq_of_forall_torsionClass_mulVec_eq` in
`src/Lib/Shimura/IntegralModel/BallImmersion.lean`, of the Riemann Hypothesis project of the Lean
community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
`bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean). Stated here over
any Dedekind domain.
-/

public section

open IsDedekindDomain Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {m n : Type*}

/-- The class of `z ∈ 𝔸_fⁿ` in `(𝔸_f/Ô)ⁿ` is killed by `a ∈ R` exactly when `|a|_u |z_i|_u ≤ 1` for
all coordinates `i` and all finite places `u`. -/
theorem smul_mk_comp_eq_zero_iff_intValuation_mul_le {a : R} {z : n → FiniteAdeleRing R K} :
    a • (Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘ z) = 0 ↔
      ∀ (i : n) (u : HeightOneSpectrum R), u.intValuation a * Valued.v (z i u) ≤ 1 := by
  refine smul_mk_comp_eq_zero_iff.trans (forall_congr' fun i ↦ mem_integralAdeles.trans
    (forall_congr' fun u ↦ ?_))
  rw [FiniteAdeleRing.mul_apply, HeightOneSpectrum.mem_adicCompletionIntegers, map_mul,
    IsScalarTower.algebraMap_apply R K (FiniteAdeleRing R K), FiniteAdeleRing.algebraMap_apply,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap]

/-- If `a ∈ R` kills the class of `z ∈ 𝔸_fⁿ` in `(𝔸_f/Ô)ⁿ`, then `z` is integral at every finite
place `u` that does not contain `a`. -/
theorem valued_apply_le_one_of_smul_mk_comp_eq_zero {a : R} {z : n → FiniteAdeleRing R K}
    (h : a • (Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘ z) = 0)
    {u : HeightOneSpectrum R} (ha : a ∉ u.asIdeal) (i : n) : Valued.v (z i u) ≤ 1 := by
  simpa only [HeightOneSpectrum.intValuation_eq_one_iff.2 ha, one_mul] using
    smul_mk_comp_eq_zero_iff_intValuation_mul_le.1 h i u

variable [Fintype n]

/-- The component at `u` of `M z`, for a matrix `M` and a vector `z` over the finite adeles, is
the product of their components at `u`. -/
theorem mulVec_apply_apply (M : Matrix m n (FiniteAdeleRing R K)) (z : n → FiniteAdeleRing R K)
    (i : m) (u : HeightOneSpectrum R) :
    (M *ᵥ z) i u = (M.map (FiniteAdeleRing.proj K u) *ᵥ fun j ↦ z j u) i := by
  simpa [Function.comp_def] using
    RingHom.map_mulVec (FiniteAdeleRing.proj K u : FiniteAdeleRing R K →+* u.adicCompletion K) M z i

/-- If `M` is a matrix with integral entries and the class of `z ∈ 𝔸_fⁿ` in `(𝔸_f/Ô)ⁿ` vanishes,
then so does the class of `M z`. -/
theorem mk_comp_mulVec_eq_zero {M : Matrix m n (FiniteAdeleRing R K)}
    (hM : ∀ i j, M i j ∈ integralAdeles R K) {z : n → FiniteAdeleRing R K}
    (hz : Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘ z = 0) :
    Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘ (M *ᵥ z) = 0 :=
  mk_comp_eq_zero_iff.2 fun i ↦
    sum_mem fun j _ ↦ mul_mem (hM i j) (mk_comp_eq_zero_iff.1 hz j)

/-- **Integral matrices that fix a class.** Let `M` be a matrix with integral entries and
`z ∈ 𝔸_fⁿ`. If at every finite place the component of `M` is `1` or that of `z` is integral, then
`M z` and `z` have the same class in `(𝔸_f/Ô)ⁿ`. -/
theorem mk_comp_mulVec_eq_self [DecidableEq n] {M : Matrix n n (FiniteAdeleRing R K)}
    (hM : ∀ i j, M i j ∈ integralAdeles R K) {z : n → FiniteAdeleRing R K}
    (h : ∀ u : HeightOneSpectrum R,
      M.map (FiniteAdeleRing.proj K u) = 1 ∨ ∀ i, Valued.v (z i u) ≤ 1) :
    Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘ (M *ᵥ z) =
      Submodule.Quotient.mk ∘ z := by
  funext i
  rw [Function.comp_apply, Function.comp_apply, Submodule.Quotient.eq, Subalgebra.mem_toSubmodule,
    mem_integralAdeles]
  intro u
  rw [FiniteAdeleRing.sub_apply, mulVec_apply_apply]
  rcases h u with h | h
  · rw [h, one_mulVec, sub_self]
    exact zero_mem _
  · exact sub_mem (sum_mem fun j _ ↦ mul_mem
      (by simpa using mem_integralAdeles.1 (hM i j) u) (h j)) (h i)

/-- **A matrix over the finite adeles is determined by its action on classes**: matrices `M` and
`M'` are equal exactly when `M z` and `M' z` have the same class in `(𝔸_f/Ô)ᵐ` for every
`z ∈ 𝔸_fⁿ`. -/
theorem forall_mk_comp_mulVec_eq_iff {M M' : Matrix m n (FiniteAdeleRing R K)} :
    (∀ z : n → FiniteAdeleRing R K,
      Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘ (M *ᵥ z) =
        Submodule.Quotient.mk ∘ (M' *ᵥ z)) ↔ M = M' := by
  classical
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ sub_eq_zero.1 <|
    eq_zero_of_forall_algebraMap_mul_mem_integralAdeles fun x ↦ ?_, fun h _ ↦ by rw [h]⟩
  -- evaluate at the vector with `j`-th coordinate `x` and the other coordinates `0`
  have h₁ := congrFun (h (Pi.single j (algebraMap K (FiniteAdeleRing R K) x))) i
  rw [Function.comp_apply, Function.comp_apply, Submodule.Quotient.eq,
    Subalgebra.mem_toSubmodule] at h₁
  rw [mul_comm, sub_mul]
  simpa only [mulVec_single, Pi.smul_apply, col_apply, op_smul_eq_mul] using h₁

end IsDedekindDomain.FiniteAdeleRing
