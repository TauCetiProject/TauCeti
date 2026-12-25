/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Matrices over the finite adeles acting on the classes of `(𝔸_f/Ô)ⁿ`

Let `R` be a Dedekind domain with fraction field `K`, `𝔸_f` its finite adeles, `Ô` the integral
ones, and write `[z] ∈ (𝔸_f/Ô)ⁿ` for the class of `z ∈ 𝔸_fⁿ`. A matrix `M` over `𝔸_f` with entries
in `Ô` induces a map `[z] ↦ [M z]`. This file describes how the class `[M z]` depends on the
components of `M` and `z` at the finite places.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.mk_comp_mulVec_eq_zero`: an integral matrix maps classes that
  vanish to classes that vanish.
* `IsDedekindDomain.FiniteAdeleRing.mk_comp_mulVec_eq_self`: `[M z] = [z]` when at every place `M`
  is trivial or `z` is integral.

## Attribution

Adapted from `New.Variety.torsionClass_inv_mulVec_eq_of_mem_levelTorsion` in
`src/Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean` of the Riemann Hypothesis project of the
Lean community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
`bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean). Stated here
over any Dedekind domain.
-/

public section

open IsDedekindDomain Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {m n : Type*}

variable [Fintype n]

/-- If `M` is a matrix with integral entries and the class of `z ∈ 𝔸_fⁿ` in `(𝔸_f/Ô)ⁿ` vanishes,
then so does the class of `M z`. -/
theorem mk_comp_mulVec_eq_zero {M : Matrix m n (FiniteAdeleRing R K)}
    (hM : ∀ i j, M i j ∈ integralAdeles R K) {z : n → FiniteAdeleRing R K}
    (hz : Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘ z = 0) :
    Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘ (M *ᵥ z) = 0 :=
  mk_comp_eq_zero_iff.2 (Matrix.mulVec_apply_mem hM (mk_comp_eq_zero_iff.1 hz))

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
  · have hz (i : n) : z i u ∈ u.adicCompletionIntegers K :=
      (HeightOneSpectrum.mem_adicCompletionIntegers ..).2 (h i)
    exact sub_mem (Matrix.mulVec_apply_mem
      (fun i j ↦ by simpa using mem_integralAdeles.1 (hM i j) u) hz i) (hz i)

end IsDedekindDomain.FiniteAdeleRing
