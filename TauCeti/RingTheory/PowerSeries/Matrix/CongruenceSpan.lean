/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.CongruenceSpan
public import TauCeti.RingTheory.PowerSeries.AdicHom
import Mathlib.Tactic.LinearCombination

/-!
# Power-Series Matrix Congruence Spans

Combines denominator-clearing power-series truncation
(`TauCeti.PowerSeries.exists_pow_mul_eval_eq_add_pow_mul`) with matrix congruence spanning
(`TauCeti.Matrix.sq_nsmul_mem_span_natCongruentSet`) for invertible matrices over `S⟦X⟧` evaluated
along `ev : S⟦X⟧ →ₐ[S] B` with `algebraMap S B z = (q : B) * ev X`.

## Main results

* `TauCeti.PowerSeries.pow_nsmul_mem_span_natCongruentSet_of_eval`: for `V : (Matrix d d S⟦X⟧)ˣ`
  evaluated along `ev : S⟦X⟧ →ₐ[S] B` with `algebraMap S B z = (q : B) * ev X`, if every `D`-th
  tail `z ^ D * ev G` is congruent modulo `I` to an element of `S`, then `q ^ (2 * D) • x` lies in
  `Submodule.span S (TauCeti.Matrix.natCongruentSet S (V.val.map ev) I)`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, Progr. Math. 253 (2006), on Dwork-style
  Frobenius radius factorizations.
* Adapted from `New.Lift.Chart.pow_smul_mem_span_of_unit` of grh-lean
  (https://github.com/lsernau/grh-lean, `src/Lib/PadicHodge/RadiusLemma.lean`, Apache 2.0,
  Copyright 2026 Anthropic, PBC), generalized to arbitrary commutative rings, `S`-algebras, ideals,
  and power-series evaluations.
-/

public section

open Matrix PowerSeries

namespace TauCeti.PowerSeries

/-- Specialization of `TauCeti.Matrix.sq_nsmul_mem_span_natCongruentSet` to
`V : (Matrix d d S⟦X⟧)ˣ` evaluated along `ev : S⟦X⟧ →ₐ[S] B` with
`algebraMap S B z = (q : B) * ev X`: if every `D`-th tail `z ^ D * ev G` is congruent modulo `I`
to an element of `S`, then `q ^ (2 * D) • x` lies in
`Submodule.span S (TauCeti.Matrix.natCongruentSet S (V.val.map ev) I)`. -/
theorem pow_nsmul_mem_span_natCongruentSet_of_eval {S B : Type*} [CommRing S] [CommRing B]
    [Algebra S B] {d : Type*} [Fintype d] [DecidableEq d]
    (ev : S⟦X⟧ →ₐ[S] B) (I : Ideal B) {z : S} {q D : ℕ}
    (hX : algebraMap S B z = (q : B) * ev X) (V : (Matrix d d S⟦X⟧)ˣ)
    (htail : ∀ G : S⟦X⟧, ∃ a : S, algebraMap S B a - algebraMap S B z ^ D * ev G ∈ I)
    (x : d → S) :
    q ^ (2 * D) • x ∈ Submodule.span S (TauCeti.Matrix.natCongruentSet S (V.val.map ev) I) := by
  have happrox (G : S⟦X⟧) : ∃ s : S, algebraMap S B s - (q ^ D) • ev G ∈ I := by
    have hX' : algebraMap S B z = algebraMap S B (q : S) * ev X := by simpa using hX
    obtain ⟨s, G', hs⟩ := exists_pow_mul_eval_eq_add_pow_mul hX' D G
    obtain ⟨a, ha⟩ := htail G'
    refine ⟨s + a, ?_⟩
    have hs' : (q : B) ^ D * ev G = algebraMap S B s + algebraMap S B z ^ D * ev G' := by
      simpa using hs
    have heq : algebraMap S B (s + a) - (q ^ D) • ev G =
        algebraMap S B a - algebraMap S B z ^ D * ev G' := by
      rw [map_add, nsmul_eq_mul, Nat.cast_pow]; linear_combination -hs'
    rwa [heq]
  rw [pow_mul']
  exact TauCeti.Matrix.sq_nsmul_mem_span_natCongruentSet ev I V
    (fun i j ↦ happrox _) (fun i j ↦ happrox _) x

end TauCeti.PowerSeries
