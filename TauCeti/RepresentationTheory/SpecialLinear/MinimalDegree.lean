/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Field.ZMod
import TauCeti.Data.ZMod.Icc
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Quasisimple
import TauCeti.RepresentationTheory.ModularData.LevelBound

/-!
# The minimal degree of a nontrivial representation of `SL_N(𝔽_q)`

Let `q` be a prime and `K` a field in which `q` is not zero. Every nontrivial finite-dimensional
representation over `K` of `SL_N(𝔽_q)`, or of its quotient `PSL_N(𝔽_q)` by the centre, has
dimension at least `(q - 1) / 2`. For `N = 2` this is Frobenius' bound: as `q` grows, the groups
`SL₂(𝔽_q)` and `PSL₂(𝔽_q)` have no nontrivial representation of small dimension. The quotient
`(q - 1) / 2` is that of natural numbers; it is `0` for `q = 2`.

The proof applies the square-unit bound of Ng–Rowell–Wen
(`TauCeti.ModularData.length_le_finrank_of_nodup_map_sq`) to a transvection whose image has
order `q`, using the distinct squares of `1, …, (q - 1) / 2` modulo `q`.

## Main results

* `Representation.sub_one_div_two_le_finrank_specialLinearGroup`: the bound for `SL_N(𝔽_q)`.
* `Representation.sub_one_div_two_le_finrank_projectiveSpecialLinearGroup`: the bound for
  `PSL_N(𝔽_q)`.

## References

* S.-H. Ng, E. C. Rowell and X.-G. Wen, *Classification of modular data up to rank 12*,
  arXiv:2308.09670v2, §II.4, for the square-unit bound.
* G. Davidoff, P. Sarnak and A. Valette, *Elementary Number Theory, Group Theory and Ramanujan
  Graphs*, London Mathematical Society Student Texts 55, Cambridge University Press (2003), for
  the bound for `PSL₂(𝔽_q)` over `ℂ` and its use for the spectrum of Cayley graphs.
-/

public section

open Matrix Matrix.SpecialLinearGroup Module

namespace Representation

variable {q : ℕ} [Fact q.Prime] {N K V : Type*} [Fintype N] [DecidableEq N] [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **The minimal degree of a nontrivial representation of `SL_N(𝔽_q)`.** Let `q` be a prime and
`K` a field in which `q ≠ 0`. A nontrivial finite-dimensional representation of `SL_N(𝔽_q)` over
`K` has dimension at least `(q - 1) / 2`. -/
theorem sub_one_div_two_le_finrank_specialLinearGroup (hqK : (q : K) ≠ 0)
    (ρ : Representation K (SpecialLinearGroup N (ZMod q)) V) (hρ : ¬ρ.IsTrivial) :
    (q - 1) / 2 ≤ finrank K V := by
  have hq := (Fact.out : q.Prime)
  have hN : Nontrivial N := not_subsingleton_iff_nontrivial.1 fun _ ↦
    hρ ⟨fun g ↦ by rw [Subsingleton.elim g 1, map_one, Module.End.one_eq_id]⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne N
  -- The kernel is not the whole group, so it contains no transvection with parameter `1`.
  have hord : orderOf (ρ (transvection hij 1)) = q := by
    refine orderOf_eq_prime ?_ fun h ↦ hρ ⟨fun g ↦ MonoidHom.mem_ker.1 ?_⟩
    · rw [← map_pow, transvection_pow, nsmul_one, ZMod.natCast_self, transvection_coeff_zero,
        map_one]
    · rw [eq_top_of_transvection_mem hij one_ne_zero (MonoidHom.mem_ker.2 h)]
      exact Subgroup.mem_top g
  -- The squares of `1, …, (q - 1) / 2` are distinct modulo `q`.
  have h := TauCeti.ModularData.length_le_finrank_of_nodup_map_sq ρ hij
    hord hqK hq one_pos (pow_one q).dvd
    (xs := List.range' 1 ((q - 1) / 2)) (fun x hx ↦ ?_) ?_
  · rwa [List.length_range'] at h
  · rw [List.mem_range'_1] at hx
    exact (Nat.coprime_of_lt_prime (by omega) (by omega) hq).symm
  · rw [pow_one]
    exact (List.nodup_map_iff_inj_on List.nodup_range').2 fun x hx y hy ↦
      ZMod.injOn_natCast_sq_Iic q (Set.mem_Iic.2 (by grind)) (Set.mem_Iic.2 (by grind))

/-- **The minimal degree of a nontrivial representation of `PSL_N(𝔽_q)`.** Let `q` be a prime and
`K` a field in which `q ≠ 0`. A nontrivial finite-dimensional representation of `PSL_N(𝔽_q)` over
`K` has dimension at least `(q - 1) / 2`. -/
theorem sub_one_div_two_le_finrank_projectiveSpecialLinearGroup (hqK : (q : K) ≠ 0)
    (ρ : Representation K (ProjectiveSpecialLinearGroup N (ZMod q)) V) (hρ : ¬ρ.IsTrivial) :
    (q - 1) / 2 ≤ finrank K V :=
  sub_one_div_two_le_finrank_specialLinearGroup hqK (ρ.comp (QuotientGroup.mk' _)) fun h ↦
    hρ ⟨fun g ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ g
      exact h.out g⟩

end Representation
