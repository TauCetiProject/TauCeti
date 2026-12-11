/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Grading
import TauCeti.Algebra.Module.GradedModule.HomogeneousGenerators

/-!
# Finitely generated graded modules over the Rees algebra

Let `I` be an ideal of a commutative ring `R` and `R[It] = ⨁ₙ Iⁿ tⁿ` its Rees algebra, graded by
`reesAlgebra.grade I`. The Rees algebra is generated in degree one in the strong sense that
`Iⁿ⁺¹ tⁿ⁺¹ = (I t) · (Iⁿ tⁿ)` (the case `m = 1` of `reesAlgebra.grade_mul_grade`). Consequently,
by the general `TauCeti.GradedModule.exists_forall_ge_piece_add_one_eq_smul`, a finitely generated
graded `R[It]`-module `M = ⨁ₖ Mₖ` is eventually generated in degree one:
there is `d` such that `Mₖ₊₁ = (I t) • Mₖ` for every `k ≥ d`
(`reesAlgebra.exists_forall_ge_piece_add_one_eq_grade_one_smul`). Every element of `Mₖ₊₁` is
then a sum of products `(a t) • x` with `a ∈ I` and `x ∈ Mₖ`.

For a graded submodule of `M[t]` coming from a filtration of a fixed module `M`, this is the
Rees-algebra criterion for stable filtrations, Mathlib's
`Ideal.Filtration.submodule_fg_iff_stable`. Here the graded pieces are arbitrary modules, not
submodules of a fixed one. Cohomology modules `Hᵖ(Y, Iᵏ𝒢)` are of this kind: the maps between
them induced by the inclusions `Iᵏ⁺¹𝒢 ⊆ Iᵏ𝒢` need not be injective. Their direct sum is a finitely
generated module over the Rees algebra when `Y` is proper over a noetherian ring (EGA III, 3.3.2).
The eventual generation in degree one is what makes the transitions of the tower `k ↦ Hᵖ(Y, Iᵏ𝒢)`
land in `I` times their targets, the hypothesis of
`TauCeti.ModuleTower.isProZero_of_range_transition_le_smul_top`.

## Main results

* `reesAlgebra.exists_forall_ge_piece_add_one_eq_grade_one_smul`: a finitely generated graded
  module over the Rees algebra satisfies `Mₖ₊₁ = (I t) • Mₖ` for all large `k`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique III*, Publ. Math. IHÉS 11 (1961),
  Ch. 0, (13.7.4) and Ch. III, (3.3.1).
* The Stacks Project, Lemma 10.51.2 (Artin–Rees),
  [Tag 00IN](https://stacks.math.columbia.edu/tag/00IN), whose proof treats the filtration case.
-/

public section

open Polynomial DirectSum

namespace reesAlgebra

variable {R : Type*} [CommRing R] {I : Ideal R} {M : Type*} [AddCommMonoid M] [Module R M]
  [Module (reesAlgebra I) M] [IsScalarTower R (reesAlgebra I) M] (ℳ : ℕ → Submodule R M)
  [SetLike.GradedSMul (grade I) ℳ]

/-- **Eventual generation in degree one.** Let `ℳ` be a grading of a finitely generated module
`M` over the Rees algebra `R[It]` by `R`-submodules, so that a scalar of degree `i` sends `ℳ j`
into `ℳ (i + j)` (`SetLike.GradedSMul (grade I) ℳ`). Then there is `d` such that
`ℳ (k + 1) = (I t) • ℳ k` for all `k ≥ d`. This is the case of the Rees algebra of
`TauCeti.GradedModule.exists_forall_ge_piece_add_one_eq_smul`. -/
theorem exists_forall_ge_piece_add_one_eq_grade_one_smul [Decomposition ℳ]
    [Module.Finite (reesAlgebra I) M] :
    ∃ d, ∀ k ≥ d, ℳ (k + 1) = grade I 1 • ℳ k :=
  TauCeti.GradedModule.exists_forall_ge_piece_add_one_eq_smul (grade I) ℳ fun n ↦ by
    rw [grade_mul_grade, add_comm]

end reesAlgebra
