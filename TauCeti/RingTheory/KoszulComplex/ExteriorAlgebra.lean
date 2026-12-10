/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.RingTheory.KoszulComplex.Commuting

/-!
# Koszul cochains as elements of an exterior algebra

Let `N` be a module over a commutative ring `A` with a basis `b` indexed by a finite linearly
ordered type `ι`. The exterior algebra `⋀ N` has the basis `b_J = b_{j₁} ∧ ⋯ ∧ b_{j_q}`
(`j₁ < ⋯ < j_q`) indexed by the subsets `J` of `ι` (`Module.Basis.ExteriorAlgebra`), so a Koszul
cochain `ω : Finset ι → A` (`TauCeti.koszulCochains`) is the same thing as the element
`∑_J ω_J b_J` of `⋀ N`.

Under this identification the cochains of degree `q` are exactly the elements of `⋀^q N`
(`Module.Basis.sum_smul_exteriorAlgebra_mem_exteriorPower_iff`), and the Koszul differential
`TauCeti.koszulCochainDifferential D` of a family `D` of operators on `A` is
`∑_J ω_J b_J ↦ ∑_J (∑_i D_i(ω_J) b_i) ∧ b_J`
(`Module.Basis.sum_koszulCochainDifferential_smul_exteriorAlgebra`): the sign
`(-1) ^ #{i ∈ J | i < j}` in the definition of the Koszul differential is the shuffle sign of
`b_j ∧ b_{J ∖ {j}}`. When the `D_i` are the coordinates of a derivation `d : A → N` in the basis
`b`, this is the formula `d(f b_J) = d f ∧ b_J` of a de Rham differential for which the basis
forms `b_J` are closed; the main example is the algebraic de Rham complex of a split torus in the
basis `dlog x_J`, twisted by an exponential.

## Main results

* `Module.Basis.sum_smul_exteriorAlgebra_mem_exteriorPower_iff`: the Koszul cochains of
  degree `q` correspond to the elements of `⋀^q N`.
* `Module.Basis.sum_koszulCochainDifferential_smul_exteriorAlgebra`: the Koszul differential
  is left exterior multiplication by the one-form `∑_i D_i(ω_J) b_i` on the coefficient of `b_J`.

## References

* [The Stacks Project, Tag 0621](https://stacks.math.columbia.edu/tag/0621), for the Koszul
  complex as an exterior algebra.
-/

public section

open Finset

namespace Module.Basis

variable {A N ι : Type*} [CommRing A] [AddCommGroup N] [Module A N] [Fintype ι] [LinearOrder ι]
  (b : Module.Basis ι A N)

/-- **Koszul cochains of degree `q` are `q`-vectors.** The element `∑_J ω_J b_J` of the exterior
algebra lies in `⋀^q N` exactly when `ω` is supported on the index sets of cardinality `q`. -/
theorem sum_smul_exteriorAlgebra_mem_exteriorPower_iff {q : ℕ} {ω : Finset ι → A} :
    ∑ J, ω J • b.ExteriorAlgebra J ∈ ⋀[A]^q N ↔ ω ∈ TauCeti.koszulCochains A ι A q := by
  constructor
  · refine fun h ↦ TauCeti.mem_koszulCochains.mpr fun J hJ ↦ ?_
    have := b.exteriorAlgebra_repr_coe_of_card_ne ⟨_, h⟩ hJ
    simpa only [Module.Basis.repr_sum_self] using this
  · intro h
    refine Submodule.sum_mem _ fun J _ ↦ ?_
    by_cases hJ : #J = q
    · exact Submodule.smul_mem _ _ (hJ ▸ ExteriorAlgebra.basis_mem_exteriorPower b J)
    · simp [TauCeti.mem_koszulCochains.mp h J hJ]

/-- Reindexing the pairs `(J, j)` with `j ∈ J` by the pairs `(J ∖ {j}, j)`: a sum over the
index sets containing `j` is a sum over the index sets not containing it. -/
private theorem sum_filter_mem_eq_sum_filter_notMem {M : Type*} [AddCommMonoid M] (j : ι)
    (f : Finset ι → Finset ι → M) :
    ∑ J ∈ univ.filter (j ∈ ·), f (J.erase j) J =
      ∑ J ∈ univ.filter (j ∉ ·), f J (insert j J) := by
  refine Finset.sum_nbij' (fun J ↦ J.erase j) (fun J ↦ insert j J) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro J hJ
    exact Finset.insert_erase (by simpa using hJ)
  · intro J hJ
    exact Finset.erase_insert (by simpa using hJ)
  · intro J hJ
    rw [Finset.insert_erase (by simpa using hJ)]

/-- **The Koszul differential is left exterior multiplication by a one-form.** In the basis `b_J`
of the exterior algebra, the Koszul differential of a family `D` of operators on `A` sends
`∑_J ω_J b_J` to `∑_J (∑_i D_i(ω_J) b_i) ∧ b_J`. -/
theorem sum_koszulCochainDifferential_smul_exteriorAlgebra {R : Type*} [Semiring R]
    [Module R A] (D : ι → Module.End R A) (ω : Finset ι → A) :
    ∑ J, TauCeti.koszulCochainDifferential D ω J • b.ExteriorAlgebra J =
      ∑ J, ExteriorAlgebra.ι A (∑ i, D i (ω J) • b i) * b.ExteriorAlgebra J := by
  classical
  -- Both sides are sums over pairs `(J, j)` with `j ∈ J`, respectively `(J, i)` with `i ∉ J`.
  simp only [TauCeti.koszulCochainDifferential_apply, Finset.sum_smul, map_sum, map_smul,
    Finset.sum_mul, smul_mul_assoc, TauCeti.ExteriorAlgebra.ι_mul_basis, smul_ite, smul_zero]
  rw [Finset.sum_comm' (t' := univ) (s' := fun j ↦ univ.filter (j ∈ ·)) (by simp),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, sum_filter_mem_eq_sum_filter_notMem j
    (fun J J' ↦ (TauCeti.ExteriorAlgebra.basisEraseSign j J' • D j (ω J)) • b.ExteriorAlgebra J')]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, smul_assoc, smul_comm]

end Module.Basis
