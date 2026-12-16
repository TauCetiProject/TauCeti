/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates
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

/-- **The Koszul differential is left exterior multiplication by a one-form.** In the basis `b_J`
of the exterior algebra, the Koszul differential of a family `D` of operators on `A` sends
`∑_J ω_J b_J` to `∑_J (∑_i D_i(ω_J) b_i) ∧ b_J`. -/
theorem sum_koszulCochainDifferential_smul_exteriorAlgebra {R : Type*} [Semiring R]
    [Module R A] (D : ι → Module.End R A) (ω : Finset ι → A) :
    ∑ J, TauCeti.koszulCochainDifferential D ω J • b.ExteriorAlgebra J =
      ∑ J, ExteriorAlgebra.ι A (∑ i, D i (ω J) • b i) * b.ExteriorAlgebra J := by
  classical
  -- In coordinates, the Koszul differential is `∑ j, ε_j (D_j ∘ ω)` for the creations `ε_j`.
  have h : TauCeti.koszulCochainDifferential D ω = ∑ j, b.exteriorCreation j (D j ∘ ω) := by
    ext J
    simp [TauCeti.koszulCochainDifferential_apply, Finset.sum_ite_mem]
  have hr : ∑ J, ExteriorAlgebra.ι A (∑ i, D i (ω J) • b i) * b.ExteriorAlgebra J =
      ∑ j, ExteriorAlgebra.ι A (b j) * b.ExteriorAlgebra.equivFun.symm (D j ∘ ω) := by
    simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, Basis.equivFun_symm_apply,
      Function.comp_apply, Finset.mul_sum, mul_smul_comm]
    exact Finset.sum_comm
  rw [hr, ← b.ExteriorAlgebra.equivFun_symm_apply, h, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearEquiv.symm_apply_eq, ← exteriorCreation_equivFun, LinearEquiv.apply_symm_apply]

end Module.Basis
