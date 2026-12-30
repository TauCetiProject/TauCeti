/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ReflectingHyperplane
public import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Basic
import TauCeti.RepresentationTheory.SymmetricAlgebra.Degrees
import TauCeti.RepresentationTheory.SymmetricAlgebra.Hyperplane.Jacobian
import TauCeti.RepresentationTheory.Stabilizer

/-!
# The sum of the degrees of basic invariants

Let a finite group `G` act faithfully and linearly on a vector space `V` over a field `K` in which
the order of `G` is invertible, and suppose that the polynomial invariants `Sym(V*)^G` have basic
invariants of degrees `d₁, …, dₙ`. Then `d₁ + ⋯ + dₙ = n + N`, where `N` is the number of
pseudoreflections, the elements of `G` whose fixed space is a hyperplane. It suffices that the
orders of the pointwise stabilizers of the reflecting hyperplanes are invertible.

The Jacobian of the basic invariants is homogeneous of degree `∑ (dᵢ - 1)`. It is a nonzero multiple
of `∏_H ℓ_H ^ (e_H - 1)`, the product over the reflecting hyperplanes `H = ker ℓ_H`, where `e_H` is
the order of the pointwise stabilizer of `H`
(`Representation.exists_jacobian_eq_algebraMap_mul_prod_dual_inertia_sub_one`). The degree
`∑_H (e_H - 1)` of the product is `N`, because each pseudoreflection fixes exactly one reflecting
hyperplane.

In characteristic zero the formula also follows from Molien's formula, for every invariant algebra
with the Hilbert series of a polynomial algebra
(`Representation.sum_eq_finrank_add_card_of_mk_finrank_mul_prod_eq_one`).

## Main results

* `Representation.sum_degrees_eq_add_card_pseudoreflections`: `∑ dᵢ = n + N` if `|G|` is
  invertible.
* `Representation.sum_degrees_eq_add_card_pseudoreflections_of_forall_natCast_natCard_ne_zero` and
  `Representation.sum_degrees_sub_one_eq_card_pseudoreflections_of_forall_natCast_natCard_ne_zero`:
  `∑ dᵢ = n + N` and `∑ (dᵢ - 1) = N` if the orders of the hyperplane stabilizers are invertible.

## References

* D. J. Benson, *Polynomial Invariants of Finite Groups*, Cambridge University Press (1993),
  Theorem 7.2.1, p. 83, proves the sum formula via Molien's formula.
* The Jacobian-degree argument follows B. Braams, `lean-POLY` (Apache-2.0),
  <https://github.com/bjbraams/lean-POLY>, revision `460a073`,
  `POLY/Invariants/ShephardToddSum.lean` for the Jacobian bounds and
  `POLY/Invariants/ShephardTodd.lean`, `sum_sub_one_eq_card_of_bijective_aeval`,
  for the degree comparison.
* L. Smith, *Polynomial Invariants of Finite Groups*, A K Peters (1995), Proposition 4.4.3, p. 103
  (characteristic zero).
-/

public section

open MvPolynomial Module SymmetricAlgebra TauCeti.SymmetricAlgebra

namespace Representation

variable {K G V ι : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V] [Fintype ι]
  (ρ : Representation K G V)

variable {f : ι → ρ.dual.symmetricAlgebraInvariants} {d : ι → ℕ}

/-- **The sum of the exponents counts the pseudoreflections.** Let a finite group `G` act faithfully
on `V`, and let the order of the pointwise stabilizer of each reflecting hyperplane be invertible in
`K`. For basic invariants of degrees `d i`, the sum of the `d i - 1` is the number of elements of
`G` whose fixed space is a hyperplane. -/
theorem sum_degrees_sub_one_eq_card_pseudoreflections_of_forall_natCast_natCard_ne_zero [Finite G]
    (hG : ∀ H ∈ ρ.reflectingHyperplanes,
      (Nat.card {g : G // H ≤ (ρ g).fixedSubmodule} : K) ≠ 0) (hρ : Function.Injective ρ)
    (hf : ρ.dual.IsBasicInvariants f d) :
    ∑ i, (d i - 1) = Nat.card {g : G // finrank K (V ⧸ (ρ g).fixedSubmodule) = 1} := by
  classical
  let := ρ.dual.symmetricAlgebraMulSemiringAction
  have : Module.Finite K (Dual K V) :=
    ρ.dual.finite_of_bijective_aeval_symmetricAlgebraInvariants hf.bijective_aeval
  have hcard := ρ.dual.card_eq_finrank_of_bijective_aeval_symmetricAlgebraInvariants
    hf.bijective_aeval
  let b : Basis ι K (Dual K V) := (finBasis K (Dual K V)).reindex
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hcard)).symm
  choose ℓ _ hker using fun H : ρ.reflectingHyperplanes ↦
    ρ.exists_dual_ker_eq_of_mem_reflectingHyperplanes H.property
  obtain ⟨c, _, hJ⟩ := ρ.exists_jacobian_eq_algebraMap_mul_prod_dual_inertia_sub_one hG hρ b ℓ hker
    hf.bijective_aeval.surjective
  -- Compare the degrees of the two sides of the factorization of the Jacobian.
  rw [← ρ.sum_card_dual_inertia_sub_one_eq_card_pseudoreflections hρ ℓ hker]
  refine DirectSum.degree_eq_of_mem_mem (homogeneousSubmodule K (Dual K V))
    (jacobian_mem_homogeneousSubmodule b d hf.homogeneous) ?_
    (ρ.dual.jacobian_ne_zero_of_surjective_aeval b hf.bijective_aeval.surjective)
  rw [hJ, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simpa using SetLike.prod_mem_graded (homogeneousSubmodule K (Dual K V)) (F := Finset.univ) _ _
    fun H _ ↦ SetLike.pow_mem_graded _ (ι_mem_homogeneousSubmodule K (Dual K V) (ℓ H))

/-- **The sum of the degrees of basic invariants, with tame hyperplane stabilizers.** Let a finite
group `G` act faithfully on `V`, and let the order of the pointwise stabilizer of each reflecting
hyperplane be invertible in `K`. If `Sym(V*)^G` has `n` basic invariants, of degrees `d i`, then
`∑ i, d i = n + N`, where `N` is the number of elements of `G` whose fixed space is a hyperplane.
The order of `G` may vanish in `K`, as for the symmetric groups in odd characteristic. -/
theorem sum_degrees_eq_add_card_pseudoreflections_of_forall_natCast_natCard_ne_zero [Finite G]
    (hG : ∀ H ∈ ρ.reflectingHyperplanes,
      (Nat.card {g : G // H ≤ (ρ g).fixedSubmodule} : K) ≠ 0) (hρ : Function.Injective ρ)
    (hf : ρ.dual.IsBasicInvariants f d) :
    ∑ i, d i =
      Nat.card ι + Nat.card {g : G // finrank K (V ⧸ (ρ g).fixedSubmodule) = 1} := by
  rw [← ρ.sum_degrees_sub_one_eq_card_pseudoreflections_of_forall_natCast_natCard_ne_zero hG hρ hf,
    Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (Nat.add_sub_cancel' (hf.degree_pos i)).symm

/-- **The sum of the degrees of basic invariants counts the pseudoreflections.** Let a finite group
`G` act faithfully on `V`, and let its order be invertible in `K`. If `Sym(V*)^G` has `n` basic
invariants, of degrees `d i`, then `∑ i, d i = n + N`, where `N` is the number of elements of `G`
whose fixed space is a hyperplane. -/
theorem sum_degrees_eq_add_card_pseudoreflections [NeZero (Nat.card G : K)]
    (hρ : Function.Injective ρ)
    (hf : ρ.dual.IsBasicInvariants f d) :
    ∑ i, d i =
      Nat.card ι + Nat.card {g : G // finrank K (V ⧸ (ρ g).fixedSubmodule) = 1} := by
  have : Finite G := Nat.finite_of_card_ne_zero (NeZero.of_neZero_natCast K).out
  exact ρ.sum_degrees_eq_add_card_pseudoreflections_of_forall_natCast_natCard_ne_zero
    (fun H _ ↦ ρ.natCast_natCard_subtype_le_fixedSubmodule_ne_zero (NeZero.ne _) H) hρ hf

end Representation
