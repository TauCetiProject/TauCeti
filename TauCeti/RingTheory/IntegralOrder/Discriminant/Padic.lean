/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.RingTheory.IntegralOrder.Discriminant.ReducedTrace
import Mathlib.Algebra.CharP.Quotient
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.IntegralOrder.Discriminant.DiscreteValuationRing

/-!
# Orders over the `p`-adic integers at the primes not dividing the discriminant

Let `Λ` be an order in a finite-dimensional semisimple `ℚ`-algebra `B`, and `p` a prime not dividing
its reduced trace discriminant. Then `ℤ_p ⊗ Λ` is a finite product of matrix algebras `M_{n_i}(S_i)`
over discrete valuation rings `S_i` which are finite étale over `ℤ_p`
(`TauCeti.IntegralOrder.IsOrder.exists_algEquiv_pi_matrix_isDiscreteValuationRing`). Equivalently,
there are finite unramified extensions `L_i` of `ℚ_p`, with rings of integers `𝒪_i`, such that
`ℤ_p ⊗ Λ ≃ ∏ M_{n_i}(𝒪_i)`, compatibly with an isomorphism `ℚ_p ⊗ B ≃ ∏ M_{n_i}(L_i)`
(`TauCeti.IntegralOrder.IsOrder.exists_algEquiv_pi_matrix_integralClosure`).

Here unramified means that `𝒪_i`, the integral closure of `ℤ_p` in `L_i`, is étale over `ℤ_p`. Both
statements are special cases of those for orders over Henselian discrete valuation rings in
`TauCeti.RingTheory.IntegralOrder.Discriminant.DiscreteValuationRing`.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Proposition 1.1.1.17.
* I. Reiner, *Maximal Orders*, §25.
-/

public section

open IsLocalRing
open scoped TensorProduct

namespace TauCeti.IntegralOrder.IsOrder

universe v

/-- Every element of the residue field of `ℤ_p` is the class of an integer. -/
private theorem surjective_algebraMap_int_residueField (p : ℕ) [Fact p.Prime] :
    Function.Surjective (algebraMap ℤ (ResidueField ℤ_[p])) := fun y ↦ by
  obtain ⟨x, rfl⟩ := residue_surjective y
  refine ⟨x.zmodRepr, ?_⟩
  have := (residue_eq_zero_iff _).mpr x.zmodRepr_spec.2
  rw [map_sub, sub_eq_zero, map_natCast] at this
  rw [this, map_natCast]

variable {B : Type v} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] [IsSemisimpleRing B]
  {Λ : Subalgebra ℤ B}

/-- A prime not dividing the discriminant of `Λ` generates an ideal not containing the discriminant
ideal. -/
private theorem not_discrIdeal_le_ker_algebraMap_residueField (hΛ : IsOrder ℚ Λ) (p : ℕ)
    [Fact p.Prime] (h : ¬ (p : ℤ) ∣ hΛ.discr) :
    ¬ discrIdeal ℚ Λ ≤ RingHom.ker (algebraMap ℤ (ResidueField ℤ_[p])) := by
  have hker : RingHom.ker (algebraMap ℤ (ResidueField ℤ_[p])) = Ideal.span {(p : ℤ)} :=
    CharP.ker_intAlgebraMap_eq_span p
  rwa [hker, hΛ.discrIdeal_eq_span_discr, Ideal.span_singleton_le_span_singleton]

/-- **An order at a prime not dividing its discriminant.** Let `p` be a prime not dividing the
reduced trace discriminant of an order `Λ` in a finite-dimensional semisimple `ℚ`-algebra. Then
`ℤ_p ⊗ Λ` is a finite product of matrix algebras over discrete valuation rings `S i`, which are
finite étale over `ℤ_p` and have uniformizer `p`. -/
theorem exists_algEquiv_pi_matrix_isDiscreteValuationRing (hΛ : IsOrder ℚ Λ) (p : ℕ)
    [Fact p.Prime] (h : ¬ (p : ℤ) ∣ hΛ.discr) :
    ∃ (r : ℕ) (n : Fin r → ℕ) (S : Fin r → Type v) (_ : ∀ i, CommRing (S i))
      (_ : ∀ i, IsDomain (S i)) (_ : ∀ i, Algebra ℤ_[p] (S i)),
      (∀ i, NeZero (n i)) ∧ (∀ i, IsDiscreteValuationRing (S i)) ∧
        (∀ i, Module.Finite ℤ_[p] (S i)) ∧ (∀ i, Algebra.Etale ℤ_[p] (S i)) ∧
        (∀ i, Irreducible (p : S i)) ∧
        Nonempty (ℤ_[p] ⊗[ℤ] Λ ≃ₐ[ℤ_[p]] ∀ i, Matrix (Fin (n i)) (Fin (n i)) (S i)) := by
  obtain ⟨r, n, S, _, _, _, hn, hS, hfin, het, hirr, he⟩ :=
    hΛ.exists_algEquiv_pi_matrix_isDiscreteValuationRing_of_not_discrIdeal_le ℤ_[p]
      (surjective_algebraMap_int_residueField p)
      (hΛ.not_discrIdeal_le_ker_algebraMap_residueField p h)
  exact ⟨r, n, S, inferInstance, inferInstance, inferInstance, hn, hS, hfin, het,
    fun i ↦ by simpa using hirr i p PadicInt.irreducible_p, he⟩

/-- **An order at a prime not dividing its discriminant is a product of matrix algebras over the
integers of unramified extensions.** Let `p` be a prime not dividing the reduced trace discriminant
of an order `Λ` in a finite-dimensional semisimple `ℚ`-algebra `B`. There are finite extensions
`L i` of `ℚ_p` whose rings of integers, the integral closures of `ℤ_p`, are étale over `ℤ_p`, an
isomorphism of `ℤ_p ⊗ Λ` with a product of matrix algebras over these rings of integers, and a
compatible isomorphism of `ℚ_p ⊗ B` with the product of the matrix algebras over the fields
`L i`. -/
theorem exists_algEquiv_pi_matrix_integralClosure (hΛ : IsOrder ℚ Λ) (p : ℕ) [Fact p.Prime]
    (h : ¬ (p : ℤ) ∣ hΛ.discr) :
    ∃ (r : ℕ) (n : Fin r → ℕ) (L : Fin r → Type v) (_ : ∀ i, Field (L i))
      (_ : ∀ i, Algebra ℚ_[p] (L i)) (_ : ∀ i, Algebra ℤ_[p] (L i))
      (_ : ∀ i, IsScalarTower ℤ_[p] ℚ_[p] (L i)),
      (∀ i, NeZero (n i)) ∧ (∀ i, FiniteDimensional ℚ_[p] (L i)) ∧
        (∀ i, Algebra.Etale ℤ_[p] (integralClosure ℤ_[p] (L i))) ∧
        ∃ (e : ℤ_[p] ⊗[ℤ] Λ ≃ₐ[ℤ_[p]]
            ∀ i, Matrix (Fin (n i)) (Fin (n i)) (integralClosure ℤ_[p] (L i)))
          (e' : ℚ_[p] ⊗[ℚ] B ≃ₐ[ℚ_[p]] ∀ i, Matrix (Fin (n i)) (Fin (n i)) (L i)),
          ∀ (x : Λ) (i : Fin r), e' (1 ⊗ₜ (x : B)) i =
            (e (1 ⊗ₜ x) i).map (algebraMap (integralClosure ℤ_[p] (L i)) (L i)) :=
  hΛ.exists_algEquiv_pi_matrix_integralClosure_of_not_discrIdeal_le ℤ_[p] ℚ_[p]
    (surjective_algebraMap_int_residueField p)
    (hΛ.not_discrIdeal_le_ker_algebraMap_residueField p h)

end TauCeti.IntegralOrder.IsOrder
