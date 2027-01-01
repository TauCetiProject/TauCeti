/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.IntegralOrder.Discriminant.ReducedTrace
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.DiscreteValuationRing.Etale
import TauCeti.RingTheory.IntegralOrder.BaseChange
import TauCeti.RingTheory.IntegralOrder.Discriminant.SemisimpleFiber

/-!
# Orders over Henselian discrete valuation rings away from the discriminant ideal

Let `R` be an integrally closed domain with fraction field `F`, and `Λ` an `R`-order in a semisimple
`F`-algebra `B`. Let `A` be an `R`-algebra which is a Henselian discrete valuation ring with finite
residue field `k`, such that `R → k` is surjective and its kernel does not contain the discriminant
ideal of `Λ`; for instance the completion of a Dedekind domain `R` at a prime with finite residue
field. Then `A ⊗[R] Λ` is a finite product of matrix algebras `M_{n_i}(S_i)` over discrete valuation
rings `S_i`, finite étale over `A`, in which the uniformizers of `A` remain uniformizers
(`IsOrder.exists_algEquiv_pi_matrix_isDiscreteValuationRing_of_not_discrIdeal_le`).

Let `K` be the fraction field of `A`. Equivalently, there are finite extensions `L_i` of `K`, in
which the integral closures `𝒪_i` of `A` are étale over `A`, such that `A ⊗ Λ ≃ ∏ M_{n_i}(𝒪_i)`,
compatibly with an isomorphism `K ⊗ B ≃ ∏ M_{n_i}(L_i)`
(`IsOrder.exists_algEquiv_pi_matrix_integralClosure_of_not_discrIdeal_le`).

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Proposition 1.1.1.17.
* I. Reiner, *Maximal Orders*, §25.
-/

public section

open IsLocalRing
open scoped nonZeroDivisors TensorProduct

namespace TauCeti.IntegralOrder.IsOrder

universe u v

variable {R F : Type*} {B : Type v} [CommRing R] [IsIntegrallyClosed R] [Field F] [Ring B]
  [Algebra R F] [IsFractionRing R F] [Algebra F B] [Algebra R B] [IsScalarTower R F B]
  [IsSemisimpleRing B] {Λ : Subalgebra R B}

/-- **An order over a Henselian discrete valuation ring away from its discriminant ideal.** Let `A`
be an `R`-algebra which is a Henselian discrete valuation ring with finite residue field `k`, such
that the map from `R` to `k` is surjective and its kernel does not contain the discriminant ideal of
the `R`-order `Λ`. Then `A ⊗[R] Λ` is a finite product of matrix algebras over discrete valuation
rings `S i`, which are finite étale over `A` and in which every uniformizer of `A` remains a
uniformizer. -/
theorem exists_algEquiv_pi_matrix_isDiscreteValuationRing_of_not_discrIdeal_le (hΛ : IsOrder F Λ)
    (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [HenselianRing A (maximalIdeal A)] [Finite (ResidueField A)] [Algebra R A]
    (hA : Function.Surjective (algebraMap R (ResidueField A)))
    (h : ¬ discrIdeal F Λ ≤ RingHom.ker (algebraMap R (ResidueField A))) :
    ∃ (r : ℕ) (n : Fin r → ℕ) (S : Fin r → Type (max u v)) (_ : ∀ i, CommRing (S i))
      (_ : ∀ i, IsDomain (S i)) (_ : ∀ i, Algebra A (S i)),
      (∀ i, NeZero (n i)) ∧ (∀ i, IsDiscreteValuationRing (S i)) ∧
        (∀ i, Module.Finite A (S i)) ∧ (∀ i, Algebra.Etale A (S i)) ∧
        (∀ i, ∀ π : A, Irreducible π → Irreducible (algebraMap A (S i) π)) ∧
        Nonempty (A ⊗[R] Λ ≃ₐ[A] ∀ i, Matrix (Fin (n i)) (Fin (n i)) (S i)) := by
  obtain ⟨r, n, S, _, _, hn, _, _, _, he⟩ :=
    hΛ.exists_algEquiv_pi_matrix_etale_of_not_discrIdeal_le A hA h
  have key (i : Fin r) : ∃ (_ : IsDomain (S i)) (_ : IsDiscreteValuationRing (S i)),
      ∀ π : A, Irreducible π → Irreducible (algebraMap A (S i) π) := by
    have : Module.Free A (S i) := Module.free_of_flat_of_isLocalRing
    exact IsDiscreteValuationRing.exists_isDiscreteValuationRing_of_etale
  choose hdom hdvr hirr using key
  exact ⟨r, n, S, inferInstance, hdom, inferInstance, hn, hdvr, inferInstance, inferInstance, hirr,
    he⟩

/-- **An order over a Henselian discrete valuation ring away from its discriminant ideal is a
product of matrix algebras over integral closures.** Let `A` be an `R`-algebra which is a Henselian
discrete valuation ring with finite residue field `k` and fraction field `K`, such that the map from
`R` to `k` is surjective and its kernel does not contain the discriminant ideal of the `R`-order `Λ`
in `B`. There are finite extensions `L i` of `K` in which the integral closures of `A` are étale
over `A`, an isomorphism of `A ⊗[R] Λ` with a product of matrix algebras over these integral
closures, and a compatible isomorphism of `K ⊗[F] B` with the product of the matrix algebras over
the fields `L i`. -/
theorem exists_algEquiv_pi_matrix_integralClosure_of_not_discrIdeal_le (hΛ : IsOrder F Λ)
    (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [HenselianRing A (maximalIdeal A)] [Finite (ResidueField A)] [Algebra R A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra F K] [Algebra R K]
    [IsScalarTower R A K] [IsScalarTower R F K]
    (hA : Function.Surjective (algebraMap R (ResidueField A)))
    (h : ¬ discrIdeal F Λ ≤ RingHom.ker (algebraMap R (ResidueField A))) :
    ∃ (r : ℕ) (n : Fin r → ℕ) (L : Fin r → Type (max u v)) (_ : ∀ i, Field (L i))
      (_ : ∀ i, Algebra K (L i)) (_ : ∀ i, Algebra A (L i)) (_ : ∀ i, IsScalarTower A K (L i)),
      (∀ i, NeZero (n i)) ∧ (∀ i, FiniteDimensional K (L i)) ∧
        (∀ i, Algebra.Etale A (integralClosure A (L i))) ∧
        ∃ (e : A ⊗[R] Λ ≃ₐ[A] ∀ i, Matrix (Fin (n i)) (Fin (n i)) (integralClosure A (L i)))
          (e' : K ⊗[F] B ≃ₐ[K] ∀ i, Matrix (Fin (n i)) (Fin (n i)) (L i)),
          ∀ (x : Λ) (i : Fin r), e' (1 ⊗ₜ (x : B)) i =
            (e (1 ⊗ₜ x) i).map (algebraMap (integralClosure A (L i)) (L i)) := by
  obtain ⟨r, n, S, _, _, _, hn, _, _, _, _, ⟨e⟩⟩ :=
    hΛ.exists_algEquiv_pi_matrix_isDiscreteValuationRing_of_not_discrIdeal_le A hA h
  have key (i : Fin r) : ∃ (L : Type (max u v)) (_ : Field L) (_ : Algebra K L) (_ : Algebra A L)
      (_ : IsScalarTower A K L), FiniteDimensional K L ∧
        Nonempty (S i ≃ₐ[A] integralClosure A L) := by
    have : Module.Free A (S i) := Module.free_of_flat_of_isLocalRing
    let L := FractionRing (S i)
    let : Algebra K L := (IsFractionRing.lift (K := K)
      (FaithfulSMul.algebraMap_injective A L)).toAlgebra
    have : IsScalarTower A K L := .of_algebraMap_eq fun x ↦
      (IsFractionRing.lift_algebraMap _ x).symm
    have : IsIntegralClosure (S i) A L := inferInstance
    have : Algebra.IsAlgebraic A L := .trans A (S i) L
    have : Algebra.IsAlgebraic K L := (IsFractionRing.comap_isAlgebraic_iff (A := A)).mp ‹_›
    have := IsIntegralClosure.isLocalization A K L (S i)
    exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
      .of_isLocalization A (S i) A⁰, ⟨IsIntegralClosure.equiv A (S i) L (integralClosure A L)⟩⟩
  choose L _ _ _ _ hL f using key
  have hint (i : Fin r) : Algebra.Etale A (integralClosure A (L i)) := .of_equiv (f i).some
  let e₀ : A ⊗[R] Λ ≃ₐ[A] ∀ i, Matrix (Fin (n i)) (Fin (n i)) (integralClosure A (L i)) :=
    e.trans (AlgEquiv.piCongrRight fun i ↦ (f i).some.mapMatrix)
  exact ⟨r, n, L, inferInstance, inferInstance, inferInstance, inferInstance, hn, hL, hint, e₀,
    hΛ.exists_algEquiv_pi_matrix_of_integralClosure e₀⟩

end TauCeti.IntegralOrder.IsOrder
