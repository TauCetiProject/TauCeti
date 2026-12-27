/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Algebra.MonoidAlgebra.CyclicTwo
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous.External
public import TauCeti.RepresentationTheory.RepresentationRing.LinearCharacter
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.AdjoinRoot

/-!
# The representation ring of the cyclic group of order two

Let `C₂ = Multiplicative (ZMod 2)`, a finite discrete group, and let `σ` be the class in its
representation ring `R(C₂) = TauCeti.contRepRing ℂ C₂` of the sign line, on which the generator
acts by `-1` (`TauCeti.cyclicTwoSign`). This file computes
`R(C₂) ≃+* ℤ[X] ⧸ (X ^ 2 - 1)`, with `σ` corresponding to the root `X`
(`TauCeti.contRepRingCyclicTwoEquiv`). The representation ring is the integral group ring of the
character group of `C₂` (`TauCeti.repRingLinearCharacterEquiv`), the character group is
isomorphic to `C₂` itself with the sign character as generator
(`TauCeti.cyclicTwoSignPowEquiv`), and `ℤ[C₂] ≅ ℤ[X] ⧸ (X ^ 2 - 1)`
(`TauCeti.RootsOfUnityGroup.adjoinRootEquiv`). In particular `R(C₂)` has rank `2`
(`TauCeti.finrank_contRepRing_cyclicTwo`).

Its external product with itself lands in `R(C₂ × C₂)`, of rank `4`
(`TauCeti.finrank_contRepRing_cyclicTwo_prod`), and the four external products
`σ ^ i ⊠ σ ^ j`, `i j < 2`, form a `ℤ`-basis of it (`TauCeti.contRepRingCyclicTwoProdBasis`).

## Main definitions

* `TauCeti.contRepRingCyclicTwoEquiv`: the ring isomorphism `R(C₂) ≃+* ℤ[X] ⧸ (X ^ 2 - 1)`.
* `TauCeti.contRepRingCyclicTwoProdBasis`: the basis `σ ^ i ⊠ σ ^ j` of `R(C₂ × C₂)`.

## Main statements

* `TauCeti.contRepRingCyclicTwoEquiv_of_ofLinearCharacter_cyclicTwoSign` and
  `TauCeti.contRepRingCyclicTwoEquiv_symm_root`: the class of the sign line corresponds to the
  root `X`.
* `TauCeti.finrank_contRepRing_cyclicTwo` and `TauCeti.finrank_contRepRing_cyclicTwo_prod`: the
  ranks `2` and `4`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), §3.1 and §9.1.
* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2, for the representation ring as
  the coefficient ring of equivariant K-theory.
-/

public section

open Polynomial

namespace TauCeti

/-- The two linear characters of `C₂` are `sign ^ 0 = 1` and `sign ^ 1 = sign`. -/
private noncomputable def finTwoEquiv : Fin 2 ≃ (Multiplicative (ZMod 2) →* ℂˣ) :=
  (ZMod.finEquiv 2).toEquiv.trans
    (Multiplicative.ofAdd.trans (cyclicTwoSignPowEquiv ℂ).toEquiv)

private theorem finTwoEquiv_apply (i : Fin 2) : finTwoEquiv i = cyclicTwoSign ℂˣ ^ (i : ℕ) := by
  fin_cases i <;> ext <;> simp [finTwoEquiv]

/-- **The representation ring of the cyclic group of order two is `ℤ[σ] ⧸ (σ ^ 2 - 1)`.** The
representation ring `R(C₂)` of continuous finite-dimensional complex representations of the
discrete group `Multiplicative (ZMod 2)` is isomorphic to `ℤ[X] ⧸ (X ^ 2 - 1)`, the class of the
sign line corresponding to the root `X`
(`TauCeti.contRepRingCyclicTwoEquiv_of_ofLinearCharacter_cyclicTwoSign`). -/
noncomputable def contRepRingCyclicTwoEquiv :
    contRepRing ℂ (Multiplicative (ZMod 2)) ≃+* AdjoinRoot (X ^ 2 - 1 : ℤ[X]) :=
  ((contRepRingEquivRepRing ℂ _).trans (repRingLinearCharacterEquiv ℂ _).symm).trans
    ((MonoidAlgebra.mapDomainRingEquiv (M := Multiplicative (ZMod 2) →* ℂˣ) ℤ
        (cyclicTwoSignPowEquiv ℂ).symm).trans
      (RootsOfUnityGroup.adjoinRootEquiv 2).symm.toRingEquiv)

/-- `TauCeti.contRepRingCyclicTwoEquiv` sends the class of the sign line
`FDRep.ofLinearCharacter (cyclicTwoSign ℂˣ)` to the root `X`. -/
@[simp]
theorem contRepRingCyclicTwoEquiv_of_ofLinearCharacter_cyclicTwoSign :
    contRepRingCyclicTwoEquiv (SplitK0.of (⟨FDRep.ofLinearCharacter (cyclicTwoSign ℂˣ),
        FDRep.isContinuous_of_discreteTopology _⟩ : ContFDRep ℂ (Multiplicative (ZMod 2)))) =
      AdjoinRoot.root _ := by
  simp [contRepRingCyclicTwoEquiv]

/-- The inverse of `TauCeti.contRepRingCyclicTwoEquiv` sends the root `X` to the class of the sign
line `FDRep.ofLinearCharacter (cyclicTwoSign ℂˣ)`. -/
@[simp]
theorem contRepRingCyclicTwoEquiv_symm_root :
    contRepRingCyclicTwoEquiv.symm (AdjoinRoot.root _) =
      SplitK0.of (⟨FDRep.ofLinearCharacter (cyclicTwoSign ℂˣ),
        FDRep.isContinuous_of_discreteTopology _⟩ : ContFDRep ℂ (Multiplicative (ZMod 2))) := by
  rw [RingEquiv.symm_apply_eq, contRepRingCyclicTwoEquiv_of_ofLinearCharacter_cyclicTwoSign]

/-- **`R(C₂)` has rank `2`.** -/
theorem finrank_contRepRing_cyclicTwo :
    Module.finrank ℤ (contRepRing ℂ (Multiplicative (ZMod 2))) = 2 := by
  simp [finrank_contRepRing_eq_natCard]

/-- **`R(C₂ × C₂)` has rank `4`.** -/
theorem finrank_contRepRing_cyclicTwo_prod :
    Module.finrank ℤ
      (contRepRing ℂ (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) = 4 := by
  simp [finrank_contRepRing_eq_natCard]

/-- **The external products `σ ^ i ⊠ σ ^ j` form a `ℤ`-basis of `R(C₂ × C₂)`**, where `σ` is the
class of the sign line and `i j < 2` (`TauCeti.contRepRingCyclicTwoProdBasis_apply`). -/
noncomputable def contRepRingCyclicTwoProdBasis :
    Module.Basis (Fin 2 × Fin 2) ℤ
      (contRepRing ℂ (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) :=
  ((repRingLinearCharacterProdBasis ℂ _ _).reindex
    (finTwoEquiv.prodCongr finTwoEquiv).symm).map
      (contRepRingEquivRepRing ℂ _).symm.toAddEquiv.toIntLinearEquiv

@[simp]
theorem contRepRingCyclicTwoProdBasis_apply (i j : Fin 2) :
    contRepRingCyclicTwoProdBasis (i, j) =
      contRepRingExternalTensor ℂ _ _
        (SplitK0.of (⟨FDRep.ofLinearCharacter (cyclicTwoSign ℂˣ),
          FDRep.isContinuous_of_discreteTopology _⟩ : ContFDRep ℂ (Multiplicative (ZMod 2))) ^
            (i : ℕ))
        (SplitK0.of (⟨FDRep.ofLinearCharacter (cyclicTwoSign ℂˣ),
          FDRep.isContinuous_of_discreteTopology _⟩ : ContFDRep ℂ (Multiplicative (ZMod 2))) ^
            (j : ℕ)) := by
  apply (contRepRingEquivRepRing ℂ _).injective
  simp [contRepRingCyclicTwoProdBasis, contRepRingToRepRing_contRepRingExternalTensor,
    contRepRingToRepRing_of, finTwoEquiv_apply, ← of_ofLinearCharacter_pow,
    repRingExternalTensor_of_ofLinearCharacter, -repRingExternalTensor_of_of]

end TauCeti
