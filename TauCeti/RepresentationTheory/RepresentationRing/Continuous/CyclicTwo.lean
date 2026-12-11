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
import TauCeti.GroupTheory.FiniteAbelian.Duality

/-!
# The representation ring of the cyclic group of order two

Let `C₂ = Multiplicative (ZMod 2)`, a finite discrete group, and let `σ` be the class in its
representation ring `R(C₂) = TauCeti.contRepRing ℂ C₂` of the sign line, on which the generator
acts by `-1` (`TauCeti.cyclicTwoSign`). This file computes
`R(C₂) ≃+* ℤ[X] ⧸ (X ^ 2 - 1)`, with `σ` corresponding to the root `X`
(`TauCeti.contRepRingCyclicTwoEquiv`). The representation ring is the integral group ring of the
character group of `C₂` (`TauCeti.repRingLinearCharacterEquiv`), the character group is
isomorphic to `C₂` itself with the sign character as generator, and `ℤ[C₂] ≅ ℤ[X] ⧸ (X ^ 2 - 1)`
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

/-- The sign character of `C₂` with values in `ℂˣ`. -/
private noncomputable abbrev sign : Multiplicative (ZMod 2) →* ℂˣ :=
  cyclicTwoSign ℂˣ

/-- The homomorphism from `C₂` to its character group sending the generator to the sign
character. -/
private noncomputable def signPowHom :
    Multiplicative (ZMod 2) →* (Multiplicative (ZMod 2) →* ℂˣ) where
  toFun g := sign ^ g.toAdd.val
  map_one' := by
    rw [toAdd_one, ZMod.val_zero]
    exact pow_zero (M := Multiplicative (ZMod 2) →* ℂˣ) _
  map_mul' x y := by
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ (cyclicTwoSign_sq ℂˣ), pow_add]

private theorem signPowHom_injective : Function.Injective signPowHom := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
  · rfl
  · refine absurd ?_ (cyclicTwoSign_ne_one (R := ℂˣ) (by norm_num [Units.ext_iff]))
    have h : sign ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))).val = 1 := hg
    rwa [toAdd_ofAdd, ZMod.val_one, pow_one (M := Multiplicative (ZMod 2) →* ℂˣ)] at h

/-- `C₂` is isomorphic to its character group, the generator corresponding to the sign
character. -/
private noncomputable def dualEquiv :
    Multiplicative (ZMod 2) ≃* (Multiplicative (ZMod 2) →* ℂˣ) :=
  have : Finite (Multiplicative (ZMod 2) →* ℂˣ) := Nat.finite_of_card_ne_zero (by
    rw [CommGroup.card_monoidHom_of_isAlgClosed]; exact Nat.card_pos.ne')
  MulEquiv.ofBijective signPowHom <| signPowHom_injective.bijective_of_nat_card_le
    (CommGroup.card_monoidHom_of_isAlgClosed _ ℂ).le

private theorem dualEquiv_apply (g : Multiplicative (ZMod 2)) :
    dualEquiv g = sign ^ g.toAdd.val :=
  (rfl)

/-- The two linear characters of `C₂` are `sign ^ 0 = 1` and `sign ^ 1 = sign`. -/
private noncomputable def finTwoEquiv : Fin 2 ≃ (Multiplicative (ZMod 2) →* ℂˣ) :=
  (Multiplicative.ofAdd : Fin 2 ≃ Multiplicative (ZMod 2)).trans dualEquiv.toEquiv

private theorem finTwoEquiv_apply (i : Fin 2) : finTwoEquiv i = sign ^ (i : ℕ) :=
  (rfl)

/-- **The representation ring of the cyclic group of order two is `ℤ[σ] ⧸ (σ ^ 2 - 1)`.** The
representation ring `R(C₂)` of continuous finite-dimensional complex representations of the
discrete group `Multiplicative (ZMod 2)` is isomorphic to `ℤ[X] ⧸ (X ^ 2 - 1)`, the class of the
sign line corresponding to the root `X`
(`TauCeti.contRepRingCyclicTwoEquiv_of_ofLinearCharacter_cyclicTwoSign`). -/
noncomputable def contRepRingCyclicTwoEquiv :
    contRepRing ℂ (Multiplicative (ZMod 2)) ≃+* AdjoinRoot (X ^ 2 - 1 : ℤ[X]) :=
  ((contRepRingEquivRepRing ℂ _).trans (repRingLinearCharacterEquiv ℂ _).symm).trans
    ((MonoidAlgebra.mapDomainRingEquiv (M := Multiplicative (ZMod 2) →* ℂˣ) ℤ dualEquiv.symm).trans
      (RootsOfUnityGroup.adjoinRootEquiv 2).symm.toRingEquiv)

/-- `TauCeti.contRepRingCyclicTwoEquiv` sends the class of the sign line
`FDRep.ofLinearCharacter (cyclicTwoSign ℂˣ)` to the root `X`. -/
@[simp]
theorem contRepRingCyclicTwoEquiv_of_ofLinearCharacter_cyclicTwoSign :
    contRepRingCyclicTwoEquiv (SplitK0.of (⟨FDRep.ofLinearCharacter (cyclicTwoSign ℂˣ),
        FDRep.isContinuous_of_discreteTopology _⟩ : ContFDRep ℂ (Multiplicative (ZMod 2)))) =
      AdjoinRoot.root _ := by
  have h : dualEquiv.symm sign = RootsOfUnityGroup.generator 2 := by
    rw [MulEquiv.symm_apply_eq, dualEquiv_apply, toAdd_ofAdd, ZMod.val_one,
      pow_one (M := Multiplicative (ZMod 2) →* ℂˣ)]
  simp [contRepRingCyclicTwoEquiv, h]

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
        (contRepRingCyclicTwoEquiv.symm (AdjoinRoot.root _) ^ (i : ℕ))
        (contRepRingCyclicTwoEquiv.symm (AdjoinRoot.root _) ^ (j : ℕ)) := by
  rw [contRepRingCyclicTwoProdBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    AddEquiv.coe_toIntLinearEquiv, RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_toAddEquiv,
    RingEquiv.symm_apply_eq, contRepRingEquivRepRing_apply,
    contRepRingToRepRing_contRepRingExternalTensor, contRepRingCyclicTwoEquiv_symm_root]
  simp [finTwoEquiv_apply, of_ofLinearCharacter_pow]

end TauCeti
