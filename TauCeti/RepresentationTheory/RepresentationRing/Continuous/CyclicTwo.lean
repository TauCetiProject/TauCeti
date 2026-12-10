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
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The representation ring of the cyclic group of order two

Let `C₂ = Multiplicative (ZMod 2)`, a finite discrete group, and let `σ` be the class in its
representation ring `R(C₂) = TauCeti.contRepRing ℂ C₂` of the sign line, on which the generator
acts by `-1` (`TauCeti.cyclicTwoSign`). This file computes
`R(C₂) ≃+* ℤ[X] ⧸ (X ^ 2 - 1)`, with `σ` corresponding to the root `X`
(`TauCeti.contRepRingCyclicTwoEquiv`): `σ ^ 2 = 1` because the sign character squares to the
trivial one, and `1, σ` is a `ℤ`-basis of `R(C₂)` because the trivial and the sign characters are
the two linear characters of `C₂`, whose classes form a basis
(`TauCeti.repRingLinearCharacterBasis`). In particular `R(C₂)` has rank `2`
(`TauCeti.finrank_contRepRing_cyclicTwo`).

Its external product with itself lands in `R(C₂ × C₂)`, of rank `4`
(`TauCeti.finrank_contRepRing_cyclicTwo_prod`), and the four external products
`σ ^ i ⊠ σ ^ j`, `i j < 2`, form a `ℤ`-basis of it (`TauCeti.contRepRingCyclicTwoProdBasis`).

## Main definitions

* `TauCeti.contRepRingCyclicTwoEquiv`: the ring isomorphism `R(C₂) ≃+* ℤ[X] ⧸ (X ^ 2 - 1)`.
* `TauCeti.contRepRingCyclicTwoProdBasis`: the basis `σ ^ i ⊠ σ ^ j` of `R(C₂ × C₂)`.

## Main statements

* `TauCeti.contRepRingCyclicTwoEquiv_symm_root`: the root `X` corresponds to the sign line.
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

private theorem sign_ne_one : sign ≠ 1 := by
  intro h
  have h' := congrArg (fun χ : Multiplicative (ZMod 2) →* ℂˣ => (χ (Multiplicative.ofAdd 1) : ℂ)) h
  norm_num [sign] at h'

private theorem sign_sq : sign ^ 2 = 1 := by
  ext g
  simp [sign, cyclicTwoSign_apply, ← pow_mul, pow_mul']

private theorem sign_pow_injective : Function.Injective fun i : Fin 2 => sign ^ (i : ℕ) := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd ((pow_zero sign).symm.trans (h.trans (pow_one sign))).symm sign_ne_one
  · exact absurd ((pow_one sign).symm.trans (h.trans (pow_zero sign))) sign_ne_one
  · rfl

/-- The class of the sign line in the representation ring of all finite-dimensional
representations. -/
private noncomputable abbrev signClass : repRing ℂ (Multiplicative (ZMod 2)) :=
  SplitK0.of (FDRep.ofLinearCharacter sign)

private theorem signClass_sq : signClass ^ 2 = 1 := by
  rw [← of_ofLinearCharacter_pow, sign_sq, FDRep.ofLinearCharacter_one, SplitK0.one_def]

private theorem monic_X_sq_sub_one : (X ^ 2 - 1 : ℤ[X]).Monic := by
  simpa using monic_X_pow_sub_C (1 : ℤ) two_ne_zero

/-- The ring homomorphism `ℤ[X] ⧸ (X ^ 2 - 1) → R(C₂)` sending `X` to the sign class. -/
private noncomputable def adjoinRootToRepRing :
    AdjoinRoot (X ^ 2 - 1 : ℤ[X]) →+* repRing ℂ (Multiplicative (ZMod 2)) :=
  AdjoinRoot.lift (Int.castRingHom _) signClass (by simp [signClass_sq])

private theorem card_monoidHom : Nat.card (Multiplicative (ZMod 2) →* ℂˣ) = 2 := by
  have : NeZero (Monoid.exponent (Multiplicative (ZMod 2))) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]

/-- The two linear characters of `C₂` are `sign ^ 0 = 1` and `sign ^ 1 = sign`. -/
private noncomputable def finTwoEquiv : Fin 2 ≃ (Multiplicative (ZMod 2) →* ℂˣ) :=
  have : Finite (Multiplicative (ZMod 2) →* ℂˣ) := Nat.finite_of_card_ne_zero (by
    rw [card_monoidHom]; exact two_ne_zero)
  Equiv.ofBijective (fun i => sign ^ (i : ℕ)) <| Function.Injective.bijective_of_nat_card_le
    sign_pow_injective
    (by rw [card_monoidHom, Nat.card_eq_fintype_card, Fintype.card_fin])

private theorem finTwoEquiv_apply (i : Fin 2) : finTwoEquiv i = sign ^ (i : ℕ) :=
  (rfl)

private theorem adjoinRootToRepRing_bijective : Function.Bijective adjoinRootToRepRing := by
  let pb := AdjoinRoot.powerBasis' monic_X_sq_sub_one
  have hdim : pb.dim = 2 := by
    simp only [pb, AdjoinRoot.powerBasis'_dim]
    simpa using natDegree_X_pow_sub_C (n := 2) (1 : ℤ)
  let b := repRingLinearCharacterBasis ℂ (Multiplicative (ZMod 2))
  let e := pb.basis.equiv b ((finCongr hdim).trans finTwoEquiv)
  -- `adjoinRootToRepRing` sends the power basis `X ^ i` to the basis of linear characters.
  have h : adjoinRootToRepRing.toAddMonoidHom.toIntLinearMap = e.toLinearMap :=
    pb.basis.ext fun i => by
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Equiv.trans_apply,
        finTwoEquiv_apply, repRingLinearCharacterBasis_apply, of_ofLinearCharacter_pow,
        PowerBasis.coe_basis]
      simp [adjoinRootToRepRing, pb]
  have h' : ⇑adjoinRootToRepRing = ⇑e := congrArg DFunLike.coe h
  rw [h']
  exact e.bijective

/-- **The representation ring of the cyclic group of order two is `ℤ[σ] ⧸ (σ ^ 2 - 1)`.** The
representation ring `R(C₂)` of continuous finite-dimensional complex representations of the
discrete group `Multiplicative (ZMod 2)` is isomorphic to `ℤ[X] ⧸ (X ^ 2 - 1)`, the root `X`
corresponding to the class of the sign line (`TauCeti.contRepRingCyclicTwoEquiv_symm_root`). -/
noncomputable def contRepRingCyclicTwoEquiv :
    contRepRing ℂ (Multiplicative (ZMod 2)) ≃+* AdjoinRoot (X ^ 2 - 1 : ℤ[X]) :=
  (contRepRingEquivRepRing ℂ _).trans
    (RingEquiv.ofBijective adjoinRootToRepRing adjoinRootToRepRing_bijective).symm

/-- The inverse of `TauCeti.contRepRingCyclicTwoEquiv` sends the root `X` to the class of the sign
line `FDRep.ofLinearCharacter (cyclicTwoSign ℂˣ)`. -/
@[simp]
theorem contRepRingCyclicTwoEquiv_symm_root :
    contRepRingCyclicTwoEquiv.symm (AdjoinRoot.root _) =
      SplitK0.of (⟨FDRep.ofLinearCharacter (cyclicTwoSign ℂˣ),
        FDRep.isContinuous_of_discreteTopology _⟩ : ContFDRep ℂ (Multiplicative (ZMod 2))) := by
  rw [contRepRingCyclicTwoEquiv, RingEquiv.symm_trans_apply, RingEquiv.symm_symm,
    RingEquiv.ofBijective_apply, ← contRepRingEquivRepRing_symm_of]
  simp [adjoinRootToRepRing]

/-- **`R(C₂)` has rank `2`.** -/
theorem finrank_contRepRing_cyclicTwo :
    Module.finrank ℤ (contRepRing ℂ (Multiplicative (ZMod 2))) = 2 := by
  rw [(contRepRingEquivRepRing ℂ _).toAddEquiv.toIntLinearEquiv.finrank_eq,
    finrank_repRing_eq_natCard,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- **`R(C₂ × C₂)` has rank `4`.** -/
theorem finrank_contRepRing_cyclicTwo_prod :
    Module.finrank ℤ
      (contRepRing ℂ (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) = 4 := by
  rw [(contRepRingEquivRepRing ℂ _).toAddEquiv.toIntLinearEquiv.finrank_eq,
    finrank_repRing_eq_natCard,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_multiplicative, ZMod.card]

/-- **The external square of `R(C₂)` is a basis of `R(C₂ × C₂)`**: the four external products
`σ ^ i ⊠ σ ^ j`, `i j < 2`, of the powers of the sign class form a `ℤ`-basis
(`TauCeti.contRepRingCyclicTwoProdBasis_apply`). -/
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
    Equiv.symm_symm, AddEquiv.coe_toIntLinearEquiv, RingEquiv.toAddEquiv_eq_coe,
    RingEquiv.coe_toAddEquiv, RingEquiv.symm_apply_eq, contRepRingEquivRepRing_apply,
    contRepRingToRepRing_contRepRingExternalTensor, map_pow (contRepRingToRepRing ℂ _),
    map_pow (contRepRingToRepRing ℂ _),
    contRepRingCyclicTwoEquiv_symm_root, contRepRingToRepRing_of,
    repRingLinearCharacterProdBasis_apply, Equiv.prodCongr_apply, Prod.map_apply,
    finTwoEquiv_apply, finTwoEquiv_apply, of_ofLinearCharacter_pow,
    of_ofLinearCharacter_pow]

end TauCeti
