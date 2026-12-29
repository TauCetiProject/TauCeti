/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.Charpoly.Permutation

/-!
# Characteristic polynomials of permutation representations

For a group `G` acting on a finite set `Ω`, the characteristic polynomial of `g : G` in the
permutation representation `Representation.ofMulAction R G Ω` is `∏ (X ^ d - 1)`, and its reverse
`det (1 - X g)` is `∏ (1 - X ^ d)`, where `d` ranges over the full cycle type of the permutation
`MulAction.toPerm g` of `Ω`.

In characteristic zero, the characteristic polynomial determines the full cycle type
(`Equiv.Perm.charpoly_lmapDomain_eq_iff`). In prime characteristic `p`, a `p`-cycle and the
identity on `p` points have the same characteristic polynomial `X ^ p - 1 = (X - 1) ^ p`.
For the stronger hypothesis of an equivalence of representations, see
`Representation.Equiv.fullCycleType_toPerm_eq` in
`TauCeti.RepresentationTheory.OfMulAction.QuotientToInvariants`.

## Main results

* `Representation.coeffLinearEquiv_conj_ofMulAction`: `MonoidAlgebra.coeffLinearEquiv` intertwines
  `ofMulAction` with `Finsupp.lmapDomain` for `MulAction.toPerm`.
* `Representation.charpoly_ofMulAction_eq`: the characteristic polynomial of `ofMulAction R G Ω g`
  equals that of `Finsupp.lmapDomain R R (MulAction.toPerm g : Equiv.Perm Ω)`.
* `Representation.charpoly_ofMulAction`, `Representation.reverse_charpoly_ofMulAction`: the
  characteristic polynomial and reversed characteristic polynomial of a permutation representation
  at an element `g` in terms of `MulAction.toPerm g`.
* `Representation.charpoly_ofMulAction_map`: the characteristic polynomial of a permutation
  representation commutes with every change of coefficient ring.
-/

public section

open Polynomial

namespace Representation

variable {R G Ω : Type*} [CommRing R] [Group G] [MulAction G Ω]

/-- `MonoidAlgebra.coeffLinearEquiv R` conjugates the permutation representation of `g` to
`Finsupp.lmapDomain R R (MulAction.toPerm g : Equiv.Perm Ω)`. -/
theorem coeffLinearEquiv_conj_ofMulAction (g : G) :
    (MonoidAlgebra.coeffLinearEquiv R).conj (ofMulAction R G Ω g) =
      Finsupp.lmapDomain R R (MulAction.toPerm g : Equiv.Perm Ω) := by
  apply Finsupp.lhom_ext
  intro x r
  simp [LinearEquiv.conj_apply, MonoidAlgebra.coeffLinearEquiv_symm_apply,
    MonoidAlgebra.ofCoeff_single, ofMulAction_single, MonoidAlgebra.coeff_single]

/-- The characteristic polynomial of `g` in the permutation representation of a finite `G`-set
`Ω` equals that of `Finsupp.lmapDomain R R (MulAction.toPerm g : Equiv.Perm Ω)`. -/
theorem charpoly_ofMulAction_eq [Finite Ω] (g : G) :
    (ofMulAction R G Ω g).charpoly =
      (Finsupp.lmapDomain R R (MulAction.toPerm g : Equiv.Perm Ω)).charpoly := by
  rw [← coeffLinearEquiv_conj_ofMulAction g, LinearEquiv.charpoly_conj]

variable [Fintype Ω] [DecidableEq Ω]

/-- The characteristic polynomial of `g` in the permutation representation of a finite `G`-set
`Ω` is `∏ (X ^ d - 1)`, the product over the full cycle type of the permutation of `Ω` by
`g`. -/
theorem charpoly_ofMulAction (g : G) :
    (ofMulAction R G Ω g).charpoly =
      ((MulAction.toPerm g : Equiv.Perm Ω).fullCycleType.map fun d ↦ X ^ d - 1).prod := by
  rw [charpoly_ofMulAction_eq, Equiv.Perm.charpoly_lmapDomain]

omit [Fintype Ω] [DecidableEq Ω] in
/-- The characteristic polynomial of `g` on the permutation module `R[Ω]`, mapped along a ring
homomorphism `f : R →+* S`, is its characteristic polynomial on `S[Ω]`: both are `∏ (X ^ d - 1)`
over the cycle lengths `d` of `g` on `Ω`. -/
theorem charpoly_ofMulAction_map [Finite Ω] {S : Type*} [CommRing S] (f : R →+* S) (g : G) :
    (ofMulAction R G Ω g).charpoly.map f = (ofMulAction S G Ω g).charpoly := by
  classical
  let := Fintype.ofFinite Ω
  rw [charpoly_ofMulAction, charpoly_ofMulAction, Polynomial.map_multiset_prod, Multiset.map_map]
  simp

/-- The reversed characteristic polynomial `det (1 - X g)` of `g` in the permutation
representation of a finite `G`-set `Ω` is `∏ (1 - X ^ d)`, the product over the full cycle type
of the permutation of `Ω` by `g`. -/
theorem reverse_charpoly_ofMulAction (g : G) :
    (ofMulAction R G Ω g).charpoly.reverse =
      ((MulAction.toPerm g : Equiv.Perm Ω).fullCycleType.map fun d ↦ 1 - X ^ d).prod := by
  rw [charpoly_ofMulAction_eq, Equiv.Perm.reverse_charpoly_lmapDomain]

end Representation
