/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.CharacterLattice
public import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.DualBasis
public import TauCeti.Algebra.AlgebraicGroup.Torus.DualAction
public import TauCeti.RepresentationTheory.Langlands.LGroup.Diagonalizable
import Mathlib.Tactic.DSimpPercent

/-!
# L-groups of tori

Let `T` be a torus over a field `k`, and let the absolute Galois group `Γ` of `k` act on the dual
group of `T` by `TauCeti.TorusCommHopfAlgCat.dualAction`. The `A`-points of the dual group are the
homomorphisms `Multiplicative X_*(T) →* Aˣ`, and the L-group is their semidirect product with `Γ`.
This is `TauCeti.Langlands.LGroup.diagonalizableMulEquiv` for the cocharacter representation. This
file describes two cases.

* For the torus `Res_{B/k} 𝔾ₘ` of a finite étale algebra `B` over `k`, the dual group is a product
  of copies of `𝔾ₘ`, one for every homomorphism from `B` to an algebraic closure of `k`, and `Γ`
  permutes them.
* For a torus of rank one, for example a norm-one torus of a separable quadratic extension, the dual
  group is `𝔾ₘ`, and `Γ` acts through the sign character `TauCeti.TorusCommHopfAlgCat.dualSign`:
  the elements of sign `-1` act by inversion. The sign character is trivial exactly when the torus
  is split (`TauCeti.TorusCommHopfAlgCat.dualSign_eq_one_iff`).

Over a nontrivial ring `R` the action is trivial exactly when `T` is split
(`TauCeti.TorusCommHopfAlgCat.dualAction_eq_one_iff`). For a trivial action
`SemidirectProduct.continuousMulEquivProd` identifies the L-group with a direct product.

## Main definitions

* `TauCeti.Langlands.LGroup.inducedTorusMulEquiv`: the L-group of a torus whose character lattice
  has a permuted basis.
* `TauCeti.Langlands.LGroup.weilRestrictionMulEquiv`: the L-group of `Res_{B/k} 𝔾ₘ`.
* `TauCeti.Langlands.LGroup.rankOneTorusMulEquiv`: the L-group of a torus of rank one.

## Main results

* `TauCeti.Langlands.LGroup.isTopologicalGroup_torus`: the L-group of a torus is a topological
  group.
* `TauCeti.Langlands.LGroup.continuous_inducedTorusMulEquiv`,
  `TauCeti.Langlands.LGroup.continuous_inducedTorusMulEquiv_symm`, and the same for
  `weilRestrictionMulEquiv` and `rankOneTorusMulEquiv`: for a topological ring of coefficients the
  three isomorphisms are isomorphisms of topological groups.

## References

* A. Borel, *Automorphic L-functions*, §2.
-/

public section

noncomputable section

open SemidirectProduct TauCeti.MultiplicativeTypeCommHopfAlgCat TauCeti.TorusCommHopfAlgCat

universe u

namespace TauCeti

variable {k : Type u} [Field k]

namespace Langlands.LGroup

variable {R : Type u} [CommRing R] (A : Type*) [CommRing A] [Algebra R A]

/-- **The L-group of a torus is a topological group** for every topological ring of
coefficients. -/
instance isTopologicalGroup_torus (T : TorusCommHopfAlgCat k) [TopologicalSpace A]
    [IsTopologicalSemiring A] : IsTopologicalGroup (LGroup (T.dualAction R) A) :=
  isTopologicalGroup (T.isOpen_ker_dualAction R) A

section Induced

variable {T : TorusCommHopfAlgCat k} {S : Type*}
  [MulAction (Field.absoluteGaloisGroup k) S]
  (b : Module.Basis S ℤ (CommHopfAlgCat.additiveCharacterGroup T.obj.obj))
  (hb : ∀ (σ : Field.absoluteGaloisGroup k) s, σ • b s = b (σ • s))

/-- **The L-group of an induced torus.** If the absolute Galois group permutes a basis of the
character lattice of `T` indexed by `S`, the L-group is `(S → Aˣ) ⋊ Γ`, where `Γ` permutes the
factors. -/
def inducedTorusMulEquiv :
    LGroup (T.dualAction R) A ≃* (S → Aˣ) ⋊[mulAutArrow] Field.absoluteGaloisGroup k :=
  permutationMulEquiv (cocharacterBasis b) A fun σ s ↦ by
    simp [cocharacterGaloisRepresentation_cocharacterBasis b hb]

/-- The unit at `s` is the value of the point on the cocharacter dual to the character `b s`. -/
@[simp]
theorem coe_inducedTorusMulEquiv_left (x : LGroup (T.dualAction R) A) (s : S) :
    ((inducedTorusMulEquiv A b hb x).left s : A) =
      x.left.ofConv (MonoidAlgebra.single (.ofAdd (cocharacterBasis b s)) 1) :=
  coe_permutationMulEquiv_left ..

@[simp]
theorem inducedTorusMulEquiv_right (x : LGroup (T.dualAction R) A) :
    (inducedTorusMulEquiv A b hb x).right = x.right :=
  permutationMulEquiv_right ..

-- Here and below, `dsimp%` reduces the bundled carrier in the statement, so that `simp` can use it.
/-- The point with prescribed units takes these units on the dual basis of cocharacters. -/
@[simp]
theorem inducedTorusMulEquiv_symm_left_single
    (x : (S → Aˣ) ⋊[mulAutArrow] Field.absoluteGaloisGroup k) (s : S) :
    dsimp% only (((inducedTorusMulEquiv (R := R) A b hb).symm x).left.ofConv
      (MonoidAlgebra.single (.ofAdd (cocharacterBasis b s)) 1) = x.left s) :=
  permutationMulEquiv_symm_left_single ..

@[simp]
theorem inducedTorusMulEquiv_symm_right
    (x : (S → Aˣ) ⋊[mulAutArrow] Field.absoluteGaloisGroup k) :
    ((inducedTorusMulEquiv (R := R) A b hb).symm x).right = x.right :=
  permutationMulEquiv_symm_right ..

/-- The isomorphism `inducedTorusMulEquiv` is continuous. -/
@[fun_prop]
theorem continuous_inducedTorusMulEquiv [TopologicalSpace A] :
    Continuous (inducedTorusMulEquiv (R := R) A b hb) :=
  continuous_permutationMulEquiv ..

/-- The inverse of `inducedTorusMulEquiv` is continuous if `A` is a topological ring. -/
@[fun_prop]
theorem continuous_inducedTorusMulEquiv_symm [TopologicalSpace A] [IsTopologicalSemiring A] :
    Continuous (inducedTorusMulEquiv (R := R) A b hb).symm :=
  continuous_permutationMulEquiv_symm ..

end Induced

section WeilRestriction

open Algebra.WeilRestriction

variable (B : Type u) [CommRing B] [Algebra k B] [Module.Finite k B] [Algebra.FormallyEtale k B]

/-- **The L-group of `Res_{B/k} 𝔾ₘ`** for a finite étale algebra `B` over `k` is the semidirect
product of the product of copies of `Aˣ` indexed by the homomorphisms `B →ₐ[k] AlgebraicClosure k`
with the absolute Galois group, which permutes the factors. -/
def weilRestrictionMulEquiv : LGroup ((multiplicativeGroupTorus k B).dualAction R) A ≃*
    ((B →ₐ[k] AlgebraicClosure k) → Aˣ) ⋊[mulAutArrow] Field.absoluteGaloisGroup k :=
  inducedTorusMulEquiv A (multiplicativeGroupCharacterBasis k B)
    smul_multiplicativeGroupCharacterBasis

/-- The unit at `τ` is the value of the point on the cocharacter dual to the character of `τ`. -/
@[simp]
theorem coe_weilRestrictionMulEquiv_left
    (x : LGroup ((multiplicativeGroupTorus k B).dualAction R) A) (τ : B →ₐ[k] AlgebraicClosure k) :
    ((weilRestrictionMulEquiv A B x).left τ : A) = x.left.ofConv (MonoidAlgebra.single
      (.ofAdd (cocharacterBasis (multiplicativeGroupCharacterBasis k B) τ)) 1) :=
  coe_inducedTorusMulEquiv_left ..

@[simp]
theorem weilRestrictionMulEquiv_right
    (x : LGroup ((multiplicativeGroupTorus k B).dualAction R) A) :
    (weilRestrictionMulEquiv A B x).right = x.right :=
  inducedTorusMulEquiv_right ..

/-- The point with prescribed units takes the unit at `τ` on the cocharacter dual to the character
of `τ`. -/
@[simp]
theorem weilRestrictionMulEquiv_symm_left_single
    (x : ((B →ₐ[k] AlgebraicClosure k) → Aˣ) ⋊[mulAutArrow] Field.absoluteGaloisGroup k)
    (τ : B →ₐ[k] AlgebraicClosure k) :
    dsimp% only (((weilRestrictionMulEquiv (R := R) A B).symm x).left.ofConv (MonoidAlgebra.single
      (.ofAdd (cocharacterBasis (multiplicativeGroupCharacterBasis k B) τ)) 1) = x.left τ) :=
  inducedTorusMulEquiv_symm_left_single ..

@[simp]
theorem weilRestrictionMulEquiv_symm_right
    (x : ((B →ₐ[k] AlgebraicClosure k) → Aˣ) ⋊[mulAutArrow] Field.absoluteGaloisGroup k) :
    ((weilRestrictionMulEquiv (R := R) A B).symm x).right = x.right :=
  inducedTorusMulEquiv_symm_right ..

/-- The isomorphism `weilRestrictionMulEquiv` is continuous. -/
@[fun_prop]
theorem continuous_weilRestrictionMulEquiv [TopologicalSpace A] :
    Continuous (weilRestrictionMulEquiv (k := k) (R := R) A B) :=
  continuous_inducedTorusMulEquiv ..

/-- The inverse of `weilRestrictionMulEquiv` is continuous if `A` is a topological ring. -/
@[fun_prop]
theorem continuous_weilRestrictionMulEquiv_symm [TopologicalSpace A] [IsTopologicalSemiring A] :
    Continuous (weilRestrictionMulEquiv (k := k) (R := R) A B).symm :=
  continuous_inducedTorusMulEquiv_symm ..

end WeilRestriction

section RankOne

variable {T : TorusCommHopfAlgCat k} {S : Type*} [Unique S]
  (v : Module.Basis S ℤ (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T)))

/-- **The L-group of a torus of rank one** is `Aˣ ⋊ Γ`, where `σ` acts by `z ↦ z ^ ε(σ)` for the
sign character `ε` of the torus. The identification depends on the choice of one of the two
generators of the cocharacter lattice, given as a basis with one element. -/
def rankOneTorusMulEquiv : LGroup (T.dualAction R) A ≃*
    Aˣ ⋊[(zpowMulAut Aˣ).comp T.dualSign] Field.absoluteGaloisGroup k :=
  signMulEquiv v A T.dualSign fun σ y ↦ by
    have h : Module.finrank ℤ (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T)) = 1 := by
      simpa using v.repr.finrank_eq
    simp [cocharacterGaloisRepresentation_eq_dualSign_smul h.le]

/-- The unit is the value of the point on the chosen cocharacter. -/
@[simp]
theorem coe_rankOneTorusMulEquiv_left (x : LGroup (T.dualAction R) A) :
    ((rankOneTorusMulEquiv A v x).left : A) =
      x.left.ofConv (MonoidAlgebra.single (.ofAdd (v default)) 1) :=
  coe_signMulEquiv_left ..

@[simp]
theorem rankOneTorusMulEquiv_right (x : LGroup (T.dualAction R) A) :
    (rankOneTorusMulEquiv A v x).right = x.right :=
  signMulEquiv_right ..

/-- The point with a prescribed unit takes this unit on the chosen cocharacter. -/
@[simp]
theorem rankOneTorusMulEquiv_symm_left_single
    (x : Aˣ ⋊[(zpowMulAut Aˣ).comp T.dualSign] Field.absoluteGaloisGroup k) :
    dsimp% only (((rankOneTorusMulEquiv (R := R) A v).symm x).left.ofConv
      (MonoidAlgebra.single (.ofAdd (v default)) 1) = x.left) :=
  signMulEquiv_symm_left_single ..

@[simp]
theorem rankOneTorusMulEquiv_symm_right
    (x : Aˣ ⋊[(zpowMulAut Aˣ).comp T.dualSign] Field.absoluteGaloisGroup k) :
    ((rankOneTorusMulEquiv (R := R) A v).symm x).right = x.right :=
  signMulEquiv_symm_right ..

/-- The isomorphism `rankOneTorusMulEquiv` is continuous. -/
@[fun_prop]
theorem continuous_rankOneTorusMulEquiv [TopologicalSpace A] :
    Continuous (rankOneTorusMulEquiv (R := R) A v) :=
  continuous_signMulEquiv ..

/-- The inverse of `rankOneTorusMulEquiv` is continuous if `A` is a topological ring. -/
@[fun_prop]
theorem continuous_rankOneTorusMulEquiv_symm [TopologicalSpace A] [IsTopologicalSemiring A] :
    Continuous (rankOneTorusMulEquiv (R := R) A v).symm :=
  continuous_signMulEquiv_symm ..

end RankOne

end Langlands.LGroup

end TauCeti
