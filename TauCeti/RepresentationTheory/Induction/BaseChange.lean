/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Scalar extension of finite-index induction

Scalar extension commutes with induction from a finite-index subgroup, over commutative rings.
The comparison matches the two finite coset models coordinatewise. Its evaluation and naturality
formulas allow it to be used in computations and to descend to Grothendieck groups.

The construction uses `Representation.indVEquivPi` and Mathlib's `TensorProduct.piRight`.
No flatness or finite generation of the representation is required.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §7.
-/

open TensorProduct

public section

namespace Rep

universe u v w t

variable {R : Type u} {A : Type v} {G : Type w} [CommRing R] [CommRing A] [Algebra R A] [Group G]
  {S : Subgroup G} [S.FiniteIndex]

private noncomputable def indBaseChangeLinearEquiv (V : Rep.{max t u} R S) :
    A ⊗[R] ind S.subtype V ≃ₗ[A]
      ind S.subtype (of (V.ρ.baseChange A)) := by
  classical
  letI : Finite (Quotient (QuotientGroup.rightRel S)) :=
    .of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm
  letI : Fintype (Quotient (QuotientGroup.rightRel S)) := Fintype.ofFinite _
  exact ((Representation.indVEquivPi V.ρ).baseChange R A _ _).trans
    ((piRight R A A (fun _ : Quotient (QuotientGroup.rightRel S) ↦ V)).trans
      (Representation.indVEquivPi (V.ρ.baseChange A)).symm)

private theorem indBaseChangeLinearEquiv_tmul (V : Rep.{max t u} R S) (a : A)
    (x : ind S.subtype V) (q : Quotient (QuotientGroup.rightRel S)) :
    Representation.indVEquivPi (V.ρ.baseChange A)
        (indBaseChangeLinearEquiv V (a ⊗ₜ[R] x)) q =
      a ⊗ₜ[R] Representation.indVEquivPi V.ρ x q := by
  classical
  simp [indBaseChangeLinearEquiv]

/-- Extending scalars commutes with induction from a finite-index subgroup. The comparison
identifies the scalar extensions of the coordinates in the right-coset model of induction. -/
noncomputable def indBaseChangeEquiv (V : Rep.{max t u} R S) :
    ((ind S.subtype V).ρ.baseChange A).Equiv
      (ind S.subtype (of (V.ρ.baseChange A))).ρ :=
  Representation.Equiv.mk (indBaseChangeLinearEquiv V) fun g ↦ by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simpa only [map_add] using congrArg₂ (· + ·) hz hw
    | tmul a x =>
      apply (Representation.indVEquivPi (V.ρ.baseChange A)).injective
      funext q
      simp only [Representation.baseChange_apply, LinearMap.baseChange_tmul,
        indBaseChangeLinearEquiv_tmul (A := A) V]
      rw [Representation.indVEquivPi_ind_apply, Representation.indVEquivPi_ind_apply,
        indBaseChangeLinearEquiv_tmul (A := A) V]
      simp

/-- In coset coordinates, the induction comparison sends `a ⊗ x` to the function
whose coordinate at `q` is `a ⊗ x(q)`. -/
@[simp↓]
theorem indBaseChangeEquiv_tmul (V : Rep.{max t u} R S) (a : A)
    (x : ind S.subtype V) (q : Quotient (QuotientGroup.rightRel S)) :
    Representation.indVEquivPi (V.ρ.baseChange A)
        (indBaseChangeEquiv V (a ⊗ₜ[R] x)) q =
      a ⊗ₜ[R] Representation.indVEquivPi V.ρ x q :=
  indBaseChangeLinearEquiv_tmul V a x q

/-- On the generators of induction, the comparison moves scalar extension inside the
induced generator, retaining its group coordinate. -/
@[simp↓]
theorem indBaseChangeEquiv_tmul_mk (V : Rep.{max t u} R S) (a : A) (g : G) (x : V) :
    indBaseChangeEquiv V (a ⊗ₜ[R] Representation.IndV.mk S.subtype V.ρ g x) =
      Representation.IndV.mk S.subtype (V.ρ.baseChange A) g (a ⊗ₜ[R] x) := by
  classical
  let : DecidableRel (QuotientGroup.rightRel S) := Classical.decRel _
  apply (Representation.indVEquivPi (V.ρ.baseChange A)).injective
  funext q
  rw [indBaseChangeEquiv_tmul, Representation.indVEquivPi_mk, Representation.indVEquivPi_mk]
  simp [indToCoindAux]
  split <;> simp

/-- The inverse comparison moves a scalar-extended induced generator outside induction. -/
@[simp↓]
theorem indBaseChangeEquiv_symm_mk_tmul (V : Rep.{max t u} R S) (a : A) (g : G) (x : V) :
    (indBaseChangeEquiv (A := A) V).symm
        (Representation.IndV.mk S.subtype (V.ρ.baseChange A) g (a ⊗ₜ[R] x)) =
      a ⊗ₜ[R] Representation.IndV.mk S.subtype V.ρ g x := by
  have h := congrArg (indBaseChangeEquiv (A := A) V).symm
    (indBaseChangeEquiv_tmul_mk V a g x).symm
  simpa only [Representation.Equiv.symm_apply_apply] using h

/-- The comparison commutes with an induced morphism and its scalar extension. -/
theorem indBaseChangeEquiv_naturality {V W : Rep.{max t u} R S} (f : V ⟶ W)
    (z : A ⊗[R] ind S.subtype V) :
    indBaseChangeEquiv W ((indMap S.subtype f).hom.baseChange A z) =
      (indMap S.subtype (ofHom (f.hom.baseChange A))).hom (indBaseChangeEquiv V z) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simpa only [map_add] using congrArg₂ (· + ·) hz hw
  | tmul a x =>
    apply (Representation.indVEquivPi (W.ρ.baseChange A)).injective
    funext q
    rw [Representation.IntertwiningMap.baseChange_tmul, indBaseChangeEquiv_tmul,
      indVEquivPi_indMap,
      indVEquivPi_indMap (V := of (V.ρ.baseChange A)) (W := of (W.ρ.baseChange A)),
      indBaseChangeEquiv_tmul]
    simp

end Rep
