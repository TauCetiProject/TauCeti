/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Scalar extension of induction

Scalar extension commutes with induction from any subgroup, over commutative rings.
The induced carrier is a direct sum over right cosets (`Representation.IndV.ofCosetFinsupp`),
and tensoring commutes with this direct sum (`TensorProduct.finsuppRight`). The coefficient
algebra need not be flat and the representation need not be finitely generated.

The comparison moves scalar extension inside each induced generator and is natural in the
representation. At finite index, `Rep.indBaseChangeEquiv_tmul` also describes it coordinatewise
in the product model `Representation.indVEquivPi`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §7.
-/

open TensorProduct Representation

public section

namespace Rep

universe u v w t

variable {R : Type u} {A : Type v} {G : Type w} [CommRing R] [CommRing A] [Algebra R A] [Group G]
  {S : Subgroup G}

private noncomputable def indBaseChangeLinearEquiv (V : Rep.{t} R S) :
    A ⊗[R] IndV S.subtype V.ρ ≃ₗ[A] IndV S.subtype (V.ρ.baseChange A) := by
  classical
  let eR := LinearEquiv.ofBijective (IndV.ofCosetFinsupp S.subtype V.ρ)
    ⟨IndV.ofCosetFinsupp_injective S.subtype_injective _, IndV.ofCosetFinsupp_surjective _ _⟩
  let eA := LinearEquiv.ofBijective (IndV.ofCosetFinsupp S.subtype (V.ρ.baseChange A))
    ⟨IndV.ofCosetFinsupp_injective S.subtype_injective _, IndV.ofCosetFinsupp_surjective _ _⟩
  exact eR.symm.baseChange R A _ _ ≪≫ₗ finsuppRight R A A V _ ≪≫ₗ eA

private theorem indBaseChangeLinearEquiv_tmul_mk (V : Rep.{t} R S) (a : A) (g : G) (x : V) :
    indBaseChangeLinearEquiv V (a ⊗ₜ[R] IndV.mk S.subtype V.ρ g x) =
      IndV.mk S.subtype (V.ρ.baseChange A) g (a ⊗ₜ[R] x) := by
  classical
  -- Move the same subgroup factor into the coefficient on both sides.
  let q := Quotient.mk (QuotientGroup.rightRel S.subtype.range) g
  obtain ⟨s, hs⟩ := QuotientGroup.rightRel_apply.1
    (Quotient.mk_out (s := QuotientGroup.rightRel S.subtype.range) g)
  have hg : S.subtype s * q.out = g := by rw [hs, inv_mul_cancel_right]
  rw [← hg, IndV.mk_map_mul, IndV.mk_map_mul, Representation.baseChange_apply,
    LinearMap.baseChange_tmul, ← IndV.ofCosetFinsupp_single S.subtype V.ρ q,
    ← IndV.ofCosetFinsupp_single S.subtype (V.ρ.baseChange A) q]
  simp only [indBaseChangeLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
  erw [LinearEquiv.ofBijective_symm_apply_apply (IndV.ofCosetFinsupp S.subtype V.ρ),
    finsuppRight_tmul_single, LinearEquiv.ofBijective_apply]

/-- Extending scalars commutes with induction from any subgroup. The comparison extends scalars
on each summand in the right-coset model of induction. -/
noncomputable def indBaseChangeEquiv (V : Rep.{t} R S) :
    ((ind S.subtype V).ρ.baseChange A).Equiv
      (ind S.subtype (of (V.ρ.baseChange A))).ρ :=
  Representation.Equiv.mk (indBaseChangeLinearEquiv V) fun g ↦ by
    refine LinearMap.ext fun z ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul a x =>
      rw [Representation.baseChange_apply, LinearMap.baseChange_tmul]
      induction x using IndV.induction_on with
      | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
      | mk h v =>
        rw [Representation.ind_mk, indBaseChangeLinearEquiv_tmul_mk,
          indBaseChangeLinearEquiv_tmul_mk, Representation.ind_mk]

/-- On the generators of induction, the comparison moves scalar extension inside the
induced generator, retaining its group coordinate. -/
@[simp↓]
theorem indBaseChangeEquiv_tmul_mk (V : Rep.{t} R S) (a : A) (g : G) (x : V) :
    indBaseChangeEquiv V (a ⊗ₜ[R] IndV.mk S.subtype V.ρ g x) =
      IndV.mk S.subtype (V.ρ.baseChange A) g (a ⊗ₜ[R] x) :=
  indBaseChangeLinearEquiv_tmul_mk V a g x

/-- The inverse comparison moves a scalar-extended induced generator outside induction. -/
@[simp↓]
theorem indBaseChangeEquiv_symm_mk_tmul (V : Rep.{t} R S) (a : A) (g : G) (x : V) :
    (indBaseChangeEquiv (A := A) V).symm
        (IndV.mk S.subtype (V.ρ.baseChange A) g (a ⊗ₜ[R] x)) =
      a ⊗ₜ[R] IndV.mk S.subtype V.ρ g x := by
  rw [← indBaseChangeEquiv_tmul_mk V, Representation.Equiv.symm_apply_apply]

/-- At finite index, the comparison sends `a ⊗ x` to the function whose coordinate at `q`
is `a ⊗ x(q)`. -/
@[simp↓]
theorem indBaseChangeEquiv_tmul [S.FiniteIndex] (V : Rep.{t} R S) (a : A)
    (x : ind S.subtype V) (q : Quotient (QuotientGroup.rightRel S)) :
    indVEquivPi (V.ρ.baseChange A) (indBaseChangeEquiv V (a ⊗ₜ[R] x)) q =
      a ⊗ₜ[R] indVEquivPi V.ρ x q := by
  classical
  induction x using IndV.induction_on with
  | add x y hx hy => simp only [map_add, tmul_add, Pi.add_apply, hx, hy]
  | mk g v =>
    rw [indBaseChangeEquiv_tmul_mk, indVEquivPi_mk, indVEquivPi_mk]
    simp [indToCoindAux]
    split <;> simp

/-- The comparison commutes with an induced morphism and its scalar extension. -/
theorem indBaseChangeEquiv_naturality {V W : Rep.{t} R S} (f : V ⟶ W)
    (z : A ⊗[R] ind S.subtype V) :
    indBaseChangeEquiv W ((indMap S.subtype f).hom.baseChange A z) =
      (indMap S.subtype (ofHom (f.hom.baseChange A))).hom (indBaseChangeEquiv V z) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a x =>
    rw [IntertwiningMap.baseChange_tmul]
    induction x using IndV.induction_on with
    | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
    | mk g v =>
      rw [indMap_hom_mk, indBaseChangeEquiv_tmul_mk, indBaseChangeEquiv_tmul_mk, indMap_hom_mk,
        hom_ofHom, IntertwiningMap.baseChange_tmul]

end Rep
