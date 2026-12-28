/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Extension.Basic
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.RingTheory.Extension.Basic
import TauCeti.RingTheory.Flat.IsBaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Base change of the kernel of a presentation of a flat algebra

Let `P → S` be a presentation of an `R`-algebra `S` and `Q → S'` a presentation of an
`R'`-algebra `S'`, over a commutative square of rings from `R → S` to `R' → S'`. A homomorphism of
presentations `f : P → Q` sends the kernel of `P` into the kernel of `Q`
(`Algebra.Extension.Hom.ker_le_comap_ker`). If the square is a pushout, `S` is flat over `R` and
the ring of `Q` is the base change of the ring of `P`, then the kernel of `Q` is the base change of
the kernel of `P`: the sequence `0 → ker P → P → S → 0` stays exact after any base change `R → R'`,
because `S` is flat.

## Main results

* `Algebra.Extension.Hom.exists_isBaseChange_ker`: for a flat algebra `S`, a pushout square and
  `Q.Ring` the base change of `P.Ring`, the kernel of `Q` is the base change of the kernel of `P`.

## References

* The Stacks Project, *Commutative Algebra*, Tag 00HL: a short exact sequence of modules with flat
  right term stays exact after tensoring with any module.
-/

public section

namespace Algebra.Extension

universe w w' u v u' v'

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
  {P : Extension.{w} R S}
  {R' : Type u'} {S' : Type v'} [CommRing R'] [CommRing S'] [Algebra R' S']
  {Q : Extension.{w'} R' S'} [Algebra R R'] [Algebra S S']
  [Algebra R S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
  [Algebra.IsPushout R S R' S'] [Module.Flat R S]

/-- **The kernel of a presentation of a flat algebra commutes with base change.** Let `S` be a
flat `R`-algebra, `S' = R' ⊗[R] S`, and `f : P → Q` a homomorphism from a presentation of `S` over
`R` to a presentation of `S'` over `R'` whose ring is the base change of the ring of `P`. Then
the restriction of `f` to the kernels exhibits the kernel of `Q` as the base change to `R'` of
the kernel of `P`. -/
theorem Hom.exists_isBaseChange_ker (f : P.Hom Q)
    (hf : IsBaseChange R' f.toAlgHom.toLinearMap) :
    ∃ ψ : P.ker →ₗ[R] Q.ker, (∀ x, (ψ x : Q.Ring) = f.toAlgHom x) ∧ IsBaseChange R' ψ := by
  let ψ : P.ker →ₗ[R] Q.ker := f.toAlgHom.toLinearMap.restrict
    (p := P.ker.restrictScalars R) (q := Q.ker.restrictScalars R) f.ker_le_comap_ker
  have hψ (x : P.ker) : (ψ x : Q.Ring) = f.toAlgHom x :=
    LinearMap.coe_restrict_apply (f := f.toAlgHom.toLinearMap)
      (p := P.ker.restrictScalars R) (q := Q.ker.restrictScalars R) f.ker_le_comap_ker x
  have : Algebra.IsPushout R R' S S' := .symm inferInstance
  let g := (IsScalarTower.toAlgHom R P.Ring S).toLinearMap
  let g' := (IsScalarTower.toAlgHom R' Q.Ring S').toLinearMap
  -- Compare `0 → ker P → P → S → 0`, with `S` flat, and `0 → ker Q → Q → S'`. The kernels of the
  -- linear maps `g` and `g'` have by definition the elements of the ideals `P.ker` and `Q.ker`.
  exact ⟨ψ, hψ, IsBaseChange.of_left_exact_of_surjective R'
    (h₃ := (IsScalarTower.toAlgHom R S S').toLinearMap)
    (f := P.ker.subtype.restrictScalars R) (g := g)
    (f' := Q.ker.subtype.restrictScalars R') (g' := g')
    (LinearMap.ext fun x ↦ (hψ x).symm)
    (LinearMap.ext fun x ↦ by simp [g, g']) hf
    (Algebra.IsPushout.out (R := R) (S := R') (R' := S) (S' := S')).liftBaseChange_injective
    (LinearMap.exact_subtype_ker_map g) Subtype.val_injective P.algebraMap_surjective
    (LinearMap.exact_subtype_ker_map g') Subtype.val_injective⟩

end Algebra.Extension
