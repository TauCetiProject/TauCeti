/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Lie.End
public import TauCeti.RingTheory.MvPowerSeries.InverseFunction

/-!
# The linear part of a formal Lie group homomorphism

A homomorphism `f : F → G` of commutative formal Lie groups over `R` is a tuple of power series
without constant term. Its **linear part** `FormalLieGroup.Hom.linearPart f` is the
`dim G × dim F` matrix of the coefficients of the variables in these series, the Jacobian
`MvPowerSeries.jacobianAtZero` of its coordinate family at the origin. It is the matrix of the
map `R ^ dim F → R ^ dim G` induced by `f` on tangent spaces at the origin, so taking linear
parts is the Lie functor in coordinates.

By the chain rule at the origin `MvPowerSeries.jacobianAtZero_subst`, the linear part of a
composite is the product of the linear parts, and the identity has the identity matrix as linear
part. Since every law is `X + Y` modulo terms of degree at least two, the linear part of a sum of
homomorphisms is the sum of their linear parts. In particular the linear parts of endomorphisms
give a ring homomorphism `FormalLieGroup.End.linearPartRingHom` from `End F` to the
`dim F × dim F` matrices over `R`, which sends the multiplication-by-`n` endomorphism `[n]` to
`n` times the identity matrix (`map_natCast`).

In dimension one this functor need not be faithful; see
`TauCeti.RingTheory.FormalGroup.Lie.Multiplicative`.

## Main definitions

* `FormalLieGroup.Hom.linearPart`: the matrix of linear terms of a homomorphism.
* `FormalLieGroup.Hom.linearPartAddMonoidHom`: the linear part as an additive homomorphism.
* `FormalLieGroup.End.linearPartRingHom`: the linear part as a ring homomorphism on
  endomorphisms.

## Main results

* `FormalLieGroup.Hom.linearPart_id`, `FormalLieGroup.Hom.linearPart_comp`: functoriality.
* `FormalLieGroup.Hom.linearPart_add`: additivity.

## References

* J. Stix, *A course on finite flat group schemes and p-divisible groups* (2012), §10.2.2, p. 59.
-/

public section

open MvPowerSeries

namespace TauCeti.FormalLieGroup

variable {R : Type*} [CommRing R]

namespace Hom

variable {F G H : FormalLieGroup R}

/-- The **linear part** of a homomorphism `f : F → G`: the `dim G × dim F` Jacobian matrix at the
origin of its coordinate series, whose `(i, j)` entry is the coefficient of `Xⱼ` in the `i`-th
coordinate series of `f`. It is the matrix of the tangent map of `f` at the origin. -/
noncomputable def linearPart (f : Hom F G) : Matrix (Fin G.dimension) (Fin F.dimension) R :=
  jacobianAtZero f.toPowerSeries

/-- The linear part is the Jacobian matrix at the origin of the coordinate series. -/
theorem linearPart_eq_jacobianAtZero (f : Hom F G) :
    f.linearPart = jacobianAtZero f.toPowerSeries := (rfl)

/-- The `(i, j)` entry of the linear part is the coefficient of `Xⱼ` in the `i`-th coordinate. -/
@[simp]
theorem linearPart_apply (f : Hom F G) (i : Fin G.dimension) (j : Fin F.dimension) :
    f.linearPart i j = coeff (Finsupp.single j 1) (f.toPowerSeries i) := by
  rw [linearPart_eq_jacobianAtZero, jacobianAtZero_apply]

/-- The identity homomorphism has the identity matrix as linear part. -/
@[simp]
theorem linearPart_id (F : FormalLieGroup R) : (id F).linearPart = 1 := by
  rw [linearPart_eq_jacobianAtZero, id_toPowerSeries, jacobianAtZero_X]

/-- **Functoriality of the linear part**: the linear part of a composite is the product of the
linear parts, by the chain rule at the origin. -/
@[simp]
theorem linearPart_comp (g : Hom G H) (f : Hom F G) :
    (g.comp f).linearPart = g.linearPart * f.linearPart := by
  simp only [linearPart_eq_jacobianAtZero, comp_toPowerSeries]
  exact jacobianAtZero_subst g.toPowerSeries f.constantCoeff_eq_zero

/-- The zero homomorphism has zero linear part. -/
@[simp]
theorem linearPart_zero : (0 : Hom F G).linearPart = 0 := by
  ext i j
  simp

/-- **Additivity of the linear part**: since the law of `G` is `X + Y` modulo terms of degree at
least two, the linear part of `f + g` is the sum of the linear parts. -/
@[simp]
theorem linearPart_add (f g : Hom F G) : (f + g).linearPart = f.linearPart + g.linearPart := by
  have h₀ : ∀ k, constantCoeff (Sum.elim f.toPowerSeries g.toPowerSeries k) = 0 := by
    rintro (k | k) <;> simp [constantCoeff_eq_zero]
  -- `f + g` substitutes `f` and `g` into the two input blocks of the law of `G`, whose linear
  -- coefficients are those of `X + Y`.
  rw [linearPart_eq_jacobianAtZero, toPowerSeries_add, jacobianAtZero_subst G.law h₀]
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, jacobianAtZero_apply, coeff_single_inl_law,
    coeff_single_inr_law, Sum.elim_inl, Sum.elim_inr, Matrix.add_apply, linearPart_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The linear part as an additive homomorphism from `Hom F G` to matrices. -/
noncomputable def linearPartAddMonoidHom :
    Hom F G →+ Matrix (Fin G.dimension) (Fin F.dimension) R where
  toFun := linearPart
  map_zero' := linearPart_zero
  map_add' := linearPart_add

/-- The additive homomorphism `linearPartAddMonoidHom` sends a homomorphism to its linear part. -/
@[simp]
theorem linearPartAddMonoidHom_apply (f : Hom F G) : linearPartAddMonoidHom f = f.linearPart :=
  (rfl)

end Hom

namespace End

variable {F : FormalLieGroup R}

/-- **The Lie functor on endomorphisms**: taking linear parts is a ring homomorphism from the
endomorphism ring of `F` to the `dim F × dim F` matrices over `R`. It sends the unit to the
identity matrix (`FormalLieGroup.Hom.linearPart_id`) and products to products
(`FormalLieGroup.Hom.linearPart_comp`); in particular `map_natCast` says that the
multiplication-by-`n` endomorphism `[n]` has linear part `n` times the identity. -/
noncomputable def linearPartRingHom (F : FormalLieGroup R) :
    F.End →+* Matrix (Fin F.dimension) (Fin F.dimension) R where
  __ := Hom.linearPartAddMonoidHom (F := F) (G := F)
  map_one' := Hom.linearPart_id F
  map_mul' := Hom.linearPart_comp

/-- The ring homomorphism `linearPartRingHom F` sends an endomorphism to its linear part. -/
@[simp]
theorem linearPartRingHom_apply (f : F.End) : linearPartRingHom F f = f.linearPart := (rfl)

end End

end TauCeti.FormalLieGroup
