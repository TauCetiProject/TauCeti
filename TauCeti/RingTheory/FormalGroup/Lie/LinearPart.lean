/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Lie.End
public import TauCeti.RingTheory.FormalGroup.NSMul.Basic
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
`n` times the identity matrix.

In dimension one, the endomorphism `[n]` of the formal Lie group of a commutative formal group
law `F` is the one-variable series `[n]_F = FormalGroup.nsmulSeries F n`
(`FormalGroup.toPowerSeries_natCast_toFormalLieGroup`). This shows that the ring homomorphism
above need not be injective: for the multiplicative formal group `𝔾ₘ(X, Y) = X + Y + XY` over a
nontrivial ring of prime characteristic `p`, `[p](X) = (1 + X)ᵖ - 1 = Xᵖ` is nonzero, but its
linear part `p` vanishes
(`FormalLieGroup.End.linearPartRingHom_not_injective_toFormalLieGroup_𝔾ₘ`).

## Main definitions

* `FormalLieGroup.Hom.linearPart`: the matrix of linear terms of a homomorphism.
* `FormalLieGroup.Hom.linearPartAddMonoidHom`: the linear part as an additive homomorphism.
* `FormalLieGroup.End.linearPartRingHom`: the linear part as a ring homomorphism on
  endomorphisms.

## Main results

* `FormalLieGroup.Hom.linearPart_id`, `FormalLieGroup.Hom.linearPart_comp`: functoriality.
* `FormalLieGroup.Hom.linearPart_add`: additivity.
* `FormalLieGroup.End.linearPart_natCast`: the linear part of `[n]` is `n`.
* `FormalGroup.toPowerSeries_natCast_toFormalLieGroup`: in dimension one `[n]` is `[n]_F`.
* `FormalLieGroup.End.linearPartRingHom_not_injective_toFormalLieGroup_𝔾ₘ`: the Lie functor is
  not faithful in prime characteristic.

## References

* J. Stix, *A course on finite flat group schemes and p-divisible groups* (2012), §10.2.2, p. 59,
  and §11.3.1, pp. 70–71.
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
  ext i j
  simpa [Matrix.mul_apply, Fintype.sum_sum_type] using
    congrFun (congrFun (jacobianAtZero_subst G.law h₀) i) j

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

/-- The linear part of `-f` is the negated linear part of `f`. -/
@[simp]
theorem linearPart_neg (f : Hom F G) : (-f).linearPart = -f.linearPart :=
  map_neg linearPartAddMonoidHom f

/-- The linear part of `f - g` is the difference of the linear parts. -/
@[simp]
theorem linearPart_sub (f g : Hom F G) : (f - g).linearPart = f.linearPart - g.linearPart :=
  map_sub linearPartAddMonoidHom f g

/-- The linear part of `n • f` is `n` times the linear part of `f`. -/
@[simp]
theorem linearPart_nsmul (n : ℕ) (f : Hom F G) : (n • f).linearPart = n • f.linearPart :=
  map_nsmul linearPartAddMonoidHom n f

/-- The linear part of `n • f` is `n` times the linear part of `f`, for an integer `n`. -/
@[simp]
theorem linearPart_zsmul (n : ℤ) (f : Hom F G) : (n • f).linearPart = n • f.linearPart :=
  map_zsmul linearPartAddMonoidHom n f

end Hom

namespace End

variable {F : FormalLieGroup R}

/-- The linear part of a product of endomorphisms is the product of the linear parts. -/
@[simp]
theorem linearPart_mul (f g : F.End) : (f * g).linearPart = f.linearPart * g.linearPart := by
  rw [mul_def, Hom.linearPart_comp]

/-- The unit endomorphism has the identity matrix as linear part. -/
@[simp]
theorem linearPart_one : (1 : F.End).linearPart = 1 := by
  rw [one_def, Hom.linearPart_id]

/-- **The Lie functor on endomorphisms**: taking linear parts is a ring homomorphism from the
endomorphism ring of `F` to the `dim F × dim F` matrices over `R`. -/
noncomputable def linearPartRingHom (F : FormalLieGroup R) :
    F.End →+* Matrix (Fin F.dimension) (Fin F.dimension) R where
  toFun := Hom.linearPart
  map_one' := linearPart_one
  map_mul' := linearPart_mul
  map_zero' := Hom.linearPart_zero
  map_add' := Hom.linearPart_add

/-- The ring homomorphism `linearPartRingHom F` sends an endomorphism to its linear part. -/
@[simp]
theorem linearPartRingHom_apply (f : F.End) : linearPartRingHom F f = f.linearPart := (rfl)

/-- The linear part of `f ^ n` is the `n`-th power of the linear part of `f`. -/
@[simp]
theorem linearPart_pow (f : F.End) (n : ℕ) : (f ^ n).linearPart = f.linearPart ^ n := by
  simpa only [linearPartRingHom_apply] using map_pow (linearPartRingHom F) f n

/-- The multiplication-by-`n` endomorphism `[n]` has linear part `n` times the identity. -/
@[simp]
theorem linearPart_natCast (n : ℕ) : (n : F.End).linearPart = n := by
  simpa only [linearPartRingHom_apply] using map_natCast (linearPartRingHom F) n

/-- The multiplication-by-`n` endomorphism `[n]` has linear part `n` times the identity, for an
integer `n`. -/
@[simp]
theorem linearPart_intCast (n : ℤ) : (n : F.End).linearPart = n := by
  simpa only [linearPartRingHom_apply] using map_intCast (linearPartRingHom F) n

/-- **Dimension-one comparison.** For a commutative one-dimensional formal group law `F`, the
multiplication-by-`n` endomorphism of the formal Lie group `F.toFormalLieGroup` is the series
`[n]_F = F.nsmulSeries n` in its single variable. -/
theorem _root_.FormalGroup.toPowerSeries_natCast_toFormalLieGroup (F : FormalGroup R) [F.IsComm]
    (n : ℕ) (i : Fin F.toFormalLieGroup.dimension) :
    (n : F.toFormalLieGroup.End).toPowerSeries i = (F.nsmulSeries n).toMvPowerSeries i := by
  have hi : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using i.isLt))
  subst hi
  induction n with
  | zero => simp
  | succ n ih =>
    have hsubst : HasSubst (Sum.elim (n : F.toFormalLieGroup.End).toPowerSeries X) :=
      (Hom.hasSubst _).sumElim HasSubst.X
    have hpair : (fun j ↦ rename (fun _ ↦ (⟨0, by simp⟩ : Fin F.toFormalLieGroup.dimension))
        (![F.nsmulSeries n, PowerSeries.X] j)) =
        ![(n : F.toFormalLieGroup.End).toPowerSeries ⟨0, by simp⟩, X ⟨0, by simp⟩] := by
      funext j
      fin_cases j <;> simp [← PowerSeries.toMvPowerSeries_apply, ih]
    rw [toPowerSeries_natCast_succ]
    beta_reduce
    rw [FormalGroup.toFormalLieGroup_law_subst _ _ hsubst,
      FormalGroup.nsmulSeries_succ, PowerSeries.toMvPowerSeries_apply,
      rename_subst _ _ (F.hasSubst_nsmulSeries_X n)]
    simpa only [Sum.elim_inl, Sum.elim_inr] using congrArg (F.toPowerSeries.subst ·) hpair.symm

/-- **The Lie functor is not faithful.** Over a nontrivial ring of prime characteristic `p`, the
multiplication-by-`p` endomorphism of the multiplicative formal group `𝔾ₘ(X, Y) = X + Y + XY` is
the nonzero series `Xᵖ`, but its linear part vanishes. -/
theorem linearPartRingHom_not_injective_toFormalLieGroup_𝔾ₘ (p : ℕ) [Fact p.Prime] [CharP R p]
    [Nontrivial R] :
    ¬ Function.Injective (linearPartRingHom (FormalGroup.𝔾ₘ (R := R)).toFormalLieGroup) := by
  classical
  intro hinj
  have hp : ((p : ℕ) : (FormalGroup.𝔾ₘ (R := R)).toFormalLieGroup.End) = 0 :=
    hinj (by rw [map_natCast, map_zero, ← Matrix.diagonal_natCast, CharP.cast_eq_zero,
      Matrix.diagonal_zero])
  let i : Fin (FormalGroup.𝔾ₘ (R := R)).toFormalLieGroup.dimension := ⟨0, by simp⟩
  have hX := congrArg (fun f : (FormalGroup.𝔾ₘ (R := R)).toFormalLieGroup.End ↦
    coeff (Finsupp.single i p) (f.toPowerSeries i)) hp
  have h₁ := FormalGroup.nsmulSeries_𝔾ₘ_eq_X_pow_of_charP (R := R) p 1
  rw [pow_one] at h₁
  simp [FormalGroup.toPowerSeries_natCast_toFormalLieGroup, h₁, coeff_X_pow] at hX

end End

end TauCeti.FormalLieGroup
