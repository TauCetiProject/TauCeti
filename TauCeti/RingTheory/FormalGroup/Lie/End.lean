/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Lie.Hom

/-!
# The endomorphism ring of a formal Lie group

The endomorphisms `FormalLieGroup.End F` of a commutative formal Lie group `F` form a ring, with
the pointwise formal-group addition of `FormalLieGroup.Hom` and composition as multiplication.
The natural number `n` acts as the multiplication-by-`n` endomorphism `[n]`, the `n`-fold sum of
the identity under the law, so `[n + 1](X) = F([n](X), X)`
(`FormalLieGroup.End.toPowerSeries_natCast_succ`). In particular `[p]` is an endomorphism for
every prime `p`, which is what `p`-divisibility of `F` is about.

## References

* J. Stix, *A course on finite flat group schemes and p-divisible groups* (2012), §§10.2.2
  and 10.3, pp. 59–60.
-/

public section

open MvPowerSeries

namespace TauCeti.FormalLieGroup

variable {R : Type*} [CommRing R]

/-- The endomorphisms of a formal Lie group, a ring under the pointwise formal-group addition
and composition. -/
abbrev End (F : FormalLieGroup R) : Type _ := Hom F F

namespace End

variable {F : FormalLieGroup R}

/-- Pointwise addition and composition make the endomorphisms of `F` a ring, with the identity
as unit and `n` acting as the `n`-fold sum of the identity. -/
noncomputable instance instRing : Ring F.End where
  __ := Hom.instAddCommGroup
  mul f g := Hom.comp f g
  one := Hom.id F
  mul_assoc := Hom.comp_assoc
  one_mul := Hom.id_comp
  mul_one := Hom.comp_id
  left_distrib := Hom.comp_add
  right_distrib := Hom.add_comp
  zero_mul := Hom.zero_comp
  mul_zero := Hom.comp_zero
  natCast n := n • Hom.id F
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n
  intCast n := n • Hom.id F
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc n := negSucc_zsmul _ n

/-- Multiplication of endomorphisms is composition. -/
theorem mul_def (f g : F.End) : f * g = Hom.comp f g := (rfl)

/-- The unit endomorphism is the identity. -/
theorem one_def : (1 : F.End) = Hom.id F := (rfl)

/-- The natural number `n` is the `n`-fold sum of the identity. -/
theorem natCast_def (n : ℕ) : (n : F.End) = n • Hom.id F := (rfl)

/-- The integer `n` is the `n`-fold sum of the identity. -/
theorem intCast_def (n : ℤ) : (n : F.End) = n • Hom.id F := (rfl)

/-- The coordinates of a product of endomorphisms are obtained by substitution. -/
@[simp]
theorem toPowerSeries_mul (f g : F.End) :
    (f * g).toPowerSeries = fun i ↦ (f.toPowerSeries i).subst g.toPowerSeries := by
  rw [mul_def, Hom.comp_toPowerSeries]

/-- The coordinates of the unit endomorphism are the variables. -/
@[simp]
theorem toPowerSeries_one : (1 : F.End).toPowerSeries = X := by
  rw [one_def, Hom.id_toPowerSeries]

/-- The coordinates of `[n + 1]` are `F([n](X), X)`. -/
theorem toPowerSeries_natCast_succ (n : ℕ) :
    ((n + 1 : ℕ) : F.End).toPowerSeries =
      fun i ↦ (F.law i).subst (Sum.elim (n : F.End).toPowerSeries X) := by
  rw [Nat.cast_succ, Hom.toPowerSeries_add, toPowerSeries_one]

/-- The coordinates of `-1` are the formal inverse. -/
theorem toPowerSeries_neg_one : (-1 : F.End).toPowerSeries = F.addInvX := by
  rw [one_def, Hom.toPowerSeries_neg_id]

end End

/-- Every homomorphism of formal Lie groups commutes with multiplication by `n`. -/
theorem Hom.comp_natCast {F G : FormalLieGroup R} (f : Hom F G) (n : ℕ) :
    f.comp (n : F.End) = (n : G.End).comp f := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, Hom.comp_zero, Hom.zero_comp]
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, Hom.comp_add, Hom.add_comp, ih, End.one_def, End.one_def,
      Hom.comp_id, Hom.id_comp]

end TauCeti.FormalLieGroup
