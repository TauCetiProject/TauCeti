/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Basic
public import TauCeti.RepresentationTheory.HarishChandra.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.CharP
import TauCeti.Algebra.WithConv
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.RingTheory.FiniteType.AlgHom

/-!
# Harish-Chandra functors of a dynamic parabolic over a finite ring

Let `G` be an affine group of finite type over a field, `l : 𝔾ₘ → G` a cocharacter and `A` a finite
commutative algebra of prime characteristic `p`, for example a finite field `𝔽_q`. The group
`G(A)` is finite, its dynamic parabolic subgroup `P(l)(A)` has the limit homomorphism
`P(l)(A) → Z(l)(A)` onto the Levi subgroup, and the kernel `U(l)(A)` of that homomorphism is a
finite `p`-group. So for every commutative coefficient ring `Λ` in which `p` is invertible, the
hypotheses of the second adjunction between Harish-Chandra restriction and Harish-Chandra
induction hold: `P(l)(A)` has finite index and the order of the kernel is invertible in `Λ`.
Together with the first adjunction, which holds for every coefficient ring, this gives

```text
R^G_{L ⊂ P} ⊣ *R^G_{L ⊂ P} ⊣ R^G_{L ⊂ P},        G = G(A), P = P(l)(A), L = Z(l)(A).
```

For `G` reductive over `𝔽_q` these are the Harish-Chandra functors of the finite group of Lie type
`G(𝔽_q)` for the parabolic subgroup `P(l)` with Levi complement `Z(l)`.

The adjunction itself is `Rep.harishChandraResIndAdjunction`; the instance it needs is
`(TauCeti.Cocharacter.isPGroup_ker_limitToLevi l p).invertibleCard hp`. The theorems below record
that it applies.

## Main declarations

* `TauCeti.Cocharacter.isLeftAdjoint_harishChandraRes_limitToLevi`: Harish-Chandra restriction
  for a dynamic parabolic over a finite ring of characteristic `p` is a left adjoint when `p` is
  invertible in the coefficient ring.
* `TauCeti.Cocharacter.isRightAdjoint_harishChandraInd_limitToLevi`: Harish-Chandra induction is
  then a right adjoint.

## References

* O. Dudas and J. Michel, *Lectures on finite reductive groups and their representations*
  (2015), Proposition 9.4.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.Cocharacter

universe t u w u'

variable {R H : Type u} {A : Type w} [Field R] [CommRing H] [_root_.HopfAlgebra R H]
  [Algebra.FiniteType R H] [CommRing A] [Algebra R A] [Finite A]
  (l : H →ₐc[R] LaurentPolynomial R) (Λ : Type u') [CommRing Λ] (p : ℕ) [Fact p.Prime] [CharP A p]

/-- **Harish-Chandra restriction is a left adjoint.** For a cocharacter `l` of an affine group of
finite type over a field, a finite commutative algebra `A` of prime characteristic `p` and a
commutative ring `Λ` in which `p` is invertible, Harish-Chandra restriction from `G(A)` to the
Levi subgroup `Z(l)(A)` of the dynamic parabolic `P(l)(A)` is left adjoint to Harish-Chandra
induction, by `Rep.harishChandraResIndAdjunction`. -/
theorem isLeftAdjoint_harishChandraRes_limitToLevi (hp : IsUnit (p : Λ)) :
    (Rep.harishChandraRes.{t} Λ (parabolic A l) (limitToLevi A l)
      (limitToLevi_surjective A l)).IsLeftAdjoint := by
  classical
  let _ : Fintype (limitToLevi A l).ker := Fintype.ofFinite _
  let _ : Invertible (Fintype.card (limitToLevi A l).ker : Λ) :=
    (isPGroup_ker_limitToLevi l p).invertibleCard hp
  exact (Rep.harishChandraResIndAdjunction.{t} Λ (parabolic A l) (limitToLevi A l)
    (limitToLevi_surjective A l)).isLeftAdjoint

/-- **Harish-Chandra induction is a right adjoint.** For a cocharacter `l` of an affine group of
finite type over a field, a finite commutative algebra `A` of prime characteristic `p` and a
commutative ring `Λ` in which `p` is invertible, Harish-Chandra induction from the Levi subgroup
`Z(l)(A)` of the dynamic parabolic `P(l)(A)` to `G(A)` is right adjoint to Harish-Chandra
restriction, by `Rep.harishChandraResIndAdjunction`. It is a left adjoint for every coefficient
ring, by `Rep.harishChandraIndResAdjunction`. -/
theorem isRightAdjoint_harishChandraInd_limitToLevi (hp : IsUnit (p : Λ)) :
    (Rep.harishChandraInd.{t} Λ (parabolic A l) (limitToLevi A l)).IsRightAdjoint := by
  classical
  let _ : Fintype (limitToLevi A l).ker := Fintype.ofFinite _
  let _ : Invertible (Fintype.card (limitToLevi A l).ker : Λ) :=
    (isPGroup_ker_limitToLevi l p).invertibleCard hp
  exact (Rep.harishChandraResIndAdjunction.{t} Λ (parabolic A l) (limitToLevi A l)
    (limitToLevi_surjective A l)).isRightAdjoint

end TauCeti.Cocharacter
