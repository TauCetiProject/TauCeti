/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference

/-!
# Macdonald's difference operators as endomorphisms of the symmetric polynomials

Macdonald's difference operator `D_N^r` is defined with values in rational functions, but it sends
symmetric polynomials to symmetric polynomials (`TauCeti.Macdonald.difference_preserves`). Here it
becomes a linear endomorphism `TauCeti.Macdonald.differenceEnd q t r` of the algebra of symmetric
polynomials in `N` variables. In this form the operators can be composed, commuted and
diagonalized.

## Main definitions

* `TauCeti.Macdonald.differenceEnd q t r`: the operator `D_N^r` on symmetric polynomials.

## Main results

* `TauCeti.Macdonald.algebraMap_differenceEnd`: the image of `differenceEnd q t r f` in the
  fraction field is `difference q t r f`.
* `TauCeti.Macdonald.differenceEnd_apply_eq_iff`: this property characterizes the operator.
* `TauCeti.Macdonald.differenceEnd_zero`, `TauCeti.Macdonald.differenceEnd_eq_zero_of_lt`: `D_N^0`
  is the identity and `D_N^r = 0` for `r > N`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, pp. 315–317.
-/

public section

namespace TauCeti.Macdonald

open MvPolynomial

variable {R : Type*} [CommRing R] [IsDomain R] {N : ℕ}

private theorem exists_algebraMap_eq_difference (q t : R) (r : ℕ)
    (f : symmetricSubalgebra (Fin N) R) :
    ∃ g : symmetricSubalgebra (Fin N) R, algebraMap (MvPolynomial (Fin N) R)
      (FractionRing (MvPolynomial (Fin N) R)) g = difference q t r f := by
  obtain ⟨g, hg, h⟩ := difference_preserves q t r f.val ((mem_symmetricSubalgebra _).1 f.property)
  exact ⟨⟨g, (mem_symmetricSubalgebra g).2 hg⟩, h⟩

/-- **Macdonald's difference operator `D_N^r` on symmetric polynomials**, as a linear endomorphism.
Its values are characterized by `TauCeti.Macdonald.algebraMap_differenceEnd`. -/
noncomputable def differenceEnd (q t : R) (r : ℕ) :
    Module.End R (symmetricSubalgebra (Fin N) R) where
  toFun f := (exists_algebraMap_eq_difference q t r f).choose
  map_add' f g := Subtype.ext <| IsFractionRing.injective (MvPolynomial (Fin N) R)
    (FractionRing (MvPolynomial (Fin N) R)) <| by
      rw [(exists_algebraMap_eq_difference q t r (f + g)).choose_spec, Subalgebra.coe_add,
        Subalgebra.coe_add, map_add, (exists_algebraMap_eq_difference q t r f).choose_spec,
        (exists_algebraMap_eq_difference q t r g).choose_spec, difference_add]
  map_smul' a f := Subtype.ext <| IsFractionRing.injective (MvPolynomial (Fin N) R)
    (FractionRing (MvPolynomial (Fin N) R)) <| by
      rw [(exists_algebraMap_eq_difference q t r (a • f)).choose_spec, RingHom.id_apply,
        Subalgebra.coe_smul, Subalgebra.coe_smul, smul_eq_C_mul, smul_eq_C_mul, map_mul,
        (exists_algebraMap_eq_difference q t r f).choose_spec, difference_C_mul, ← algebraMap_eq,
        ← IsScalarTower.algebraMap_apply]

/-- In the fraction field, the operator `differenceEnd q t r` is `difference q t r`. -/
@[simp]
theorem algebraMap_differenceEnd (q t : R) (r : ℕ) (f : symmetricSubalgebra (Fin N) R) :
    algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
      (differenceEnd q t r f) = difference q t r f :=
  (exists_algebraMap_eq_difference q t r f).choose_spec

/-- The value of `differenceEnd q t r` at `f` is the symmetric polynomial whose image in the
fraction field is `difference q t r f`. -/
theorem differenceEnd_apply_eq_iff {q t : R} {r : ℕ} {f g : symmetricSubalgebra (Fin N) R} :
    differenceEnd q t r f = g ↔ difference q t r (f : MvPolynomial (Fin N) R) =
      algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R)) g := by
  rw [← algebraMap_differenceEnd, (IsFractionRing.injective _ _).eq_iff, Subtype.ext_iff]

/-- The zeroth difference operator is the identity. -/
@[simp]
theorem differenceEnd_zero (q t : R) :
    (differenceEnd q t 0 : Module.End R (symmetricSubalgebra (Fin N) R)) = 1 :=
  LinearMap.ext fun f ↦ differenceEnd_apply_eq_iff.2 (difference_zero q t f.val)

/-- The difference operators of order larger than the number of variables vanish. -/
@[simp]
theorem differenceEnd_eq_zero_of_lt (q t : R) {r : ℕ} (hr : N < r) :
    (differenceEnd q t r : Module.End R (symmetricSubalgebra (Fin N) R)) = 0 :=
  LinearMap.ext fun f ↦ differenceEnd_apply_eq_iff.2 (by simp [hr])

end TauCeti.Macdonald
