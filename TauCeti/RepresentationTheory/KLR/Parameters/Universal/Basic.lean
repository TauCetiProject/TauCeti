/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.BraidPolynomial
public import TauCeti.RepresentationTheory.KLR.UniversalCoefficients.Basic

/-!
# The universal quiver Hecke parameter family

`TauCeti.KLR.Parameters.universal A` is the parameter family over the integral domain
`UniversalCoefficients A`. Every parameter family `P` over an arbitrary commutative ring is
its coefficient change along a unique ring homomorphism `P.specialization`. The equivalence
`Parameters.universalEquiv` identifies these homomorphisms with parameter families and is
natural under coefficient change.

Both the quadratic and braid polynomials specialize to the polynomials of `P`. Thus relations
formed with arbitrary parameters can be obtained from the same universal polynomials, without
requiring the target coefficient ring to be a domain or the parameters to be homogeneous.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.3.3, for the universal parameters.
* J. Brundan, *On the definition of Kac–Moody 2-category*, §1, for their parametrization.
-/

public section

noncomputable section

namespace TauCeti.KLR.Parameters

variable {I k k' : Type*} [CommRing k] [CommRing k'] {A : SymmetrizableDatum I}

/-- The universal Rouquier parameter family, with independent generators subject precisely to
simultaneous exchange of colours and exponents, and exchange of disconnected leading units. -/
def universal (A : SymmetrizableDatum I) : Parameters A (UniversalCoefficients A) where
  t := UniversalCoefficients.t A
  t_symm _ _ h hz := UniversalCoefficients.t_swap A h hz
  s i j h p q := UniversalCoefficients.s A
    ⟨i, j, h, p.cast (edgeDegree_def A i j), q.cast (edgeDegree_def A j i)⟩
  s_symm i j h p q := by
    simpa only [LowerSlot.swap_mk] using
      (UniversalCoefficients.s_swap A
        ⟨i, j, h, p.cast (edgeDegree_def A i j), q.cast (edgeDegree_def A j i)⟩).symm

@[simp]
theorem universal_t (i j : I) (h : i ≠ j) :
    (universal A).t i j h = UniversalCoefficients.t A i j h := (rfl)

@[simp]
theorem universal_s (i j : I) (h : i ≠ j)
    (p : Fin (edgeDegree A i j)) (q : Fin (edgeDegree A j i)) :
    (universal A).s i j h p q = UniversalCoefficients.s A
      ⟨i, j, h, p.cast (edgeDegree_def A i j), q.cast (edgeDegree_def A j i)⟩ := (rfl)

/-- The ring homomorphism specializing the universal parameters to a prescribed family. -/
def specialization (P : Parameters A k) : UniversalCoefficients A →+* k :=
  UniversalCoefficients.specialize A P.t P.t_symm
    (fun a ↦ P.s a.left a.right a.distinct
        (a.leftPower.cast (edgeDegree_def A a.left a.right).symm)
        (a.rightPower.cast (edgeDegree_def A a.right a.left).symm))
    (fun a ↦ by
      cases a with
      | mk i j h p q =>
        dsimp only
        rw [LowerSlot.swap_mk]
        exact
          (P.s_symm i j h (p.cast (edgeDegree_def A i j).symm)
            (q.cast (edgeDegree_def A j i).symm)).symm)

@[simp]
theorem specialization_t (P : Parameters A k) (i j : I) (h : i ≠ j) :
    P.specialization (UniversalCoefficients.t A i j h) = (P.t i j h : k) := by
  simp [specialization]

@[simp]
theorem specialization_s (P : Parameters A k) (a : LowerSlot A) :
    P.specialization (UniversalCoefficients.s A a) =
      P.s a.left a.right a.distinct
        (a.leftPower.cast (edgeDegree_def A a.left a.right).symm)
        (a.rightPower.cast (edgeDegree_def A a.right a.left).symm) := by
  simp [specialization]

/-- Every parameter family is the coefficient change of the universal family. -/
@[simp]
theorem map_universal_specialization (P : Parameters A k) :
    (universal A).map P.specialization = P := by
  ext i j h p q
  · simp
  · simp

/-- Specialization is uniquely determined by the resulting parameter family. -/
theorem specialization_eq_iff (P : Parameters A k) (f : UniversalCoefficients A →+* k) :
    P.specialization = f ↔ (universal A).map f = P := by
  constructor
  · rintro rfl
    exact map_universal_specialization P
  · intro hf
    apply UniversalCoefficients.hom_ext_parameters A
    · intro i j h
      have ht := congrArg (fun Q : Parameters A k ↦ (Q.t i j h : k)) hf
      simpa using ht.symm
    · intro a
      have hs := congrArg
        (fun Q : Parameters A k ↦ Q.s a.left a.right a.distinct
          (a.leftPower.cast (edgeDegree_def A a.left a.right).symm)
          (a.rightPower.cast (edgeDegree_def A a.right a.left).symm)) hf
      simpa using hs.symm

/-- The universal coefficient ring represents the parameter families for the fixed datum. -/
def universalEquiv (A : SymmetrizableDatum I) (k : Type*) [CommRing k] :
    (UniversalCoefficients A →+* k) ≃ Parameters A k where
  toFun f := (universal A).map f
  invFun P := P.specialization
  left_inv f := (specialization_eq_iff _ f).2 rfl
  right_inv := map_universal_specialization

@[simp]
theorem universalEquiv_apply (A : SymmetrizableDatum I) (f : UniversalCoefficients A →+* k) :
    universalEquiv A k f = (universal A).map f := (rfl)

@[simp]
theorem universalEquiv_symm_apply (P : Parameters A k) :
    (universalEquiv A k).symm P = P.specialization := (rfl)

/-- Changing the coefficient ring postcomposes the universal specialization map. -/
@[simp]
theorem specialization_map (P : Parameters A k) (f : k →+* k') :
    (P.map f).specialization = f.comp P.specialization := by
  apply (specialization_eq_iff _ _).2
  rw [← map_map, map_universal_specialization]

/-- Specializing the universal family to itself is the identity homomorphism. -/
@[simp]
theorem specialization_universal (A : SymmetrizableDatum I) :
    (universal A).specialization = RingHom.id _ := by
  apply (specialization_eq_iff _ _).2
  exact map_id _

/-- The universal quadratic polynomial specializes to the quadratic polynomial of any family. -/
@[simp]
theorem map_Q_universal (P : Parameters A k) (i j : I) :
    MvPolynomial.map P.specialization ((universal A).Q i j) = P.Q i j := by
  rw [← Q_map, map_universal_specialization]

/-- The universal braid polynomial specializes to the braid polynomial of any family. -/
@[simp]
theorem map_braidPolynomial_universal (P : Parameters A k) (i j : I) :
    MvPolynomial.map P.specialization ((universal A).braidPolynomial i j) =
      P.braidPolynomial i j := by
  rw [← braidPolynomial_map, map_universal_specialization]

end TauCeti.KLR.Parameters
