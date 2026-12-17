/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Ring
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.RingCoefficients

/-!
# The direct sum ring of Tate cohomology

The Tate cohomology of a finite group with trivial ring coefficients forms an integer-graded
ring. The class of `1` is the unit, and the product on homogeneous summands is `cupMul`.
The underlying ring uses the direct sum, so each element has only finitely many nonzero
homogeneous components.
-/

public noncomputable section

namespace TauCeti.TateCohomology

open scoped DirectSum

universe u

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] (R : Type u) [Ring R] [Algebra k R]

private theorem heq_cupMul {i j d : ℤ} (h : i + j = d)
    (x : tateCohomology (Rep.trivial k G R) i) (y : tateCohomology (Rep.trivial k G R) j) :
    HEq (cupMul R i j (i + j) rfl x y) (cupMul R i j d h x y) := by
  subst d
  rfl

/-- The graded ring structure on Tate cohomology with trivial ring coefficients. -/
instance instGRingTrivial : DirectSum.GRing (fun i ↦ ↥(tateCohomology (Rep.trivial k G R) i)) := by
  let H := fun i : ℤ ↦ ↥(tateCohomology (Rep.trivial k G R) i)
  letI : GradedMonoid.GOne H := ⟨trivialOne R⟩
  letI : GradedMonoid.GMul H :=
    ⟨fun {i j} a b ↦ cupMul (k := k) (G := G) R i j (i + j) rfl a b⟩
  exact
    { one := trivialOne R
      mul := fun {i j} a b ↦ cupMul (k := k) (G := G) R i j (i + j) rfl a b
      mul_zero := fun a ↦ map_zero (cupMul R _ _ _ rfl a)
      zero_mul := fun b ↦ map_zero ((cupMul R _ _ _ rfl).flip b)
      mul_add := fun a b c ↦ map_add (cupMul R _ _ _ rfl a) b c
      add_mul := fun a b c ↦ map_add ((cupMul R _ _ _ rfl).flip c) a b
      one_mul := fun ⟨i, a⟩ ↦ by
        exact Sigma.ext (zero_add i) ((heq_cupMul R (zero_add i) (trivialOne R) a).trans
          (heq_of_eq (trivialOne_cupMul (zero_add i) a)))
      mul_one := fun ⟨i, a⟩ ↦ by
        exact Sigma.ext (add_zero i) ((heq_cupMul R (add_zero i) a (trivialOne R)).trans
          (heq_of_eq (cupMul_trivialOne (add_zero i) a)))
      mul_assoc := fun ⟨i, a⟩ ⟨j, b⟩ ⟨l, c⟩ ↦ by
        exact Sigma.ext (add_assoc i j l)
          ((heq_cupMul R (add_assoc i j l) (cupMul R i j (i + j) rfl a b) c).trans
            (heq_of_eq (cupMul_assoc rfl rfl (add_assoc i j l) a b c)))
      gnpow := GradedMonoid.GMonoid.gnpowRec
      gnpow_zero' := GradedMonoid.GMonoid.gnpowRec_zero
      gnpow_succ' := GradedMonoid.GMonoid.gnpowRec_succ
      natCast := fun n ↦ n • trivialOne R
      natCast_zero := zero_nsmul _
      natCast_succ := fun _ ↦ succ_nsmul _ _
      intCast := fun n ↦ n • trivialOne R
      intCast_ofNat := fun _ ↦ ofNat_zsmul _ _
      intCast_negSucc_ofNat := fun _ ↦ negSucc_zsmul _ _ }

/-- The unit in the homogeneous monoid of Tate classes is the class of `1` in degree zero. -/
@[simp]
theorem gradedMonoid_mk_trivialOne :
    GradedMonoid.mk (A := fun i ↦ ↥(tateCohomology (Rep.trivial k G R) i)) 0 (trivialOne R) = 1 :=
  (rfl)

/-- Multiplication in the homogeneous monoid of Tate classes is the cup product. -/
@[simp]
theorem gradedMonoid_mk_mul_mk {i j : ℤ} (x : tateCohomology (Rep.trivial k G R) i)
    (y : tateCohomology (Rep.trivial k G R) j) :
    GradedMonoid.mk (A := fun d ↦ ↥(tateCohomology (Rep.trivial k G R) d)) i x *
        GradedMonoid.mk j y = GradedMonoid.mk (i + j) (cupMul R i j (i + j) rfl x y) :=
  (rfl)

/-- The graded ring unit is the degree-zero inclusion of the class of `1`. -/
@[simp]
theorem of_trivialOne :
    DirectSum.of (fun i ↦ ↥(tateCohomology (Rep.trivial k G R) i)) 0 (trivialOne R) = 1 :=
  (rfl)

/-- Two homogeneous inclusions multiply by taking the cup product. -/
@[simp]
theorem of_mul_of {i j : ℤ} (x : tateCohomology (Rep.trivial k G R) i)
    (y : tateCohomology (Rep.trivial k G R) j) :
    DirectSum.of (fun d ↦ ↥(tateCohomology (Rep.trivial k G R) d)) i x *
        DirectSum.of (fun d ↦ ↥(tateCohomology (Rep.trivial k G R) d)) j y =
      DirectSum.of (fun d ↦ ↥(tateCohomology (Rep.trivial k G R) d)) (i + j)
        (cupMul R i j (i + j) rfl x y) :=
  DirectSum.of_mul_of (A := fun d ↦ ↥(tateCohomology (Rep.trivial k G R) d)) x y

end TauCeti.TateCohomology
