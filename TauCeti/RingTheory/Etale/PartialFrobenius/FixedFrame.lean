/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.LinearAlgebra.Basis.EntryCoordinates
public import TauCeti.RingTheory.Etale.FrobeniusFixedBasis
import TauCeti.RingTheory.Localization.Away.Quotient
import TauCeti.RingTheory.Norm.NonZeroDivisors
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The algebra of frames fixed by a partial Frobenius

Let `k` be a finite field with `q` elements, `R` a commutative `k`-algebra and `B` a commutative
`k`-algebra with a finite basis `b`. The _partial Frobenius_ of `S ⊗[k] B`, for an `R`-algebra `S`,
is `c ⊗ x ↦ c ^ q ⊗ x`. An invertible matrix `A` over `R ⊗[k] B` defines a semilinear map
`h ↦ A * φ(h)` on column vectors over `S ⊗[k] B`, for `φ` the partial Frobenius. We construct a
finite étale `R`-algebra `TauCeti.PartialFrobenius.FixedFrameAlgebra b A` which represents the
functor sending `S` to the set of invertible matrices `h` over `S ⊗[k] B` with `A * φ(h) = h`, that
is, of bases of fixed vectors.

For `B = k` this is the algebra `Matrix.FrobeniusFixedBasisAlgebra` of fixed bases of a Frobenius
module. In general, the coordinates in `b` of a fixed vector form a fixed vector for a matrix over
`R` of larger size, so that matrices with fixed columns are represented by a
`Matrix.FrobeniusFixedTupleAlgebra`. Such a matrix `h` is invertible if and only if the norm
`s ∈ S` of `det h` is a unit. Since `s = N(det A) * s ^ q`, inverting `s` is passing to a quotient,
so that the resulting algebra is still finite over `R`.

This algebra trivializes shtukas without legs on `Spec B` over `Spec R`, see
`TauCeti/AlgebraicGeometry/Shtuka/Global/EtaleTriviality.lean`.

## Main declarations

* `TauCeti.PartialFrobenius.frobeniusMul`: the semilinear map `h ↦ A * φ(h)`;
* `TauCeti.PartialFrobenius.FixedFrameAlgebra`: the algebra of fixed frames;
* `TauCeti.PartialFrobenius.FixedFrameAlgebra.homEquiv`: its universal property;
* `TauCeti.PartialFrobenius.FixedFrameAlgebra.etale`,
  `TauCeti.PartialFrobenius.FixedFrameAlgebra.finite`: it is étale over `R`, and finite if `A` is
  invertible.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, Modular functions of one
  variable III, Lecture Notes in Math. 350 (1973), §4.1.
* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
-/

public section

open Matrix
open scoped TensorProduct
open Algebra.TensorProduct (rTensor basis)
open FiniteField (frobeniusAlgHom)

noncomputable section

namespace TauCeti.PartialFrobenius

variable {k R S T B ι ι' κ : Type*} [Field k] [Fintype k] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [CommRing T] [Algebra k T] [Algebra R T] [IsScalarTower k R T]
  [CommRing B] [Algebra k B] [Fintype ι]

/-- The semilinear map `h ↦ A * φ(h)` on matrices over `S ⊗[k] B`, for a matrix `A` over
`R ⊗[k] B` and `φ` the partial Frobenius `c ⊗ x ↦ c ^ q ⊗ x` of `S ⊗[k] B`. -/
def frobeniusMul (A : Matrix ι ι (R ⊗[k] B)) (h : Matrix ι ι' (S ⊗[k] B)) :
    Matrix ι ι' (S ⊗[k] B) :=
  A.map (rTensor B (IsScalarTower.toAlgHom k R S)) * h.map (rTensor B (frobeniusAlgHom k S))

theorem frobeniusMul_def (A : Matrix ι ι (R ⊗[k] B)) (h : Matrix ι ι' (S ⊗[k] B)) :
    frobeniusMul A h = A.map (rTensor B (IsScalarTower.toAlgHom k R S)) *
      h.map (rTensor B (frobeniusAlgHom k S)) :=
  (rfl)

/-- The semilinear map `h ↦ A * φ(h)` commutes with base change along an `R`-algebra map. -/
theorem frobeniusMul_map (A : Matrix ι ι (R ⊗[k] B)) (f : S →ₐ[R] T)
    (h : Matrix ι ι' (S ⊗[k] B)) :
    frobeniusMul A (h.map (rTensor B (f.restrictScalars k))) =
      (frobeniusMul A h).map (rTensor B (f.restrictScalars k)) := by
  have h₁ : rTensor (R := k) B (IsScalarTower.toAlgHom k R T) =
      (rTensor (R := k) B (f.restrictScalars k)).comp
        (rTensor B (IsScalarTower.toAlgHom k R S)) := by
    ext <;> simp
  have h₂ : (rTensor (R := k) B (frobeniusAlgHom k T)).comp (rTensor B (f.restrictScalars k)) =
      (rTensor B (f.restrictScalars k)).comp (rTensor B (frobeniusAlgHom k S)) := by
    ext <;> simp
  simp only [frobeniusMul_def, h₁, Matrix.map_map, Matrix.map_mul, ← AlgHom.coe_comp, h₂]

section Norm

variable [DecidableEq ι]

omit [Fintype k] in
private theorem norm_det_map_rTensor (f : S →ₐ[k] T)
    (h : Matrix ι ι (S ⊗[k] B)) :
    Algebra.norm T (h.map (rTensor B f)).det = f (Algebra.norm S h.det) := by
  rw [← Algebra.norm_rTensor, AlgHom.map_det, AlgHom.mapMatrix_apply]

/-- The norm `s` of the determinant of a matrix fixed by `h ↦ A * φ(h)` satisfies
`s = N(det A) * s ^ q`. -/
private theorem norm_det_pow_card_dvd {A : Matrix ι ι (R ⊗[k] B)}
    {h : Matrix ι ι (S ⊗[k] B)} (hh : frobeniusMul A h = h) :
    Algebra.norm S h.det ^ Fintype.card k ∣ Algebra.norm S h.det := by
  refine ⟨Algebra.norm S (A.map (rTensor B (IsScalarTower.toAlgHom k R S))).det, ?_⟩
  conv_lhs => rw [← hh, frobeniusMul_def, det_mul, map_mul,
    norm_det_map_rTensor (frobeniusAlgHom k S), FiniteField.frobeniusAlgHom_apply, mul_comm]

end Norm

variable [Fintype κ] [DecidableEq κ] (b : Module.Basis κ k B)

/-- In the coordinates of the entries, `h ↦ A * φ(h)` is the Frobenius `Matrix.frobeniusMul` of the
block matrix over `R` of the left multiplications by the entries of `A`. -/
theorem matrixEquivFun_frobeniusMul (A : Matrix ι ι (R ⊗[k] B)) (h : Matrix ι ι' (S ⊗[k] B)) :
    (basis S b).matrixEquivFun ι ι' (frobeniusMul A h) =
      (comp ι ι κ κ R (A.map (Algebra.leftMulMatrix (basis R b)))).frobeniusMul (Fintype.card k)
        ((basis S b).matrixEquivFun ι ι' h) := by
  rw [frobeniusMul_def, Module.Basis.matrixEquivFun_mul, b.matrixEquivFun_map_rTensor,
    b.comp_map_leftMulMatrix_map_rTensor, Matrix.frobeniusMul_def]
  -- `IsScalarTower.toAlgHom k R S` is `algebraMap R S`, and `frobeniusAlgHom k S` is
  -- `c ↦ c ^ Fintype.card k`, by definition.
  rfl

variable (A : Matrix ι ι (R ⊗[k] B))

/-- The algebra representing the matrices `h` over `S ⊗[k] B`, invertible or not, with
`A * φ(h) = h`. In coordinates these are the tuples of vectors fixed by the Frobenius of the block
matrix over `R` of the left multiplications by the entries of `A`. -/
abbrev FixedTupleAlgebra : Type _ :=
  (comp ι ι κ κ R (A.map (Algebra.leftMulMatrix (basis R b)))).FrobeniusFixedTupleAlgebra
    (Fintype.card k) ι

/-- The universal matrix `h` with `A * φ(h) = h`. -/
def universalTuple : Matrix ι ι (FixedTupleAlgebra b A ⊗[k] B) :=
  ((basis (FixedTupleAlgebra b A) b).matrixEquivFun ι ι).symm
    FrobeniusFixedTupleAlgebra.universalMatrix

/-- The coordinates of the universal matrix are the generators of the algebra. -/
@[simp]
theorem matrixEquivFun_universalTuple :
    (basis (FixedTupleAlgebra b A) b).matrixEquivFun ι ι (universalTuple b A) =
      FrobeniusFixedTupleAlgebra.universalMatrix :=
  Equiv.apply_symm_apply _ _

@[simp]
theorem frobeniusMul_universalTuple :
    frobeniusMul A (universalTuple b A) = universalTuple b A := by
  apply ((basis (FixedTupleAlgebra b A) b).matrixEquivFun ι ι).injective
  rw [matrixEquivFun_frobeniusMul, matrixEquivFun_universalTuple,
    FrobeniusFixedTupleAlgebra.frobeniusMul_universalMatrix]

variable {A} in
private theorem universalTuple_map_lift (h : Matrix ι ι (S ⊗[k] B)) (hh : frobeniusMul A h = h) :
    (universalTuple b A).map (rTensor B ((FrobeniusFixedTupleAlgebra.lift
      ((basis S b).matrixEquivFun ι ι h)
        (by rw [← matrixEquivFun_frobeniusMul, hh])).restrictScalars k)) = h := by
  apply ((basis S b).matrixEquivFun ι ι).injective
  rw [b.matrixEquivFun_map_rTensor, matrixEquivFun_universalTuple]
  exact FrobeniusFixedTupleAlgebra.map_universalMatrix_lift _ _

variable [DecidableEq ι]

/-- **The algebra of fixed frames.** Its `R`-algebra maps to `S` are the invertible matrices `h`
over `S ⊗[k] B` with `A * φ(h) = h`, for `φ` the partial Frobenius, see
`TauCeti.PartialFrobenius.FixedFrameAlgebra.homEquiv`. It is the localization of the algebra of
fixed tuples away from the norm of the determinant of the universal matrix. -/
abbrev FixedFrameAlgebra : Type _ :=
  Localization.Away (Algebra.norm (FixedTupleAlgebra b A) (universalTuple b A).det)

namespace FixedFrameAlgebra

/-- The universal invertible matrix `h` with `A * φ(h) = h`. -/
def universalFrame : Matrix ι ι (FixedFrameAlgebra b A ⊗[k] B) :=
  (universalTuple b A).map
    (rTensor B (IsScalarTower.toAlgHom k (FixedTupleAlgebra b A) (FixedFrameAlgebra b A)))

theorem universalFrame_def : universalFrame b A = (universalTuple b A).map
    (rTensor B (IsScalarTower.toAlgHom k (FixedTupleAlgebra b A) (FixedFrameAlgebra b A))) :=
  (rfl)

@[simp]
theorem frobeniusMul_universalFrame :
    frobeniusMul A (universalFrame b A) = universalFrame b A := by
  have h := frobeniusMul_map A
    (IsScalarTower.toAlgHom R (FixedTupleAlgebra b A) (FixedFrameAlgebra b A)) (universalTuple b A)
  rw [frobeniusMul_universalTuple] at h
  -- Restricting scalars in `IsScalarTower.toAlgHom` from `R` to `k` does not change the map.
  exact h

theorem isUnit_universalFrame : IsUnit (universalFrame b A) := by
  have := Module.Finite.of_basis b
  rw [isUnit_iff_isUnit_det, ← _root_.Algebra.isUnit_norm_iff (R := FixedFrameAlgebra b A),
    universalFrame_def, norm_det_map_rTensor]
  exact IsLocalization.Away.algebraMap_isUnit _

variable {b A}

private theorem isUnit_lift_norm_det (h : Matrix ι ι (S ⊗[k] B)) (hh : frobeniusMul A h = h)
    (hu : IsUnit h) : IsUnit (FrobeniusFixedTupleAlgebra.lift ((basis S b).matrixEquivFun ι ι h)
      (by rw [← matrixEquivFun_frobeniusMul, hh])
        (Algebra.norm (FixedTupleAlgebra b A) (universalTuple b A).det)) := by
  have h₁ := ((isUnit_iff_isUnit_det h).mp hu).map (Algebra.norm S)
  rw [← universalTuple_map_lift b h hh, norm_det_map_rTensor] at h₁
  exact h₁

/-- The algebra map out of the algebra of fixed frames attached to an invertible matrix `h` over
`S ⊗[k] B` with `A * φ(h) = h`. -/
def lift (h : Matrix ι ι (S ⊗[k] B)) (hh : frobeniusMul A h = h) (hu : IsUnit h) :
    FixedFrameAlgebra b A →ₐ[R] S :=
  IsLocalization.Away.liftAlgHom (A := R)
    (Algebra.norm (FixedTupleAlgebra b A) (universalTuple b A).det) (isUnit_lift_norm_det h hh hu)

private theorem lift_algebraMap (h : Matrix ι ι (S ⊗[k] B)) (hh : frobeniusMul A h = h)
    (hu : IsUnit h) (x : FixedTupleAlgebra b A) :
    lift h hh hu (algebraMap _ (FixedFrameAlgebra b A) x) =
      FrobeniusFixedTupleAlgebra.lift ((basis S b).matrixEquivFun ι ι h)
        (by rw [← matrixEquivFun_frobeniusMul, hh]) x :=
  IsLocalization.Away.lift_eq (S := FixedFrameAlgebra b A) _ (isUnit_lift_norm_det h hh hu) x

/-- The algebra map attached to `h` sends the universal matrix to `h`. -/
@[simp]
theorem universalFrame_map_lift (h : Matrix ι ι (S ⊗[k] B)) (hh : frobeniusMul A h = h)
    (hu : IsUnit h) :
    (universalFrame b A).map (rTensor B ((lift h hh hu).restrictScalars k)) = h := by
  conv_rhs => rw [← universalTuple_map_lift b h hh]
  rw [universalFrame_def, Matrix.map_map, ← AlgHom.coe_comp, ← Algebra.TensorProduct.rTensor_comp]
  congr 3
  exact AlgHom.ext fun x ↦ lift_algebraMap h hh hu x

/-- Two algebra maps out of the algebra of fixed frames agree if they agree on the universal
matrix. -/
theorem algHom_ext {f g : FixedFrameAlgebra b A →ₐ[R] S}
    (h : (universalFrame b A).map (rTensor B (f.restrictScalars k)) =
      (universalFrame b A).map (rTensor B (g.restrictScalars k))) : f = g := by
  refine IsLocalization.algHom_ext (Submonoid.powers
    (Algebra.norm (FixedTupleAlgebra b A) (universalTuple b A).det))
      (FrobeniusFixedTupleAlgebra.algHom_ext ?_)
  replace h := congrArg ((basis S b).matrixEquivFun ι ι) h
  rw [universalFrame_def, b.matrixEquivFun_map_rTensor, b.matrixEquivFun_map_rTensor,
    b.matrixEquivFun_map_rTensor, b.matrixEquivFun_map_rTensor, matrixEquivFun_universalTuple,
    Matrix.map_map, Matrix.map_map] at h
  exact h

variable (S b A) in
/-- **The universal property of the algebra of fixed frames**: its `R`-algebra maps to `S` are the
invertible matrices `h` over `S ⊗[k] B` with `A * φ(h) = h`. -/
def homEquiv : (FixedFrameAlgebra b A →ₐ[R] S) ≃
    {h : Matrix ι ι (S ⊗[k] B) // frobeniusMul A h = h ∧ IsUnit h} where
  toFun f := ⟨(universalFrame b A).map (rTensor B (f.restrictScalars k)),
    by rw [frobeniusMul_map, frobeniusMul_universalFrame],
    (isUnit_universalFrame b A).map (rTensor B (f.restrictScalars k)).mapMatrix⟩
  invFun h := lift h.val h.property.1 h.property.2
  left_inv _ := algHom_ext (universalFrame_map_lift _ _ _)
  right_inv _ := Subtype.ext (universalFrame_map_lift _ _ _)

@[simp]
theorem homEquiv_apply_coe (f : FixedFrameAlgebra b A →ₐ[R] S) :
    (homEquiv S b A f : Matrix ι ι (S ⊗[k] B)) =
      (universalFrame b A).map (rTensor B (f.restrictScalars k)) :=
  (rfl)

@[simp]
theorem homEquiv_symm_apply
    (h : {h : Matrix ι ι (S ⊗[k] B) // frobeniusMul A h = h ∧ IsUnit h}) :
    (homEquiv S b A).symm h = lift h.val h.property.1 h.property.2 :=
  (rfl)

variable (b A) in
/-- The algebra of fixed frames is étale over `R`, for any matrix `A`. -/
theorem etale : Algebra.Etale R (FixedFrameAlgebra b A) := by
  have : Algebra.Etale R (FixedTupleAlgebra b A) :=
    FrobeniusFixedTupleAlgebra.etale (by
      rw [← map_natCast (algebraMap k R), Nat.cast_card_eq_zero, map_zero])
  infer_instance

variable (b) in
/-- If `A` is invertible, the algebra of fixed frames is finite over `R`. The norm `s` of the
determinant of the universal matrix is divisible by `s ^ 2`, so that the algebra of fixed frames is
a quotient of the algebra of fixed tuples. -/
theorem finite (hA : IsUnit A) : Module.Finite R (FixedFrameAlgebra b A) := by
  have h2 : 2 ≤ Fintype.card k := Fintype.one_lt_card
  have hA' := (hA.map (Algebra.leftMulMatrix (basis R b)).mapMatrix).map (compRingEquiv ι κ R)
  have : Module.Finite R (FixedTupleAlgebra b A) :=
    FrobeniusFixedTupleAlgebra.finite ((isUnit_iff_isUnit_det _).mp hA') h2
  have hs : Function.Surjective
      (algebraMap (FixedTupleAlgebra b A) (FixedFrameAlgebra b A)) :=
    IsLocalization.Away.algebraMap_surjective_of_sq_dvd
      ((pow_dvd_pow _ h2).trans (norm_det_pow_card_dvd (frobeniusMul_universalTuple b A)))
  exact Module.Finite.of_surjective
    (IsScalarTower.toAlgHom R (FixedTupleAlgebra b A) _).toLinearMap hs

end FixedFrameAlgebra

end TauCeti.PartialFrobenius
