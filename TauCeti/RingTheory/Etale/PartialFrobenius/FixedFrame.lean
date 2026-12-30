/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.LinearAlgebra.Matrix.Basis.Coord
public import TauCeti.RingTheory.Etale.FrobeniusFixedBasis
import TauCeti.RingTheory.Localization.Away.Finite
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
`TauCeti/AlgebraicGeometry/Shtuka/Global/EtaleTriviality.lean`. For `A` invertible it is moreover
faithfully flat over `R`, see `TauCeti/AlgebraicGeometry/Shtuka/Global/Lang.lean`.

## Main declarations

* `Matrix.partialFrobeniusMul`: the semilinear map `h ↦ A * φ(h)`;
* `TauCeti.PartialFrobenius.FixedTupleAlgebra`: the algebra of matrices with fixed columns,
  not necessarily square or invertible, and
  `TauCeti.PartialFrobenius.FixedTupleAlgebra.homEquiv`, its universal property;
* `TauCeti.PartialFrobenius.FixedTupleAlgebra.etale`,
  `TauCeti.PartialFrobenius.FixedTupleAlgebra.finite`: it is étale over `R`, and finite if `A` is
  invertible;
* `TauCeti.PartialFrobenius.FixedFrameAlgebra`: the algebra of fixed frames;
* `TauCeti.PartialFrobenius.FixedFrameAlgebra.homEquiv`: its universal property;
* `TauCeti.PartialFrobenius.FixedFrameAlgebra.algebraMap_surjective`: it is a quotient of the
  algebra of fixed `ι`-tuples;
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
open Algebra.TensorProduct (rTensor lTensor basis)
open FiniteField (frobeniusAlgHom)

noncomputable section

variable {k R S T B ι ι' κ : Type*} [Field k] [Fintype k] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [CommRing T] [Algebra k T] [Algebra R T] [IsScalarTower k R T]
  [CommRing B] [Algebra k B] [Fintype ι]

namespace Matrix

/-- The semilinear map `h ↦ A * φ(h)` on matrices over `S ⊗[k] B`, for a matrix `A` over
`R ⊗[k] B` and `φ` the partial Frobenius `c ⊗ x ↦ c ^ q ⊗ x` of `S ⊗[k] B`. -/
def partialFrobeniusMul (A : Matrix ι ι (R ⊗[k] B)) (h : Matrix ι ι' (S ⊗[k] B)) :
    Matrix ι ι' (S ⊗[k] B) :=
  A.map (rTensor B (IsScalarTower.toAlgHom k R S)) * h.map (rTensor B (frobeniusAlgHom k S))

theorem partialFrobeniusMul_def (A : Matrix ι ι (R ⊗[k] B)) (h : Matrix ι ι' (S ⊗[k] B)) :
    A.partialFrobeniusMul h = A.map (rTensor B (IsScalarTower.toAlgHom k R S)) *
      h.map (rTensor B (frobeniusAlgHom k S)) :=
  (rfl)

@[simp]
theorem partialFrobeniusMul_zero (A : Matrix ι ι (R ⊗[k] B)) :
    A.partialFrobeniusMul (0 : Matrix ι ι' (S ⊗[k] B)) = 0 := by
  rw [partialFrobeniusMul_def, Matrix.map_zero _ (map_zero _), Matrix.mul_zero]

@[simp]
theorem partialFrobeniusMul_add (A : Matrix ι ι (R ⊗[k] B)) (h h' : Matrix ι ι' (S ⊗[k] B)) :
    A.partialFrobeniusMul (h + h') = A.partialFrobeniusMul h + A.partialFrobeniusMul h' := by
  simp only [partialFrobeniusMul_def, Matrix.map_add _ (map_add _), Matrix.mul_add]

/-- The map `h ↦ A * φ(h)` is semilinear with respect to the partial Frobenius `φ`. -/
@[simp]
theorem partialFrobeniusMul_smul (A : Matrix ι ι (R ⊗[k] B)) (c : S ⊗[k] B)
    (h : Matrix ι ι' (S ⊗[k] B)) :
    A.partialFrobeniusMul (c • h) =
      rTensor B (frobeniusAlgHom k S) c • A.partialFrobeniusMul h := by
  rw [partialFrobeniusMul_def, Matrix.map_smul' _ _ _ (map_mul _), Matrix.mul_smul,
    ← partialFrobeniusMul_def]

/-- Multiplying `h` on the right by `C` multiplies `A * φ(h)` on the right by `φ(C)`. -/
theorem partialFrobeniusMul_mul {ι'' : Type*} [Fintype ι'] (A : Matrix ι ι (R ⊗[k] B))
    (h : Matrix ι ι' (S ⊗[k] B)) (C : Matrix ι' ι'' (S ⊗[k] B)) :
    A.partialFrobeniusMul (h * C) =
      A.partialFrobeniusMul h * C.map (rTensor B (frobeniusAlgHom k S)) := by
  rw [partialFrobeniusMul_def, Matrix.map_mul, ← Matrix.mul_assoc, ← partialFrobeniusMul_def]

/-- The semilinear map `h ↦ A * φ(h)` commutes with base change along an `R`-algebra map. -/
@[simp]
theorem partialFrobeniusMul_map (A : Matrix ι ι (R ⊗[k] B)) (f : S →ₐ[R] T)
    (h : Matrix ι ι' (S ⊗[k] B)) :
    A.partialFrobeniusMul (h.map (rTensor B (f.restrictScalars k))) =
      (A.partialFrobeniusMul h).map (rTensor B (f.restrictScalars k)) := by
  have h₁ : rTensor (R := k) B (IsScalarTower.toAlgHom k R T) =
      (rTensor (R := k) B (f.restrictScalars k)).comp
        (rTensor B (IsScalarTower.toAlgHom k R S)) := by
    ext <;> simp
  have h₂ : (rTensor (R := k) B (frobeniusAlgHom k T)).comp (rTensor B (f.restrictScalars k)) =
      (rTensor B (f.restrictScalars k)).comp (rTensor B (frobeniusAlgHom k S)) := by
    ext <;> simp
  simp only [partialFrobeniusMul_def, h₁, Matrix.map_map, Matrix.map_mul, ← AlgHom.coe_comp, h₂]

/-- The semilinear map `h ↦ A * φ(h)` commutes with a change of the `k`-algebra `B`. -/
@[simp]
theorem partialFrobeniusMul_map_lTensor {C : Type*} [CommRing C] [Algebra k C]
    (A : Matrix ι ι (R ⊗[k] B)) (g : B →ₐ[k] C) (h : Matrix ι ι' (S ⊗[k] B)) :
    (A.map (lTensor (S := k) R g)).partialFrobeniusMul (h.map (lTensor (S := k) S g)) =
      (A.partialFrobeniusMul h).map (lTensor (S := k) S g) := by
  simp only [partialFrobeniusMul_def, Matrix.map_mul, Matrix.map_map, ← AlgHom.coe_comp,
    ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]

/-- In the coordinates of the entries, `h ↦ A * φ(h)` is the Frobenius `Matrix.frobeniusMul` of the
block matrix over `R` of the left multiplications by the entries of `A`. -/
theorem basisCoord_partialFrobeniusMul [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ k B) (A : Matrix ι ι (R ⊗[k] B)) (h : Matrix ι ι' (S ⊗[k] B)) :
    (A.partialFrobeniusMul h).basisCoord (basis S b) =
      (comp ι ι κ κ R (A.map (Algebra.leftMulMatrix (basis R b)))).frobeniusMul (Fintype.card k)
        (h.basisCoord (basis S b)) := by
  rw [partialFrobeniusMul_def, basisCoord_mul, basisCoord_map_rTensor,
    comp_map_leftMulMatrix_map_rTensor, Matrix.frobeniusMul_def, IsScalarTower.coe_toAlgHom',
    FiniteField.coe_frobeniusAlgHom]

end Matrix

namespace TauCeti.PartialFrobenius

section Norm

variable [DecidableEq ι]

/-- The norm `s` of the determinant of a matrix fixed by `h ↦ A * φ(h)` is divisible by `s ^ q`, for
`q` the number of elements of `k`. -/
private theorem norm_det_pow_card_dvd {A : Matrix ι ι (R ⊗[k] B)}
    {h : Matrix ι ι (S ⊗[k] B)} (hh : A.partialFrobeniusMul h = h) :
    Algebra.norm S h.det ^ Fintype.card k ∣ Algebra.norm S h.det := by
  refine ⟨Algebra.norm S (A.map (rTensor B (IsScalarTower.toAlgHom k R S))).det, ?_⟩
  conv_lhs => rw [← hh, partialFrobeniusMul_def, det_mul, map_mul,
    TauCeti.Algebra.norm_det_map_rTensor (frobeniusAlgHom k S), FiniteField.frobeniusAlgHom_apply,
    mul_comm]

end Norm

variable [Fintype κ] [DecidableEq κ] (b : Module.Basis κ k B)

variable (A : Matrix ι ι (R ⊗[k] B))

variable (ι') in
/-- The algebra representing the `ι × ι'` matrices `h` over `S ⊗[k] B` with `A * φ(h) = h`, that is,
the `ι'`-tuples of fixed vectors. In coordinates these are the tuples of vectors fixed by the
Frobenius of the block matrix over `R` of the left multiplications by the entries of `A`. -/
abbrev FixedTupleAlgebra : Type _ :=
  (comp ι ι κ κ R (A.map (Algebra.leftMulMatrix (basis R b)))).FrobeniusFixedTupleAlgebra
    (Fintype.card k) ι'

namespace FixedTupleAlgebra

variable (ι') in
/-- The universal `ι × ι'` matrix `h` with `A * φ(h) = h`. -/
def universalTuple : Matrix ι ι' (FixedTupleAlgebra ι' b A ⊗[k] B) :=
  (basisCoordEquiv ι ι' (basis (FixedTupleAlgebra ι' b A) b)).symm
    FrobeniusFixedTupleAlgebra.universalMatrix

/-- The coordinates of the universal matrix are the generators of the algebra. -/
@[simp]
theorem basisCoord_universalTuple :
    (universalTuple ι' b A).basisCoord (basis (FixedTupleAlgebra ι' b A) b) =
      FrobeniusFixedTupleAlgebra.universalMatrix := by
  rw [universalTuple, basisCoord_basisCoordEquiv_symm]

@[simp]
theorem partialFrobeniusMul_universalTuple :
    A.partialFrobeniusMul (universalTuple ι' b A) = universalTuple ι' b A := by
  rw [← basisCoord_inj (basis (FixedTupleAlgebra ι' b A) b), basisCoord_partialFrobeniusMul,
    basisCoord_universalTuple,
    FrobeniusFixedTupleAlgebra.frobeniusMul_universalMatrix]

variable {b A}

/-- The algebra map out of the algebra of fixed tuples attached to a matrix `h` over `S ⊗[k] B` with
`A * φ(h) = h`. -/
def lift (h : Matrix ι ι' (S ⊗[k] B)) (hh : A.partialFrobeniusMul h = h) :
    FixedTupleAlgebra ι' b A →ₐ[R] S :=
  FrobeniusFixedTupleAlgebra.lift (h.basisCoord (basis S b))
    (by rw [← basisCoord_partialFrobeniusMul, hh])

/-- The algebra map attached to `h` sends the universal matrix to `h`. -/
@[simp]
theorem map_universalTuple_lift (h : Matrix ι ι' (S ⊗[k] B)) (hh : A.partialFrobeniusMul h = h) :
    (universalTuple ι' b A).map (rTensor B ((lift h hh).restrictScalars k)) = h := by
  rw [← basisCoord_inj (basis S b), basisCoord_map_rTensor, basisCoord_universalTuple,
    AlgHom.coe_restrictScalars', lift, FrobeniusFixedTupleAlgebra.map_universalMatrix_lift]

/-- Two algebra maps out of the algebra of fixed tuples agree if they agree on the universal
matrix. The priority is above that of the lemma for `Matrix.FrobeniusFixedTupleAlgebra`, of which
this algebra is an abbreviation. -/
@[ext high]
theorem algHom_ext {f g : FixedTupleAlgebra ι' b A →ₐ[R] S}
    (h : (universalTuple ι' b A).map (rTensor B (f.restrictScalars k)) =
      (universalTuple ι' b A).map (rTensor B (g.restrictScalars k))) : f = g := by
  rw [← basisCoord_inj (basis S b), basisCoord_map_rTensor, basisCoord_map_rTensor,
    basisCoord_universalTuple, AlgHom.coe_restrictScalars', AlgHom.coe_restrictScalars'] at h
  exact FrobeniusFixedTupleAlgebra.algHom_ext h

variable (S ι' b A) in
/-- **The universal property of the algebra of fixed tuples**: its `R`-algebra maps to `S` are the
`ι × ι'` matrices `h` over `S ⊗[k] B` with `A * φ(h) = h`. -/
def homEquiv : (FixedTupleAlgebra ι' b A →ₐ[R] S) ≃
    {h : Matrix ι ι' (S ⊗[k] B) // A.partialFrobeniusMul h = h} where
  toFun f := ⟨(universalTuple ι' b A).map (rTensor B (f.restrictScalars k)),
    by rw [partialFrobeniusMul_map, partialFrobeniusMul_universalTuple]⟩
  invFun h := lift h.val h.property
  left_inv _ := algHom_ext (map_universalTuple_lift _ _)
  right_inv _ := Subtype.ext (map_universalTuple_lift _ _)

@[simp]
theorem homEquiv_apply_coe (f : FixedTupleAlgebra ι' b A →ₐ[R] S) :
    (homEquiv S ι' b A f : Matrix ι ι' (S ⊗[k] B)) =
      (universalTuple ι' b A).map (rTensor B (f.restrictScalars k)) :=
  (rfl)

@[simp]
theorem homEquiv_symm_apply (h : {h : Matrix ι ι' (S ⊗[k] B) // A.partialFrobeniusMul h = h}) :
    (homEquiv S ι' b A).symm h = lift h.val h.property :=
  (rfl)

variable (b A) in
/-- The algebra of fixed tuples is étale over `R`, for any matrix `A`. -/
instance etale [Finite ι'] : Algebra.Etale R (FixedTupleAlgebra ι' b A) :=
  FrobeniusFixedTupleAlgebra.etale (by
    rw [← map_natCast (algebraMap k R), Nat.cast_card_eq_zero, map_zero])

variable (ι' b) in
/-- If `A` is invertible, the algebra of fixed tuples is finite over `R`. -/
theorem finite [DecidableEq ι] [Finite ι'] (hA : IsUnit A) :
    Module.Finite R (FixedTupleAlgebra ι' b A) := by
  have hA' := (hA.map (Algebra.leftMulMatrix (basis R b)).mapMatrix).map (compRingEquiv ι κ R)
  rw [compRingEquiv_apply, AlgHom.mapMatrix_apply] at hA'
  exact FrobeniusFixedTupleAlgebra.finite ((isUnit_iff_isUnit_det _).mp hA') Fintype.one_lt_card

end FixedTupleAlgebra

open FixedTupleAlgebra (universalTuple partialFrobeniusMul_universalTuple)

variable [DecidableEq ι]

/-- **The algebra of fixed frames.** Its `R`-algebra maps to `S` are the invertible matrices `h`
over `S ⊗[k] B` with `A * φ(h) = h`, for `φ` the partial Frobenius, see
`TauCeti.PartialFrobenius.FixedFrameAlgebra.homEquiv`. It is the localization of the algebra of
fixed tuples away from the norm of the determinant of the universal matrix. -/
abbrev FixedFrameAlgebra : Type _ :=
  Localization.Away (Algebra.norm (FixedTupleAlgebra ι b A) (universalTuple ι b A).det)

namespace FixedFrameAlgebra

/-- The universal invertible matrix `h` with `A * φ(h) = h`. -/
def universalFrame : Matrix ι ι (FixedFrameAlgebra b A ⊗[k] B) :=
  (universalTuple ι b A).map
    (rTensor B (IsScalarTower.toAlgHom k (FixedTupleAlgebra ι b A) (FixedFrameAlgebra b A)))

theorem universalFrame_def : universalFrame b A = (universalTuple ι b A).map
    (rTensor B (IsScalarTower.toAlgHom k (FixedTupleAlgebra ι b A) (FixedFrameAlgebra b A))) :=
  (rfl)

@[simp]
theorem partialFrobeniusMul_universalFrame :
    A.partialFrobeniusMul (universalFrame b A) = universalFrame b A := by
  have h := partialFrobeniusMul_map A
    (IsScalarTower.toAlgHom R (FixedTupleAlgebra ι b A) (FixedFrameAlgebra b A))
    (universalTuple ι b A)
  rw [partialFrobeniusMul_universalTuple] at h
  -- Restricting scalars in `IsScalarTower.toAlgHom` from `R` to `k` does not change the map.
  exact h

theorem isUnit_universalFrame : IsUnit (universalFrame b A) := by
  have := Module.Finite.of_basis b
  rw [isUnit_iff_isUnit_det, ← _root_.Algebra.isUnit_norm_iff (R := FixedFrameAlgebra b A),
    universalFrame_def, TauCeti.Algebra.norm_det_map_rTensor, IsScalarTower.coe_toAlgHom']
  exact IsLocalization.Away.algebraMap_isUnit _

variable {b A}

private theorem isUnit_lift_norm_det (h : Matrix ι ι (S ⊗[k] B)) (hh : A.partialFrobeniusMul h = h)
    (hu : IsUnit h) : IsUnit (FixedTupleAlgebra.lift h hh
      (Algebra.norm (FixedTupleAlgebra ι b A) (universalTuple ι b A).det)) := by
  have h₁ := ((isUnit_iff_isUnit_det h).mp hu).map (Algebra.norm S)
  rwa [← FixedTupleAlgebra.map_universalTuple_lift (b := b) h hh,
    TauCeti.Algebra.norm_det_map_rTensor, AlgHom.restrictScalars_apply] at h₁

/-- The algebra map out of the algebra of fixed frames attached to an invertible matrix `h` over
`S ⊗[k] B` with `A * φ(h) = h`. -/
def lift (h : Matrix ι ι (S ⊗[k] B)) (hh : A.partialFrobeniusMul h = h) (hu : IsUnit h) :
    FixedFrameAlgebra b A →ₐ[R] S :=
  IsLocalization.Away.liftAlgHom (A := R)
    (Algebra.norm (FixedTupleAlgebra ι b A) (universalTuple ι b A).det)
    (isUnit_lift_norm_det h hh hu)

/-- On the algebra of fixed tuples, the algebra map attached to `h` is
`TauCeti.PartialFrobenius.FixedTupleAlgebra.lift`. -/
@[simp]
theorem lift_algebraMap (h : Matrix ι ι (S ⊗[k] B)) (hh : A.partialFrobeniusMul h = h)
    (hu : IsUnit h) (x : FixedTupleAlgebra ι b A) :
    lift h hh hu (algebraMap _ (FixedFrameAlgebra b A) x) = FixedTupleAlgebra.lift h hh x := by
  rw [lift, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- An algebra map out of the algebra of fixed frames, read on the universal matrix of the algebra
of fixed tuples. -/
private theorem map_universalFrame (f : FixedFrameAlgebra b A →ₐ[R] S) :
    (universalFrame b A).map (rTensor B (f.restrictScalars k)) =
      (universalTuple ι b A).map (rTensor B
        ((f.comp (IsScalarTower.toAlgHom R (FixedTupleAlgebra ι b A) _)).restrictScalars k)) := by
  have h : (f.comp (IsScalarTower.toAlgHom R (FixedTupleAlgebra ι b A) _)).restrictScalars k =
      (f.restrictScalars k).comp (IsScalarTower.toAlgHom k (FixedTupleAlgebra ι b A) _) :=
    AlgHom.ext fun x ↦ by simp
  rw [h, universalFrame_def, Matrix.map_map, ← AlgHom.coe_comp, Algebra.TensorProduct.rTensor_comp]

/-- The algebra map attached to `h` sends the universal matrix to `h`. -/
@[simp]
theorem map_universalFrame_lift (h : Matrix ι ι (S ⊗[k] B)) (hh : A.partialFrobeniusMul h = h)
    (hu : IsUnit h) :
    (universalFrame b A).map (rTensor B ((lift h hh hu).restrictScalars k)) = h := by
  have h₁ : (lift h hh hu).comp (IsScalarTower.toAlgHom R (FixedTupleAlgebra ι b A) _) =
      FixedTupleAlgebra.lift h hh := AlgHom.ext (lift_algebraMap h hh hu)
  rw [map_universalFrame, h₁, FixedTupleAlgebra.map_universalTuple_lift]

/-- Two algebra maps out of the algebra of fixed frames agree if they agree on the universal
matrix. The priority is above that of the lemma for localizations, of which this algebra is one. -/
@[ext high]
theorem algHom_ext {f g : FixedFrameAlgebra b A →ₐ[R] S}
    (h : (universalFrame b A).map (rTensor B (f.restrictScalars k)) =
      (universalFrame b A).map (rTensor B (g.restrictScalars k))) : f = g := by
  rw [map_universalFrame, map_universalFrame] at h
  exact IsLocalization.algHom_ext (Submonoid.powers
    (Algebra.norm (FixedTupleAlgebra ι b A) (universalTuple ι b A).det))
      (FixedTupleAlgebra.algHom_ext h)

variable (S b A) in
/-- **The universal property of the algebra of fixed frames**: its `R`-algebra maps to `S` are the
invertible matrices `h` over `S ⊗[k] B` with `A * φ(h) = h`. -/
def homEquiv : (FixedFrameAlgebra b A →ₐ[R] S) ≃
    {h : Matrix ι ι (S ⊗[k] B) // A.partialFrobeniusMul h = h ∧ IsUnit h} where
  toFun f := ⟨(universalFrame b A).map (rTensor B (f.restrictScalars k)),
    by rw [partialFrobeniusMul_map, partialFrobeniusMul_universalFrame],
    by simpa only [AlgHom.mapMatrix_apply] using
      (isUnit_universalFrame b A).map (rTensor B (f.restrictScalars k)).mapMatrix⟩
  invFun h := lift h.val h.property.1 h.property.2
  left_inv _ := algHom_ext (map_universalFrame_lift _ _ _)
  right_inv _ := Subtype.ext (map_universalFrame_lift _ _ _)

@[simp]
theorem homEquiv_apply_coe (f : FixedFrameAlgebra b A →ₐ[R] S) :
    (homEquiv S b A f : Matrix ι ι (S ⊗[k] B)) =
      (universalFrame b A).map (rTensor B (f.restrictScalars k)) :=
  (rfl)

@[simp]
theorem homEquiv_symm_apply
    (h : {h : Matrix ι ι (S ⊗[k] B) // A.partialFrobeniusMul h = h ∧ IsUnit h}) :
    (homEquiv S b A).symm h = lift h.val h.property.1 h.property.2 :=
  (rfl)

variable (b A) in
/-- The algebra of fixed frames is étale over `R`, for any matrix `A`. -/
instance etale : Algebra.Etale R (FixedFrameAlgebra b A) :=
  .comp R (FixedTupleAlgebra ι b A) _

variable (b A) in
/-- The algebra of fixed frames is a quotient of the algebra of fixed tuples, for any matrix `A`:
the norm `s` of the determinant of the universal matrix is divisible by `s ^ 2`, so that inverting
it is passing to a quotient. -/
theorem algebraMap_surjective :
    Function.Surjective (algebraMap (FixedTupleAlgebra ι b A) (FixedFrameAlgebra b A)) :=
  IsLocalization.Away.algebraMap_surjective_of_sq_dvd <|
    (pow_dvd_pow _ (Fintype.one_lt_card (α := k))).trans
      (norm_det_pow_card_dvd (partialFrobeniusMul_universalTuple b A))

variable (b) in
/-- If `A` is invertible, the algebra of fixed frames is finite over `R`. -/
theorem finite (hA : IsUnit A) : Module.Finite R (FixedFrameAlgebra b A) :=
  have := FixedTupleAlgebra.finite ι b hA
  Module.Finite.of_surjective (IsScalarTower.toAlgHom R (FixedTupleAlgebra ι b A) _).toLinearMap
    (algebraMap_surjective b A)

end FixedFrameAlgebra

end TauCeti.PartialFrobenius
