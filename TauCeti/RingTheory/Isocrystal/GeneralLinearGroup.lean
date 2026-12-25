/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Isocrystal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Semilinear

/-!
# Isocrystals over the Witt vectors and twisted conjugacy classes of matrices

Let `k` be a perfect ring of characteristic `p`, `K(p, k)` the fraction ring of its Witt vectors
and `φ(p, k)` the Frobenius of `K(p, k)`. An invertible `n × n` matrix `b` over `K(p, k)` defines
the isocrystal `TauCeti.WittVector.MatrixIsocrystal p k b`, the space `K(p, k)^n` with Frobenius
`x ↦ b φ(x)`. The matrices `b` and `c` define isomorphic isocrystals exactly when they are
`φ`-conjugate, that is `c = g b φ(g)⁻¹` for some invertible `g`. If moreover `k` is a domain, so
that `K(p, k)` is a field, then every finite-dimensional isocrystal of dimension `n` arises in this
way. So over a perfect domain the isomorphism classes of finite-dimensional isocrystals of dimension
`n` correspond to the `φ`-twisted conjugacy classes of `GL_n(K(p, k))`, here
`MonoidHom.TwistedConjClasses (Matrix.GeneralLinearGroup.map φ(p, k))`. When `k` is an algebraically
closed field, the set of these classes is Kottwitz's set `B(GL_n)`.

## Main definitions

* `WittVector.Isocrystal.frobeniusMatrix`: the invertible matrix of the Frobenius of an isocrystal
  in a basis.
* `TauCeti.WittVector.MatrixIsocrystal p k b`: the isocrystal on `ι → K(p, k)` with Frobenius
  `x ↦ b φ(x)`. It is a type synonym, so that isocrystals defined by different matrices can be
  compared.

## Main results

* `WittVector.Isocrystal.nonempty_equiv_iff_mk_frobeniusMatrix_eq`: isocrystals with finite bases
  indexed by the same type are isomorphic exactly when the matrices of their Frobenii are
  `φ`-conjugate.
* `WittVector.Isocrystal.mk_frobeniusMatrix_eq_mk`: the `φ`-conjugacy class of the matrix of the
  Frobenius does not depend on the basis.
* `TauCeti.WittVector.nonempty_matrixIsocrystal_equiv_matrixIsocrystal_iff`: `b` and `c` define
  isomorphic isocrystals exactly when they are `φ`-conjugate.
* `TauCeti.WittVector.existsUnique_twistedConjClasses_forall_nonempty_equiv_iff`: over a perfect
  domain, the matrices defining a given finite-dimensional isocrystal of dimension `n` form exactly
  one `φ`-conjugacy class.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220.
-/

public section

noncomputable section

open Module MonoidHom WittVector
open scoped Isocrystal MatrixGroups

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace WittVector.Isocrystal

variable {p k} [CharP k p] [PerfectRing k p] {V : Type*} [AddCommGroup V] [Isocrystal p k V]

/-- The invertible matrix of the Frobenius of an isocrystal in the basis `e`: its `i`-th column
holds the coordinates of `Φ (e i)`. -/
def frobeniusMatrix (e : Basis ι K(p, k) V) : GL ι K(p, k) :=
  Φ(p, k).toMatrixGLₛₗ e

/-- The matrix of the Frobenius is the matrix of `Φ(p, k)` as a semilinear automorphism. -/
theorem frobeniusMatrix_eq_toMatrixGLₛₗ (e : Basis ι K(p, k) V) :
    frobeniusMatrix e = Φ(p, k).toMatrixGLₛₗ e :=
  (rfl)

@[simp]
theorem coe_frobeniusMatrix (e : Basis ι K(p, k) V) :
    (frobeniusMatrix e : Matrix ι ι K(p, k)) = e.toMatrix (Φ(p, k) ∘ e) :=
  LinearEquiv.coe_toMatrixGLₛₗ _ e

open Matrix in
/-- The Frobenius of an isocrystal acts on the coordinates in the basis `e` by applying `φ` and
then multiplying by its matrix. -/
theorem frobeniusMatrix_mulVec_repr (e : Basis ι K(p, k) V) (x : V) :
    (frobeniusMatrix e : Matrix ι ι K(p, k)) *ᵥ (φ(p, k) ∘ e.repr x) = e.repr (Φ(p, k) x) :=
  LinearEquiv.toMatrixGLₛₗ_mulVec_repr _ e x

/-- The `φ`-conjugacy class of the matrix of the Frobenius does not depend on the basis. -/
theorem mk_frobeniusMatrix_eq_mk (e e' : Basis ι K(p, k) V) :
    TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map φ(p, k)) (frobeniusMatrix e) =
      TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map φ(p, k)) (frobeniusMatrix e') :=
  LinearEquiv.mk_toMatrixGLₛₗ_eq_mk _ e e'

/-- Two isocrystals with finite bases indexed by the same type are isomorphic exactly when the
matrices of their Frobenii in these bases are `φ`-conjugate. -/
theorem nonempty_equiv_iff_mk_frobeniusMatrix_eq {W : Type*} [AddCommGroup W]
    [Isocrystal p k W] (e : Basis ι K(p, k) V) (f : Basis ι K(p, k) W) :
    Nonempty (V ≃ᶠⁱ[p, k] W) ↔
      TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map φ(p, k)) (frobeniusMatrix e) =
        TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map φ(p, k)) (frobeniusMatrix f) :=
  -- Mathlib's inverse-pair instances for `φ(p, k)` are stated for the coercion of
  -- `FractionRing.frobenius p k`, which is `φ(p, k)` only by unfolding. So `rw` with the general
  -- criterion fails, and it is applied as a term.
  Iff.trans ⟨fun ⟨g⟩ ↦ ⟨g.toLinearEquiv, fun x ↦ (g.frob_equivariant x).symm⟩,
    fun ⟨g, hg⟩ ↦ ⟨⟨g, fun x ↦ (hg x).symm⟩⟩⟩
    (LinearEquiv.exists_forall_apply_eq_iff_mk_toMatrixGLₛₗ_eq e f)

end WittVector.Isocrystal

namespace TauCeti.WittVector

/-- The type synonym of `ι → K(p, k)` carrying the isocrystal structure with Frobenius
`x ↦ b φ(x)`, for an invertible matrix `b` over `K(p, k)`. -/
def MatrixIsocrystal (_b : GL ι K(p, k)) : Type _ :=
  ι → K(p, k)
deriving AddCommGroup, Module K(p, k)

namespace MatrixIsocrystal

variable {p k} (b : GL ι K(p, k))

/-- The coordinates of a vector of the isocrystal defined by a matrix. -/
def equivFun : MatrixIsocrystal p k b ≃ₗ[K(p, k)] (ι → K(p, k)) :=
  .refl _ _

/-- The standard basis of the isocrystal defined by a matrix. -/
def basisFun : Basis ι K(p, k) (MatrixIsocrystal p k b) :=
  .ofEquivFun (equivFun b)

@[simp]
theorem basisFun_equivFun : (basisFun b).equivFun = equivFun b :=
  Basis.equivFun_ofEquivFun _

/-- The coordinates in the standard basis are given by `equivFun`. -/
@[simp]
theorem basisFun_repr (x : MatrixIsocrystal p k b) (i : ι) :
    (basisFun b).repr x i = equivFun b x i :=
  Basis.ofEquivFun_repr_apply _ _ _

@[simp]
theorem equivFun_basisFun (j : ι) : equivFun b (basisFun b j) = Pi.single j 1 := by
  rw [basisFun, Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]

instance : Module.Finite K(p, k) (MatrixIsocrystal p k b) :=
  .of_basis (basisFun b)

instance : Module.Free K(p, k) (MatrixIsocrystal p k b) :=
  .of_basis (basisFun b)

/-- The isocrystal defined by an `n × n` matrix has dimension `n`. -/
@[simp]
theorem finrank_eq_card [Nontrivial k] :
    finrank K(p, k) (MatrixIsocrystal p k b) = Fintype.card ι :=
  finrank_eq_card_basis (basisFun b)

variable [CharP k p] [PerfectRing k p]

/-- The isocrystal structure on `ι → K(p, k)` with Frobenius `x ↦ b φ(x)`. -/
instance : Isocrystal p k (MatrixIsocrystal p k b) where
  frob := ((equivFun b).trans (Matrix.GeneralLinearGroup.mulVecSemilinearEquiv φ(p, k) b)).trans
    (equivFun b).symm

open Matrix in
/-- The Frobenius of the isocrystal defined by `b` is `x ↦ b φ(x)` in coordinates. -/
@[simp]
theorem equivFun_frobenius (x : MatrixIsocrystal p k b) :
    equivFun b (Φ(p, k) x) = (b : Matrix ι ι K(p, k)) *ᵥ (φ(p, k) ∘ equivFun b x) :=
  ((equivFun b).apply_symm_apply _).trans
    (Matrix.GeneralLinearGroup.mulVecSemilinearEquiv_apply φ(p, k) b (equivFun b x))

/-- The matrix of the Frobenius of the isocrystal defined by `b` in the standard basis is `b`. -/
@[simp]
theorem frobeniusMatrix_basisFun : Isocrystal.frobeniusMatrix (basisFun b) = b := by
  ext i j
  rw [Isocrystal.coe_frobeniusMatrix, Basis.toMatrix_apply, Function.comp_apply,
    basisFun_repr, equivFun_frobenius, equivFun_basisFun, ← Matrix.mulVecSemilinear_apply,
    Matrix.mulVecSemilinear_single_one, Matrix.col_apply]

end MatrixIsocrystal

section Classification

variable {p k} [CharP k p] [PerfectRing k p] {V : Type*} [AddCommGroup V] [Isocrystal p k V]

/-- The isocrystal defined by a matrix `b` is isomorphic to an isocrystal `V` with a basis `e`
exactly when `b` is `φ`-conjugate to the matrix of the Frobenius of `V` in `e`. -/
theorem nonempty_matrixIsocrystal_equiv_iff_mk_eq (b : GL ι K(p, k)) (e : Basis ι K(p, k) V) :
    Nonempty (MatrixIsocrystal p k b ≃ᶠⁱ[p, k] V) ↔
      TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map φ(p, k)) b =
        TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map φ(p, k))
          (Isocrystal.frobeniusMatrix e) := by
  rw [Isocrystal.nonempty_equiv_iff_mk_frobeniusMatrix_eq (MatrixIsocrystal.basisFun b) e,
    MatrixIsocrystal.frobeniusMatrix_basisFun]

/-- Two matrices define isomorphic isocrystals exactly when they are `φ`-conjugate. -/
@[simp]
theorem nonempty_matrixIsocrystal_equiv_matrixIsocrystal_iff {b c : GL ι K(p, k)} :
    Nonempty (MatrixIsocrystal p k b ≃ᶠⁱ[p, k] MatrixIsocrystal p k c) ↔
      TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map φ(p, k)) b =
        TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map φ(p, k)) c := by
  rw [nonempty_matrixIsocrystal_equiv_iff_mk_eq b (MatrixIsocrystal.basisFun c),
    MatrixIsocrystal.frobeniusMatrix_basisFun]

/-- **Isocrystals and `σ`-conjugacy classes.** Every finite-dimensional isocrystal of dimension `n`
over the fraction field of the Witt vectors of a perfect domain determines exactly one
`φ`-conjugacy class in `GL_n(K(p, k))`: the matrices `b` for which `K(p, k)^n` with Frobenius
`x ↦ b φ(x)` is isomorphic to it. -/
theorem existsUnique_twistedConjClasses_forall_nonempty_equiv_iff [IsDomain k]
    [Module.Finite K(p, k) V] (hV : finrank K(p, k) V = Fintype.card ι) :
    ∃! c : (Matrix.GeneralLinearGroup.map (n := ι) φ(p, k)).TwistedConjClasses,
      ∀ b : GL ι K(p, k), Nonempty (MatrixIsocrystal p k b ≃ᶠⁱ[p, k] V) ↔
        TwistedConjClasses.mk _ b = c := by
  let e : Basis ι K(p, k) V := (finBasisOfFinrankEq _ _ hV).reindex (Fintype.equivFin ι).symm
  refine ⟨_, fun b ↦ nonempty_matrixIsocrystal_equiv_iff_mk_eq b e, fun c hc ↦ ?_⟩
  obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ c
  exact (nonempty_matrixIsocrystal_equiv_iff_mk_eq b e).1 ((hc b).2 rfl)

end Classification

end TauCeti.WittVector
