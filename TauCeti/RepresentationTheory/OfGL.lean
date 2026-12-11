/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Equiv
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# The representation of a homomorphism into `GL_n(A)`

A homomorphism `ρ : Γ →* GL_n(A)`, where `GL_n(A) = Matrix.GeneralLinearGroup n A`, defines the
linear representation `Representation.ofGL ρ` of `Γ` on `n → A`, in which `g` acts by the matrix
`ρ g`.

## Main definitions

* `Representation.ofGL ρ`: the linear representation on `n → A` of a homomorphism
  `ρ : Γ →* GL_n(A)`.
* `Representation.ofGL_toHomUnits`: for a group, the representation of a homomorphism into
  matrices, made invertible by `MonoidHom.toHomUnits`, is the homomorphism read through
  `Matrix.toLinAlgEquiv'`.
* `Representation.ofGL_mapEquiv_toMatrix_asGroupHom`: converting an action on `n → A` to
  invertible matrices and back recovers the action.
* `Representation.coeHom_comp_toLin_eq_ofGL`: viewing `r : Γ →* GL_n(R)` as a representation via
  `Matrix.GeneralLinearGroup.toLin` agrees with `Representation.ofGL r`.
* `Representation.isIntertwiningMap_ofGL_comp_mulVecLin_iff`: a matrix `T` induces an
  intertwining map between `(ofGL ρ).comp f` and `(ofGL σ).comp k` if and only if
  `T * ρ (f g) = σ (k g) * T` for every `g`.
* `TauCeti.leftMulRepresentation u`: the representation on `∏_x M_n(A)` by left multiplication by
  `(u_x(g))_x`, for a family of homomorphisms `u_x : Γ →* GL_n(A)`.
* `Representation.Equiv.exists_conj_ofGL`: an equivalence between `Representation.ofGL ρ₀` and
  `Representation.ofGL ρ₁` yields a conjugating matrix `Q : GL n A`.
* `TauCeti.adRepresentation ρ`: the adjoint representation `g ↦ (X ↦ ρ(g) X ρ(g)⁻¹)` of a
  homomorphism `ρ : Γ →* GL_n(A)` on `n × n` matrices, which preserves traces
  (`TauCeti.trace_adRepresentation`).
* `TauCeti.adZeroSubrepresentation ρ` and `TauCeti.adZeroRepresentation ρ`: the trace-zero
  matrices, the subspace underlying `LieAlgebra.SpecialLinear.sl n A`, as a subrepresentation of
  the adjoint representation, and the representation `ad⁰ ρ` of `G` on them.
-/

public section

noncomputable section

open Matrix

namespace Representation

variable {Γ A : Type*} [Monoid Γ] [CommSemiring A] {n : Type*} [Fintype n] [DecidableEq n]

/-- The linear representation on `n → A` of a homomorphism `Γ →* GL_n(A)`, by matrix
multiplication. -/
def ofGL (ρ : Γ →* GL n A) : Representation A Γ (n → A) :=
  (Matrix.toLinAlgEquiv'.toMonoidHom.comp (Units.coeHom (Matrix n n A))).comp ρ

@[simp]
theorem ofGL_apply (ρ : Γ →* GL n A) (g : Γ) : ofGL ρ g = Matrix.toLin' (ρ g : Matrix n n A) :=
  (rfl)

/-- For a group `G`, the representation of a homomorphism `f : G →* Matrix n n A`, whose values
are invertible, is `f` read through `Matrix.toLinAlgEquiv'`. -/
theorem ofGL_toHomUnits {G : Type*} [Group G] (f : G →* Matrix n n A) :
    ofGL f.toHomUnits = Matrix.toLinAlgEquiv'.toMonoidHom.comp f :=
  MonoidHom.ext fun _ ↦ (rfl)

/-- Passing a representation on a finite function space to invertible matrices and back recovers
its original action. The inverse of the matrix-to-linear units equivalence is written in simp
normal form. -/
@[simp]
theorem ofGL_mapEquiv_toMatrix_asGroupHom {G : Type*} [Group G]
    (ρ : Representation A G (n → A)) :
    ofGL ((Units.mapEquiv (LinearMap.toMatrixAlgEquiv' (R := A) (n := n)).toMulEquiv : _ →* _).comp
      ρ.asGroupHom) = ρ := by
  apply MonoidHom.ext
  intro g
  exact congrArg Units.val
    ((Units.mapEquiv (Matrix.toLinAlgEquiv' (R := A) (n := n)).toMulEquiv).apply_symm_apply
      (ρ.asGroupHom g))

/-- Viewing a homomorphism `r : Γ →* GL_n(R)` as a linear representation via
`Matrix.GeneralLinearGroup.toLin` agrees with `Representation.ofGL r`. -/
theorem coeHom_comp_toLin_eq_ofGL {R : Type*} [CommRing R] (r : Γ →* GL n R) :
    ((Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp r) :
      Representation R Γ (n → R)) = ofGL r := by
  ext g v i
  simp [Matrix.toLin'_apply']

/-- A matrix `T` defines an intertwining map between `(ofGL ρ).comp f` and `(ofGL σ).comp k` if
and only if `T * ρ (f g) = σ (k g) * T` for every `g`. -/
theorem isIntertwiningMap_ofGL_comp_mulVecLin_iff {G H K m : Type*} [Monoid G] [Monoid H]
    [Monoid K] [Fintype m] [DecidableEq m]
    (ρ : H →* GL n A) (σ : K →* GL m A) (f : G →* H) (k : G →* K) (T : Matrix m n A) :
    IsIntertwiningMap ((ofGL ρ).comp f) ((ofGL σ).comp k) T.mulVecLin ↔
      ∀ g : G, T * (ρ (f g) : Matrix n n A) = (σ (k g) : Matrix m m A) * T := by
  constructor
  · intro h g
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun v ↦ ?_
    simpa [ofGL_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using h.isIntertwining g v
  · intro h
    refine ⟨fun g v ↦ ?_⟩
    simpa [ofGL_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using congrArg (· *ᵥ v) (h g)

/-- An equivalence between two `Representation.ofGL` representations over a commutative ring yields
a conjugating matrix `Q : GL n R` with `ρ₀ g = Q * ρ₁ g * Q⁻¹` for all `g`. -/
theorem Equiv.exists_conj_ofGL {R : Type*} [CommRing R] {ρ₀ ρ₁ : Γ →* GL n R}
    (e : Representation.Equiv (ofGL ρ₀) (ofGL ρ₁)) :
    ∃ Q : GL n R, ∀ g : Γ, ρ₀ g = Q * ρ₁ g * Q⁻¹ := by
  let Q : GL n R := Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv.symm)
  refine ⟨Q, fun g ↦ Matrix.GeneralLinearGroup.toLin.injective
    (Units.ext (LinearMap.ext fun v ↦ ?_))⟩
  have hQ : Matrix.GeneralLinearGroup.toLin Q =
      LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv.symm :=
    Matrix.GeneralLinearGroup.toLin.apply_symm_apply _
  have hQ_inv : Matrix.GeneralLinearGroup.toLin Q⁻¹ =
      LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv := by
    have h1 : Matrix.GeneralLinearGroup.toLin Q *
        LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv = 1 := by
      rw [hQ]
      ext v
      exact congrFun (e.left_inv (Pi.single v 1)) _
    rw [map_inv]
    exact (eq_inv_of_mul_eq_one_right h1).symm
  have hinter : e (Matrix.toLin' (ρ₀ g : Matrix n n R) v) =
      Matrix.toLin' (ρ₁ g : Matrix n n R) (e v) :=
    Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
  rw [map_mul, map_mul, hQ, hQ_inv, Units.val_mul, Units.val_mul,
    mul_apply_eq_comp, mul_apply_eq_comp]
  exact (e.toLinearEquiv.symm_apply_apply _).symm.trans (congrArg e.toLinearEquiv.symm hinter)

end Representation

namespace TauCeti

section LeftMulRepresentation

variable {G X A n : Type*} [Monoid G] [CommSemiring A] [Fintype n] [DecidableEq n]

/-- The representation of `G` on `∏_x M_n(A)` by left multiplication by `(u_x(g))_x`, for a
family of homomorphisms `u_x : G →* GL_n(A)`. -/
def leftMulRepresentation (u : X → G →* GL n A) : Representation A G (X → Matrix n n A) :=
  (Algebra.lmul A (X → Matrix n n A)).toMonoidHom.comp
    (MonoidHom.pi fun x ↦ (Units.coeHom (Matrix n n A)).comp (u x))

/-- `g` acts on `∏_x M_n(A)` by `v ↦ (u_x(g) v_x)_x`. -/
@[simp]
theorem leftMulRepresentation_apply (u : X → G →* GL n A) (g : G) (v : X → Matrix n n A)
    (x : X) : leftMulRepresentation u g v x = (u x g : Matrix n n A) * v x :=
  (rfl)

end LeftMulRepresentation

section LeftMulRepresentationRing

variable {G X A n : Type*} [Monoid G] [CommRing A] [Fintype n] [DecidableEq n]

/-- The family `g ↦ (u_x(g) - 1)_x` is a cocycle for left multiplication by `(u_x(g))_x`. -/
theorem sub_one_mul_eq_add_leftMulRepresentation (u : X → G →* GL n A) (g h : G) :
    (fun x ↦ (u x (g * h) : Matrix n n A) - 1) =
      (fun x ↦ (u x g : Matrix n n A) - 1) +
        leftMulRepresentation u g (fun x ↦ (u x h : Matrix n n A) - 1) := by
  funext x
  simp [mul_sub]

end LeftMulRepresentationRing

section adRepresentation

variable {A G G' n : Type*} [CommRing A] [Monoid G] [Monoid G'] [Fintype n] [DecidableEq n]

/-- The adjoint representation of `G` on `n × n` matrices attached to `ρ : G →* GL n A`: the
element `g` acts by `X ↦ ρ(g) X ρ(g)⁻¹`. -/
def adRepresentation (ρ : G →* GL n A) : Representation A G (Matrix n n A) :=
  (AlgEquiv.toLinearMapHom A (Matrix n n A)).comp (GeneralLinearGroup.innerAut.comp ρ)

@[simp]
theorem adRepresentation_apply (ρ : G →* GL n A) (g : G) (X : Matrix n n A) :
    adRepresentation ρ g X = (ρ g : Matrix n n A) * X * ((ρ g)⁻¹ : GL n A) :=
  GeneralLinearGroup.innerAut_apply (ρ g) X

theorem adRepresentation_comp (ρ : G →* GL n A) (f : G' →* G) :
    adRepresentation (ρ.comp f) = (adRepresentation ρ).comp f :=
  (rfl)

theorem trace_adRepresentation (ρ : G →* GL n A) (g : G) (X : Matrix n n A) :
    trace (adRepresentation ρ g X) = trace X := by
  rw [adRepresentation_apply, trace_mul_cycle, Units.inv_mul, one_mul]

/-- The trace-zero matrices form a subrepresentation of the adjoint representation, since
conjugation preserves traces. -/
def adZeroSubrepresentation (ρ : G →* GL n A) : Subrepresentation (adRepresentation ρ) where
  toSubmodule := LinearMap.ker (traceLinearMap n A A)
  apply_mem_toSubmodule g X hX := by
    rw [LinearMap.mem_ker, traceLinearMap_apply] at hX ⊢
    rwa [trace_adRepresentation]

@[simp]
theorem mem_adZeroSubrepresentation_iff (ρ : G →* GL n A) {X : Matrix n n A} :
    X ∈ adZeroSubrepresentation ρ ↔ trace X = 0 :=
  LinearMap.mem_ker

/-- The trace-zero adjoint representation `ad⁰ ρ` of `G` attached to `ρ : G →* GL n A`: the
element `g` acts on trace-zero `n × n` matrices by `X ↦ ρ(g) X ρ(g)⁻¹`. -/
def adZeroRepresentation (ρ : G →* GL n A) :
    Representation A G (LinearMap.ker (traceLinearMap n A A)) :=
  (adZeroSubrepresentation ρ).toRepresentation

@[simp]
theorem coe_adZeroRepresentation_apply (ρ : G →* GL n A) (g : G)
    (X : LinearMap.ker (traceLinearMap n A A)) :
    (adZeroRepresentation ρ g X : Matrix n n A) = adRepresentation ρ g X :=
  (rfl)

theorem adZeroRepresentation_comp (ρ : G →* GL n A) (f : G' →* G) :
    adZeroRepresentation (ρ.comp f) = (adZeroRepresentation ρ).comp f :=
  (rfl)

end adRepresentation

end TauCeti
