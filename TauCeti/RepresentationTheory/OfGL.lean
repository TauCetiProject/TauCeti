/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# The representation of a homomorphism into `GL_n(A)`

A homomorphism `ρ : Γ →* GL_n(A)`, where `GL_n(A) = Matrix.GeneralLinearGroup n A`, defines the
linear representation `Representation.ofGL ρ` of `Γ` on `n → A`, in which `g` acts by the matrix
`ρ g`.

## Main definitions

* `Representation.ofGL ρ`: the linear representation on `n → A` of a homomorphism
  `ρ : Γ →* GL_n(A)`.
* `Representation.ofGL_mapEquiv_toMatrix_asGroupHom`: converting an action on `n → A` to
  invertible matrices and back recovers the action.
* `Representation.equivOfGLReindex`: reindexing a matrix representation along `m ≃ n` yields an
  equivalent representation.
* `Representation.nonempty_equiv_ofGL_iff_conjugacyClass_eq`: two `GL_n(A)`-representations are
  equivalent if and only if they have the same conjugacy class.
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

/-- Reindexing a matrix representation along an equivalence of finite index sets `e : m ≃ n` yields
an equivalent representation. -/
def equivOfGLReindex {m : Type*} [Fintype m] [DecidableEq m] (e : m ≃ n) (ρ : Γ →* GL m A) :
    (ofGL ((Units.mapEquiv (Matrix.reindexAlgEquiv A A e).toMulEquiv).toMonoidHom.comp ρ)).Equiv
      (ofGL ρ) :=
  Equiv.mk (LinearEquiv.funCongrLeft A A e) fun γ ↦ LinearMap.ext fun u ↦ funext fun i ↦ by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply]
    -- Unfold `funCongrLeft` on both sides to expose the matrix-vector entries at `e i` and `i`.
    change (ofGL _ γ u) (e i) = (ofGL ρ γ (u ∘ e)) i
    rw [ofGL_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      ofGL_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.reindex_apply]

@[simp]
theorem equivOfGLReindex_apply {m : Type*} [Fintype m] [DecidableEq m] (e : m ≃ n)
    (ρ : Γ →* GL m A) (u : n → A) (i : m) :
    equivOfGLReindex e ρ u i = u (e i) :=
  (rfl)

/-- Two homomorphisms into `GL n A` yield equivalent representations `ofGL` if and only if they
have the same conjugacy class in `GL n A`. -/
theorem nonempty_equiv_ofGL_iff_conjugacyClass_eq {ρ σ : Γ →* GL n A} :
    Nonempty ((ofGL ρ).Equiv (ofGL σ)) ↔ ρ.conjugacyClass = σ.conjugacyClass := by
  let eLin : Matrix n n A ≃ₐ[A] Module.End A (n → A) := Matrix.toLinAlgEquiv'
  let eGL : GL n A ≃* (Module.End A (n → A))ˣ := Units.mapEquiv eLin.toMulEquiv
  constructor
  · rintro ⟨f⟩
    let u : (Module.End A (n → A))ˣ := LinearMap.GeneralLinearGroup.ofLinearEquiv f.toLinearEquiv
    refine MonoidHom.conjugacyClass_eq_iff.mpr ⟨(eGL.symm u)⁻¹, ?_⟩
    refine DFunLike.ext _ _ fun g ↦ ?_
    have hmul : eGL (ρ g) = u⁻¹ * eGL (σ g) * u := by
      apply Units.ext
      apply LinearMap.ext
      intro v
      have hfv : f (ofGL ρ g v) = ofGL σ g (f v) := f.toIntertwiningMap.isIntertwining _ _ g v
      have hu : ∀ w, (u : Module.End A (n → A)) w = f w := fun _ ↦ rfl
      have hinv : ∀ w, ((u⁻¹ : (Module.End A (n → A))ˣ) : Module.End A (n → A)) w = f.symm w :=
        fun _ ↦ rfl
      simp only [Units.val_mul, mul_apply_eq_comp]
      rw [hu, hinv]
      exact (f.symm_apply_apply (ofGL ρ g v)).symm.trans (congrArg f.symm hfv)
    have hconj := congrArg eGL.symm hmul
    rw [map_mul, map_mul, eGL.symm_apply_apply, eGL.symm_apply_apply, map_inv] at hconj
    simpa [MulAut.conj_apply] using hconj
  · intro h
    obtain ⟨k, hk⟩ := MonoidHom.conjugacyClass_eq_iff.mp h
    refine ⟨Equiv.mk (LinearMap.GeneralLinearGroup.toLinearEquiv (eGL k)).symm fun g ↦ ?_⟩
    refine LinearMap.ext fun v ↦ ?_
    have hg : ρ g = k * σ g * k⁻¹ := DFunLike.congr_fun hk g
    have hmul : eGL (ρ g) = eGL k * eGL (σ g) * (eGL k)⁻¹ := by
      rw [hg, map_mul, map_mul, map_inv]
    have h1 := congrArg
      (fun T : (Module.End A (n → A))ˣ ↦
        (((eGL k)⁻¹ * T : (Module.End A (n → A))ˣ) : Module.End A (n → A)) v) hmul
    simp only [← mul_assoc, inv_mul_cancel, one_mul, Units.val_mul, mul_apply_eq_comp] at h1
    exact h1

end Representation
