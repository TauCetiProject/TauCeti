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
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
public import TauCeti.RepresentationTheory.Intertwining.Conj
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# The representation of a homomorphism into `GL_n(A)`

A homomorphism `ρ : Γ →* GL_n(A)`, where `GL_n(A) = Matrix.GeneralLinearGroup n A`, defines the
linear representation `Representation.ofGL ρ` of `Γ` on `n → A`, in which `g` acts by the matrix
`ρ g`.

## Main definitions

* `Representation.ofGL ρ`: the linear representation on `n → A` of a homomorphism
  `ρ : Γ →* GL_n(A)`.
* `Matrix.GeneralLinearGroup.ofGLIntertwiner`: an invertible intertwining matrix gives an
  equivalence of the two linear representations.
* `Representation.ofGL_toHomUnits`: for a group, the representation of a homomorphism into
  matrices, made invertible by `MonoidHom.toHomUnits`, is the homomorphism read through
  `Matrix.toLinAlgEquiv'`.
* `Representation.ofGL_mapEquiv_toMatrix_asGroupHom`: converting an action on `n → A` to
  invertible matrices and back recovers the action.
* `Representation.exists_equiv_ofGL`: a representation of a group on a module with a finite basis is
  equivalent to `Representation.ofGL ρ'` for some `ρ'`.
* `Representation.coeHom_comp_toLin_eq_ofGL`: viewing `r : Γ →* GL_n(R)` as a representation via
  `Matrix.GeneralLinearGroup.toLin` agrees with `Representation.ofGL r`.
* `Representation.asAlgebraHom_ofGL`: the monoid algebra acts through `Representation.ofGL ρ` by
  the matrices of the lift of `ρ` to `A[Γ] → M_n(A)`.
* `Representation.isIntertwiningMap_ofGL_comp_mulVecLin_iff`: a matrix `T` induces an
  intertwining map between `(ofGL ρ).comp f` and `(ofGL σ).comp k` if and only if
  `T * ρ (f g) = σ (k g) * T` for every `g`.
* `TauCeti.leftMulRepresentation u`: the representation on `∏_x M_n(A)` by left multiplication by
  `(u_x(g))_x`, for a family of homomorphisms `u_x : Γ →* GL_n(A)`.
* `Representation.ofGL_comp`: `Representation.ofGL` commutes with precomposition.
* `MonoidHom.ker_ofGL` and `Representation.injective_ofGL_iff`: `Representation.ofGL ρ` has
  the same kernel as `ρ`, and is faithful exactly when `ρ` is.
* `Representation.nonempty_equiv_iff_exists_matrix`: in bases, an equivalence of representations is
  an invertible matrix which intertwines their matrices.
* `Representation.Equiv.exists_mulVec_eq`: an equivalence between `Representation.ofGL ρ₀` and
  `Representation.ofGL ρ₁` is `v ↦ P v` for a matrix `P : GL n A` that conjugates `ρ₀` to `ρ₁`.
* `Representation.Equiv.exists_conj_ofGL`: over a commutative semiring, an equivalence between
  `Representation.ofGL ρ₀` and `Representation.ofGL ρ₁` yields a conjugating matrix `Q : GL n A`.
* `TauCeti.adRepresentation ρ`: the adjoint representation `g ↦ (X ↦ ρ(g) X ρ(g)⁻¹)` of a
  homomorphism `ρ : Γ →* GL_n(A)` on `n × n` matrices, which preserves traces
  (`TauCeti.trace_adRepresentation`). A matrix is fixed by `g` exactly when it commutes with
  `ρ(g)` (`TauCeti.adRepresentation_apply_eq_self_iff`), and elements mapped into the centre of
  `GL_n(A)` act trivially (`TauCeti.adRepresentation_eq_one_of_mem_center`,
  `TauCeti.adZeroRepresentation_eq_one_of_mem_center`).
* `TauCeti.adZeroSubrepresentation ρ` and `TauCeti.adZeroRepresentation ρ`: the trace-zero
  matrices, the subspace underlying `LieAlgebra.SpecialLinear.sl n A`, as a subrepresentation of
  the adjoint representation, and the representation `ad⁰ ρ` of `G` on them, with the inclusion
  `TauCeti.adZeroSubtype ρ : ad⁰ ρ → ad ρ` as an intertwining map.
* `TauCeti.range_adZeroRepresentation_sub_one_ne_top`: over a field and in rank at least two, the
  endomorphism `Ad(ρ g) - 1` of the trace-zero matrices is never surjective.
* `TauCeti.adZeroConjMap f Q`: for a ring homomorphism `f : A →+* B` and `Q ∈ GL_n(B)`, the
  `f`-semilinear map `X ↦ Q f(X) Q⁻¹` on trace-zero matrices. It intertwines `ad⁰ ρ` with `ad⁰` of
  `g ↦ Q f(ρ g) Q⁻¹` (`TauCeti.adZeroRepresentation_conj_map_adZeroConjMap`) and is injective when
  `f` is (`TauCeti.adZeroConjMap_injective`).
* `TauCeti.adZeroConjEquiv ρ Q`: for `Q ∈ GL_n(A)`, the equivalence `X ↦ Q X Q⁻¹` from `ad⁰ ρ` to
  `ad⁰` of `g ↦ Q (ρ g) Q⁻¹`; as a map it is `TauCeti.adZeroConjMap (RingHom.id A) Q`.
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

/-- Precomposing with a homomorphism `f` commutes with `Representation.ofGL`. -/
theorem ofGL_comp {Γ' : Type*} [Monoid Γ'] (ρ : Γ →* GL n A) (f : Γ' →* Γ) :
    ofGL (ρ.comp f) = (ofGL ρ).comp f :=
  -- both sides send `g` to `Matrix.toLin' (ρ (f g))`
  MonoidHom.ext fun _ ↦ (rfl)

/-- The representation `ofGL ρ` is faithful exactly when `ρ` is injective. -/
@[simp]
theorem injective_ofGL_iff {ρ : Γ →* GL n A} :
    Function.Injective (ofGL ρ) ↔ Function.Injective ρ :=
  (Matrix.toLinAlgEquiv'.injective.comp Units.coeHom_injective).of_comp_iff ρ

/-- The representation `ofGL ρ` of a group has the same kernel as `ρ`. -/
@[simp]
theorem _root_.MonoidHom.ker_ofGL {G : Type*} [Group G] (ρ : G →* GL n A) :
    (ofGL ρ).ker = ρ.ker :=
  MonoidHom.ker_comp_of_injective ρ _
    (Matrix.toLinAlgEquiv'.injective.comp Units.coeHom_injective)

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

/-- **The matrices of a representation.** A representation of a group on a free module with a finite
basis indexed by `n` is equivalent to the representation of a homomorphism into `GL_n(R)`. -/
theorem exists_equiv_ofGL {R G V : Type*} [CommSemiring R] [Group G] [AddCommMonoid V] [Module R V]
    (ρ : Representation R G V) (b : Module.Basis n R V) :
    ∃ ρ' : G →* GL n R, Nonempty (ρ.Equiv (ofGL ρ')) := by
  refine ⟨(Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp ρ.asGroupHom,
    ⟨.mk b.equivFun fun g ↦ LinearMap.ext fun v ↦ ?_⟩⟩
  -- The matrix of `ρ g` acts on the coordinates of `v`.
  simpa [LinearMap.toMatrixAlgEquiv, Representation.asGroupHom_apply] using
    (LinearMap.toMatrix_mulVec_repr b b (ρ g) v).symm

/-- Viewing a homomorphism `r : Γ →* GL_n(R)` as a linear representation via
`Matrix.GeneralLinearGroup.toLin` agrees with `Representation.ofGL r`. -/
theorem coeHom_comp_toLin_eq_ofGL {R : Type*} [CommRing R] (r : Γ →* GL n R) :
    ((Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp r) :
      Representation R Γ (n → R)) = ofGL r := by
  ext g v i
  simp [Matrix.toLin'_apply']

/-- The action of the monoid algebra `A[Γ]` through `ofGL ρ` is multiplication by the matrix
obtained by lifting `ρ` to `A[Γ] → M_n(A)`. -/
theorem asAlgebraHom_ofGL (ρ : Γ →* GL n A) (a : MonoidAlgebra A Γ) :
    (ofGL ρ).asAlgebraHom a =
      Matrix.toLin' (MonoidAlgebra.lift A (Matrix n n A) Γ ((Units.coeHom _).comp ρ) a) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => simp [ofGL_apply]
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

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

/-- In bases of `V` and `W`, an equivalence of representations is an invertible matrix `P` with
`P ρ(g) = σ(g) P` for the matrices of the representations. -/
theorem nonempty_equiv_iff_exists_matrix {K G V W ι : Type*} [CommSemiring K] [Monoid G]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (c : Module.Basis ι K W) (ρ : Representation K G V)
    (σ : Representation K G W) :
    Nonempty (ρ.Equiv σ) ↔ ∃ P : GL ι K, ∀ g,
      P.val * LinearMap.toMatrix b b (ρ g) = LinearMap.toMatrix c c (σ g) * P.val := by
  refine ⟨fun ⟨e⟩ ↦ ⟨e.toLinearEquiv.toMatrixGL b c, fun g ↦
    LinearEquiv.toMatrixGL_mul_toMatrix_of_comp_eq b c (e.isIntertwining' g)⟩, fun ⟨P, hP⟩ ↦ ?_⟩
  obtain ⟨e, rfl⟩ := (LinearEquiv.toMatrixGLEquiv b c).surjective P
  refine ⟨.mk e fun g ↦ (LinearMap.toMatrix b c).injective ?_⟩
  rw [LinearMap.toMatrix_comp b b c, LinearMap.toMatrix_comp b c c]
  simpa using hP g

/-- Every equivalence between two `Representation.ofGL` representations is `v ↦ P v` for a matrix
`P : GL n A` that conjugates the one homomorphism to the other. -/
theorem Equiv.exists_mulVec_eq {ρ₀ ρ₁ : Γ →* GL n A}
    (e : Representation.Equiv (ofGL ρ₀) (ofGL ρ₁)) :
    ∃ P : GL n A, (∀ g : Γ, ρ₁ g = P * ρ₀ g * P⁻¹) ∧ ∀ v, e v = (P : Matrix n n A) *ᵥ v := by
  let b := Pi.basisFun A n
  refine ⟨e.toLinearEquiv.toMatrixGL b b, fun g ↦ eq_mul_inv_iff_mul_eq.2 <| Units.ext ?_,
    fun v ↦ ?_⟩
  · have h := LinearEquiv.toMatrixGL_mul_toMatrix_of_comp_eq b b (e := e.toLinearEquiv)
      (e.isIntertwining' g)
    simpa [b, ofGL_apply, LinearMap.toMatrix_eq_toMatrix'] using h.symm
  · rw [LinearEquiv.coe_toMatrixGL, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_mulVec]
    simp

/-- An equivalence between two `Representation.ofGL` representations over a commutative semiring
yields a conjugating matrix `Q : GL n A` with `ρ₀ g = Q * ρ₁ g * Q⁻¹` for all `g`. -/
theorem Equiv.exists_conj_ofGL {ρ₀ ρ₁ : Γ →* GL n A}
    (e : Representation.Equiv (ofGL ρ₀) (ofGL ρ₁)) :
    ∃ Q : GL n A, ∀ g : Γ, ρ₀ g = Q * ρ₁ g * Q⁻¹ :=
  e.symm.exists_mulVec_eq.imp fun _ h ↦ h.1

end Representation

namespace Matrix.GeneralLinearGroup

open Representation

variable {Γ A : Type*} [Monoid Γ] [CommSemiring A] {n : Type*} [Fintype n] [DecidableEq n]

variable {ρ σ : Γ →* GL n A} (a : GL n A) (h : ∀ g, a * ρ g = σ g * a)

/-- A single invertible matrix intertwining the actions gives an equivalence
of the corresponding linear representations. -/
def ofGLIntertwiner : Representation.Equiv (ofGL ρ) (ofGL σ) := by
  have ha : (TauCeti.matrixLinearEquiv a).toLinearMap = a.val.mulVecLin :=
    LinearMap.ext fun v ↦ TauCeti.matrixGeneralLinearEquiv_apply a v
  refine Representation.Equiv.mk (TauCeti.matrixLinearEquiv a) fun g ↦ ?_
  rw [ha, ofGL_apply, ofGL_apply, Matrix.toLin'_apply', Matrix.toLin'_apply',
    Matrix.mulVecLin_comp_mulVecLin_eq_iff]
  exact congrArg Units.val (h g)

@[simp]
theorem ofGLIntertwiner_apply (v : n → A) :
    a.ofGLIntertwiner h v = a.val *ᵥ v :=
  TauCeti.matrixGeneralLinearEquiv_apply a v

@[simp]
theorem ofGLIntertwiner_symm_apply (v : n → A) :
    (a.ofGLIntertwiner h).symm v = (a⁻¹).val *ᵥ v := by
  rw [← TauCeti.matrixGeneralLinearEquiv_apply a⁻¹ v, map_inv]
  rfl

@[simp]
theorem ofGLIntertwiner_toLinearMap :
    (a.ofGLIntertwiner h).toIntertwiningMap.toLinearMap = a.val.mulVecLin :=
  LinearMap.ext fun v ↦ a.ofGLIntertwiner_apply h v

end Matrix.GeneralLinearGroup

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

/-- Each `g` acts multiplicatively in the adjoint representation. -/
theorem adRepresentation_apply_mul (ρ : G →* GL n A) (g : G) (X Y : Matrix n n A) :
    adRepresentation ρ g (X * Y) = adRepresentation ρ g X * adRepresentation ρ g Y :=
  map_mul (GeneralLinearGroup.innerAut (ρ g)) X Y

theorem trace_adRepresentation (ρ : G →* GL n A) (g : G) (X : Matrix n n A) :
    trace (adRepresentation ρ g X) = trace X := by
  rw [adRepresentation_apply, trace_mul_cycle, Units.inv_mul, one_mul]

/-- A matrix is fixed by `g` in the adjoint representation exactly when it commutes with
`ρ g`. -/
theorem adRepresentation_apply_eq_self_iff (ρ : G →* GL n A) (g : G) (X : Matrix n n A) :
    adRepresentation ρ g X = X ↔ Commute (ρ g : Matrix n n A) X := by
  rw [adRepresentation_apply, Units.commute_iff_mul_inv_cancel]

/-- An element that `ρ` maps into the centre of `GL(n, A)` acts trivially on the adjoint
representation `ad ρ`. -/
theorem adRepresentation_eq_one_of_mem_center (ρ : G →* GL n A) {g : G}
    (hg : ρ g ∈ Subgroup.center (GL n A)) : adRepresentation ρ g = 1 := by
  ext X : 1
  rw [adRepresentation_apply, ← GeneralLinearGroup.innerAut_apply,
    (GeneralLinearGroup.innerAut_eq_one_iff (ρ g)).2 hg, AlgEquiv.one_apply,
    one_apply_eq_self]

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

/-- The inclusion `ad⁰ ρ → ad ρ` of the trace-zero matrices in all matrices, as an intertwining
map: the inclusion `Subrepresentation.subtype` of `TauCeti.adZeroSubrepresentation ρ`, whose
representation is `ad⁰ ρ`. -/
def adZeroSubtype (ρ : G →* GL n A) :
    (adZeroRepresentation ρ).IntertwiningMap (adRepresentation ρ) :=
  (adZeroSubrepresentation ρ).subtype

@[simp]
theorem adZeroSubtype_apply (ρ : G →* GL n A) (X : LinearMap.ker (traceLinearMap n A A)) :
    adZeroSubtype ρ X = X :=
  congrFun (adZeroSubrepresentation ρ).coe_subtype X

theorem adZeroSubtype_injective (ρ : G →* GL n A) : Function.Injective (adZeroSubtype ρ) :=
  (adZeroSubrepresentation ρ).subtype_injective

/-- A trace-zero matrix is fixed by `g` in `ad⁰ ρ` exactly when it commutes with `ρ g`. -/
theorem adZeroRepresentation_apply_eq_self_iff (ρ : G →* GL n A) (g : G)
    (X : LinearMap.ker (traceLinearMap n A A)) :
    adZeroRepresentation ρ g X = X ↔ Commute (ρ g : Matrix n n A) X := by
  rw [← Subtype.coe_inj, coe_adZeroRepresentation_apply, adRepresentation_apply_eq_self_iff]

/-- An element that `ρ` maps into the centre of `GL(n, A)` acts trivially on the trace-zero
adjoint representation `ad⁰ ρ`. -/
theorem adZeroRepresentation_eq_one_of_mem_center (ρ : G →* GL n A) {g : G}
    (hg : ρ g ∈ Subgroup.center (GL n A)) : adZeroRepresentation ρ g = 1 := by
  ext X : 1
  apply Subtype.ext
  rw [coe_adZeroRepresentation_apply, adRepresentation_eq_one_of_mem_center ρ hg,
    one_apply_eq_self, one_apply_eq_self]

/-- If a group `H` acts on `M` through an injective equivariant map `ψ` to `ad⁰ ρ`, then the kernel
of `ρ` acts trivially on `M`. -/
theorem smul_eq_self_of_mem_ker_of_adZeroRepresentation {H M : Type*} [Group H] [SMul H M]
    {ρ : H →* GL n A} {ψ : M → LinearMap.ker (traceLinearMap n A A)} (hinj : Function.Injective ψ)
    (hψ : ∀ (h : H) (m : M), ψ (h • m) = adZeroRepresentation ρ h (ψ m)) {h : H} (hh : h ∈ ρ.ker)
    (m : M) : h • m = m := by
  refine hinj ?_
  rw [hψ, adZeroRepresentation_eq_one_of_mem_center ρ
    (by rw [MonoidHom.mem_ker.1 hh]; exact one_mem _), one_apply_eq_self]

/-- **`Ad(g) - 1` is never surjective on `ad⁰` in rank at least two.** For every `ρ : G →* GL n k`
over a field `k`, with `n` nontrivial, and every `g`, the endomorphism `Ad(ρ g) - 1` of the
trace-zero `n × n` matrices is not surjective. In rank one the only trace-zero matrix is `0`, so
there the endomorphism is surjective. -/
theorem range_adZeroRepresentation_sub_one_ne_top {k : Type*} [Field k] [Nontrivial n]
    (ρ : G →* GL n k) (g : G) : LinearMap.range (adZeroRepresentation ρ g - 1) ≠ ⊤ := by
  intro h
  -- A surjective endomorphism is injective, so `g` fixes no nonzero trace-zero matrix.
  have hinj := LinearMap.injective_iff_surjective.2 (LinearMap.range_eq_top.1 h)
  have hfix (X : Matrix n n k) (hX : trace X = 0) (hc : Commute (ρ g : Matrix n n k) X) :
      X = 0 := by
    have h0 : (⟨X, by simpa using hX⟩ : LinearMap.ker (traceLinearMap n k k)) = 0 := by
      refine hinj ?_
      rw [map_zero, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
      exact (adZeroRepresentation_apply_eq_self_iff ρ g _).2 hc
    exact congrArg Subtype.val h0
  -- For `d` the cardinality of `n`, `d ρ(g) - tr ρ(g)` commutes with `ρ g` and has trace zero, so
  -- it vanishes. If `d = 0` in `k`, then `1` is a nonzero trace-zero matrix commuting with `ρ g`;
  -- otherwise `ρ g` is scalar and commutes with every matrix.
  have hd := hfix ((Fintype.card n : k) • (ρ g : Matrix n n k) - scalar n (trace (ρ g).val))
    (by simp) (((Commute.refl _).smul_right _).sub_right (scalar_commute _ (Commute.all _) _).symm)
  by_cases h0 : (Fintype.card n : k) = 0
  · exact one_ne_zero (hfix 1 (by rw [trace_one, h0]) (Commute.one_right _))
  · have hs : (ρ g : Matrix n n k) = scalar n (trace (ρ g).val / Fintype.card n) := by
      rw [← smul_right_inj h0, sub_eq_zero.1 hd, scalar_apply, scalar_apply, ← diagonal_smul]
      simp [Pi.smul_def, mul_div_cancel₀, h0]
    obtain ⟨i, j, hij⟩ := exists_pair_ne n
    have := congrFun₂ (hfix (single i j 1) (by simp [hij])
      (hs ▸ scalar_commute _ (Commute.all _) _)) i j
    simp at this

section ConjMap

variable {B : Type*} [CommRing B]

/-- For a ring homomorphism `f : A →+* B` and `Q ∈ GL(n, B)`, the `f`-semilinear map
`X ↦ Q f(X) Q⁻¹` from trace-zero matrices over `A` to trace-zero matrices over `B`. -/
def adZeroConjMap (f : A →+* B) (Q : GL n B) :
    LinearMap.ker (traceLinearMap n A A) →ₛₗ[f] LinearMap.ker (traceLinearMap n B B) where
  toFun X := ⟨GeneralLinearGroup.innerAut Q ((X : Matrix n n A).map f), by
    rw [LinearMap.mem_ker, traceLinearMap_apply, GeneralLinearGroup.trace_innerAut_map,
      ← traceLinearMap_apply n A A, LinearMap.mem_ker.1 X.property, map_zero]⟩
  map_add' X Y := Subtype.ext <| by
    simp only [Submodule.coe_add, Matrix.map_add f (map_add f), map_add]
  map_smul' c X := Subtype.ext <| by
    simp only [Submodule.coe_smul, Matrix.map_smul' f c _ (map_mul f), map_smul]

@[simp]
theorem coe_adZeroConjMap_apply (f : A →+* B) (Q : GL n B)
    (X : LinearMap.ker (traceLinearMap n A A)) :
    (adZeroConjMap f Q X : Matrix n n B) =
      GeneralLinearGroup.innerAut Q ((X : Matrix n n A).map f) :=
  (rfl)

theorem adZeroConjMap_injective {f : A →+* B} (hf : Function.Injective f) (Q : GL n B) :
    Function.Injective (adZeroConjMap f Q) := fun X Y h ↦ by
  rw [← Subtype.coe_inj, coe_adZeroConjMap_apply, coe_adZeroConjMap_apply] at h
  exact Subtype.ext (Matrix.map_injective hf ((GeneralLinearGroup.innerAut Q).injective h))

/-- The map `X ↦ Q f(X) Q⁻¹` intertwines `ad⁰ ρ` with `ad⁰` of `g ↦ Q f(ρ g) Q⁻¹`. -/
theorem adZeroRepresentation_conj_map_adZeroConjMap (ρ : G →* GL n A) (f : A →+* B) (Q : GL n B)
    (g : G) (X : LinearMap.ker (traceLinearMap n A A)) :
    adZeroRepresentation ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)) g
      (adZeroConjMap f Q X) = adZeroConjMap f Q (adZeroRepresentation ρ g X) := by
  refine Subtype.ext ?_
  simp only [coe_adZeroRepresentation_apply, coe_adZeroConjMap_apply, adRepresentation_apply,
    ← GeneralLinearGroup.innerAut_apply, GeneralLinearGroup.map_innerAut_apply,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← AlgEquiv.mul_apply,
    ← map_mul, inv_mul_cancel_right]

end ConjMap

/-- Conjugation `X ↦ Q X Q⁻¹` by `Q ∈ GL(n, A)`, as an equivalence from `ad⁰ ρ` to `ad⁰` of
`g ↦ Q (ρ g) Q⁻¹`. -/
def adZeroConjEquiv (ρ : G →* GL n A) (Q : GL n A) :
    (adZeroRepresentation ρ).Equiv
      (adZeroRepresentation ((MulAut.conj Q : GL n A →* GL n A).comp ρ)) :=
  -- Both sides are restrictions of `ad⁰` of the identity, by `adZeroRepresentation_comp`.
  (adZeroRepresentation (.id (GL n A))).compConjEquiv ρ Q

/-- The equivalence `adZeroConjEquiv ρ Q` is `adZeroConjMap` for the identity of `A`. -/
@[simp]
theorem adZeroConjEquiv_apply (ρ : G →* GL n A) (Q : GL n A)
    (X : LinearMap.ker (traceLinearMap n A A)) :
    adZeroConjEquiv ρ Q X = adZeroConjMap (RingHom.id A) Q X := by
  -- The two sides of `compConjEquiv` are `ad⁰` of the two homomorphisms by definition.
  have h : adZeroConjEquiv ρ Q X = adZeroRepresentation (.id (GL n A)) Q X :=
    Representation.compConjEquiv_apply _ ρ Q X
  rw [h]
  exact Subtype.ext (by simp)

/-- Conjugation by `Q` carries the action of `g` on `ad⁰ ρ` to its action on `ad⁰` of
`g ↦ Q (ρ g) Q⁻¹`. -/
theorem adZeroConjEquiv_adZeroRepresentation (ρ : G →* GL n A) (Q : GL n A) (g : G)
    (X : LinearMap.ker (traceLinearMap n A A)) :
    adZeroConjEquiv ρ Q (adZeroRepresentation ρ g X) =
      adZeroRepresentation ((MulAut.conj Q : GL n A →* GL n A).comp ρ) g (adZeroConjEquiv ρ Q X) :=
  (adZeroConjEquiv ρ Q).toIntertwiningMap.isIntertwining _ _ g X

end adRepresentation

end TauCeti
