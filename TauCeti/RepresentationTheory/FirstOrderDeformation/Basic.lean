/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DualNumber

/-!
# First-order deformations of a matrix representation and `H¹(G, ad ρ)`

Let `A` be a commutative ring, `G` a group and `ρ : G →* GL n A` a representation. A *lift* of `ρ`
to the dual numbers `A[ε] = A[X]/(X²)` is a homomorphism `G →* GL n A[ε]` reducing to `ρ` modulo
`ε`. Two lifts are *equivalent* when they are conjugate by a matrix congruent to the identity
modulo `ε`, that is, by an element of the kernel of the reduction. A *first-order deformation* of
`ρ` is an equivalence class of lifts.

Every invertible matrix over `A[ε]` reducing to `P` is `(1 + εQ) P` for a unique matrix `Q` over
`A`. Writing a lift as `g ↦ (1 + ε X(g)) ρ(g)`, the lift is multiplicative exactly when
`X(gh) = ρ(g) X(h) ρ(g)⁻¹ + X(g)`, that is, when `X` is a `1`-cocycle of the adjoint
representation `ad ρ` of `G` on `n × n` matrices. Conjugating by `1 + εY` changes `X` by the
coboundary of `-Y`. So the first-order deformations are in bijection with `H¹(G, ad ρ)`, and this
bijection is compatible with restriction along group homomorphisms.

The determinant of `(1 + εQ) P` is `det P + ε tr(Q) det P`. Hence a lift has constant determinant
(the determinant of `ρ`, viewed over `A[ε]`) exactly when its cocycle takes values in trace-zero
matrices, and the classes of constant-determinant deformations are the classes in
`H¹(G, ad ρ)` represented by trace-zero cocycles. Here `adRepresentation ρ` acts on all of
`gl_n`; the trace-zero part `ad⁰ ρ` and the comparison of these classes with `H¹(G, ad⁰ ρ)` are
not formalized in this file.

## Main definitions

* `TauCeti.adRepresentation ρ`: the adjoint representation `g ↦ (X ↦ ρ(g) X ρ(g)⁻¹)` on matrices.
* `TauCeti.DualNumberLift ρ`: the lifts of `ρ` to the dual numbers, with the conjugation action
  of the kernel `TauCeti.glDualNumberKernel n A` of the reduction modulo `ε`.
* `TauCeti.DualNumberDeformation ρ`: the first-order deformations of `ρ`, the orbits of that
  action.
* `TauCeti.DualNumberLift.cocycleEquiv ρ`: lifts are the same as `1`-cocycles of `ad ρ`.
* `TauCeti.DualNumberDeformation.equivH1 ρ`: first-order deformations are classes in `H¹(G, ad ρ)`.

## Main results

* `TauCeti.DualNumberLift.cocycleFun_smul_firstOrderMatrix`: conjugating by `1 + εY` subtracts
  the coboundary of `Y`.
* `TauCeti.DualNumberDeformation.equivH1_restrict`: the bijection commutes with restriction along a
  group homomorphism and the induced map on `H¹`.
* `TauCeti.DualNumberLift.det_eq_iff_exists_trace_eq_zero`: a lift has constant determinant exactly
  when its class in `H¹(G, ad ρ)` is represented by a trace-zero cocycle.

## References

* B. Mazur, *Deforming Galois representations*, in *Galois groups over ℚ*, MSRI Publications 16
  (1989), §1.2.
* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), arXiv:2205.15352v4, Lemma 3.1.1.
-/

public section

open Matrix TrivSqZeroExt groupCohomology CategoryTheory
open scoped DualNumber

namespace TauCeti

section adRepresentation

variable {A G G' n : Type*} [CommRing A] [Monoid G] [Monoid G'] [Fintype n] [DecidableEq n]

/-- The adjoint representation of `G` on `n × n` matrices attached to `ρ : G →* GL n A`: the
element `g` acts by `X ↦ ρ(g) X ρ(g)⁻¹`. -/
def adRepresentation (ρ : G →* GL n A) : Representation A G (Matrix n n A) where
  toFun g :=
    { toFun X := (ρ g : Matrix n n A) * X * ((ρ g)⁻¹ : GL n A)
      map_add' X Y := by simp [mul_add, add_mul]
      map_smul' c X := by simp }
  map_one' := by ext X : 1; simp
  map_mul' g h := by ext X : 1; simp [mul_assoc]

@[simp]
theorem adRepresentation_apply (ρ : G →* GL n A) (g : G) (X : Matrix n n A) :
    adRepresentation ρ g X = (ρ g : Matrix n n A) * X * ((ρ g)⁻¹ : GL n A) :=
  (rfl)

theorem adRepresentation_comp (ρ : G →* GL n A) (f : G' →* G) :
    adRepresentation (ρ.comp f) = (adRepresentation ρ).comp f :=
  (rfl)

theorem trace_adRepresentation (ρ : G →* GL n A) (g : G) (X : Matrix n n A) :
    trace (adRepresentation ρ g X) = trace X := by
  rw [adRepresentation_apply, trace_mul_cycle, Units.inv_mul, one_mul]

end adRepresentation

universe u

variable {A G G' n : Type u} [CommRing A] [Group G] [Group G'] [Fintype n] [DecidableEq n]

/-- The identification of the restriction of `ad ρ` along `f : G' →* G` with `ad (ρ ∘ f)`. -/
def adRepresentationResHom (ρ : G →* GL n A) (f : G' →* G) :
    Rep.res f (Rep.of (adRepresentation ρ)) ⟶ Rep.of (adRepresentation (ρ.comp f)) :=
  Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩

@[simp]
theorem adRepresentationResHom_hom_apply (ρ : G →* GL n A) (f : G' →* G) (X : Matrix n n A) :
    (adRepresentationResHom ρ f).hom X = X :=
  (rfl)

/-- The lifts of `ρ` to the dual numbers: the homomorphisms `G →* GL n A[ε]` reducing to `ρ`
modulo `ε`. -/
structure DualNumberLift (ρ : G →* GL n A) : Type u where
  /-- The underlying homomorphism `G →* GL n A[ε]` of a lift. -/
  toHom : G →* GL n (DualNumber A)
  /-- A lift reduces to `ρ` modulo `ε`. -/
  glDualNumberReduction_comp_toHom : (glDualNumberReduction n A).comp toHom = ρ

namespace DualNumberLift

variable {ρ : G →* GL n A}

@[simp]
theorem glDualNumberReduction_toHom (σ : DualNumberLift ρ) (g : G) :
    glDualNumberReduction n A (σ.toHom g) = ρ g :=
  DFunLike.congr_fun σ.glDualNumberReduction_comp_toHom g

theorem toHom_injective : Function.Injective (toHom (ρ := ρ)) := by
  rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ (rfl : σ = τ)
  rfl

@[ext]
theorem ext {σ τ : DualNumberLift ρ} (h : σ.toHom = τ.toHom) : σ = τ :=
  toHom_injective h

/-- The conjugate `β σ β⁻¹` of a lift by an element of the kernel of the reduction. -/
instance instSMul : SMul (glDualNumberKernel n A) (DualNumberLift ρ) where
  smul β σ := ⟨(MulAut.conj (β : GL n (DualNumber A))).toMonoidHom.comp σ.toHom, by
    ext1 g
    simp [MonoidHom.mem_ker.1 β.property]⟩

@[simp]
theorem toHom_smul (β : glDualNumberKernel n A) (σ : DualNumberLift ρ) (g : G) :
    (β • σ).toHom g = β * σ.toHom g * (β : GL n (DualNumber A))⁻¹ :=
  (rfl)

/-- Conjugation by the kernel of the reduction modulo `ε` acts on lifts. -/
instance instMulAction : MulAction (glDualNumberKernel n A) (DualNumberLift ρ) where
  one_smul σ := by
    ext1; ext1 g
    simp
  mul_smul β γ σ := by
    ext1; ext1 g
    simp [mul_assoc]

variable (ρ) in
/-- The lift `g ↦ (1 + ε X(g)) ρ(g)` of `ρ` attached to a `1`-cocycle `X` of the adjoint
representation. -/
def ofCocycle (X : cocycles₁ (Rep.of (adRepresentation ρ))) : DualNumberLift ρ :=
  ⟨{ toFun g := firstOrderMatrix (ρ g) (X g)
     map_one' := by simp
     map_mul' g h := by
       rw [firstOrderMatrix_mul, map_mul, (mem_cocycles₁_iff X).1 X.property g h, add_comm,
         Rep.of_ρ, adRepresentation_apply] }, by ext1 g; simp⟩

@[simp]
theorem toHom_ofCocycle (X : cocycles₁ (Rep.of (adRepresentation ρ))) (g : G) :
    (ofCocycle ρ X).toHom g = firstOrderMatrix (ρ g) (X g) :=
  (rfl)

/-- The cocycle `X` of a lift `g ↦ (1 + ε X(g)) ρ(g)`. -/
def cocycleFun (σ : DualNumberLift ρ) (g : G) : Matrix n n A :=
  (dualNumberEquiv (σ.toHom g : Matrix n n (DualNumber A))).snd * ((ρ g)⁻¹ : GL n A)

theorem toHom_eq_firstOrderMatrix (σ : DualNumberLift ρ) (g : G) :
    σ.toHom g = firstOrderMatrix (ρ g) (σ.cocycleFun g) := by
  conv_lhs => rw [eq_firstOrderMatrix (σ.toHom g)]
  simp only [glDualNumberReduction_toHom, cocycleFun]

theorem cocycleFun_mem (σ : DualNumberLift ρ) :
    σ.cocycleFun ∈ cocycles₁ (Rep.of (adRepresentation ρ)) := by
  refine (mem_cocycles₁_iff _).2 fun g h ↦ firstOrderMatrix_injective (ρ (g * h)) ?_
  have := σ.toHom.map_mul g h
  rw [toHom_eq_firstOrderMatrix, toHom_eq_firstOrderMatrix, toHom_eq_firstOrderMatrix,
    firstOrderMatrix_mul, ← map_mul] at this
  rw [this, add_comm, Rep.of_ρ, adRepresentation_apply]

variable (ρ) in
/-- Lifts of `ρ` to the dual numbers are the same as `1`-cocycles of `ad ρ`. -/
def cocycleEquiv : cocycles₁ (Rep.of (adRepresentation ρ)) ≃ DualNumberLift ρ where
  toFun := ofCocycle ρ
  invFun σ := ⟨σ.cocycleFun, σ.cocycleFun_mem⟩
  left_inv X := cocycles₁_ext fun g ↦
    firstOrderMatrix_injective (ρ g) ((ofCocycle ρ X).toHom_eq_firstOrderMatrix g).symm
  right_inv σ := by
    ext1; ext1 g
    exact (σ.toHom_eq_firstOrderMatrix g).symm

@[simp]
theorem cocycleEquiv_apply (X : cocycles₁ (Rep.of (adRepresentation ρ))) :
    cocycleEquiv ρ X = ofCocycle ρ X :=
  (rfl)

@[simp]
theorem cocycleEquiv_symm_apply (σ : DualNumberLift ρ) (g : G) :
    (cocycleEquiv ρ).symm σ g = σ.cocycleFun g :=
  (rfl)

/-- Conjugating a lift by `1 + εY` subtracts the coboundary of `Y` from its cocycle. -/
theorem cocycleFun_smul_firstOrderMatrix (σ : DualNumberLift ρ) (Y : Matrix n n A) :
    ((⟨firstOrderMatrix 1 Y, firstOrderMatrix_one_mem_glDualNumberKernel Y⟩ :
        glDualNumberKernel n A) • σ).cocycleFun =
      σ.cocycleFun - (d₀₁ (Rep.of (adRepresentation ρ))).hom Y := by
  funext g
  apply firstOrderMatrix_injective (ρ g)
  rw [← toHom_eq_firstOrderMatrix, toHom_smul, toHom_eq_firstOrderMatrix, firstOrderMatrix_one_inv,
    firstOrderMatrix_mul, firstOrderMatrix_mul]
  simp only [one_mul, mul_one, Units.val_one, inv_one, Pi.sub_apply]
  congr 1
  rw [d₀₁_hom_apply, Rep.of_ρ, adRepresentation_apply]
  simp only [mul_neg, neg_mul]
  abel

/-- Two lifts are equivalent exactly when their cocycles differ by a coboundary. -/
theorem orbitRel_iff (σ τ : DualNumberLift ρ) :
    MulAction.orbitRel (glDualNumberKernel n A) (DualNumberLift ρ) σ τ ↔
      σ.cocycleFun - τ.cocycleFun ∈ coboundaries₁ (Rep.of (adRepresentation ρ)) := by
  constructor
  · rintro ⟨⟨β, hβ⟩, rfl⟩
    obtain ⟨Y, rfl⟩ := (mem_glDualNumberKernel_iff β).1 hβ
    rw [cocycleFun_smul_firstOrderMatrix, sub_sub_cancel_left]
    exact ⟨-Y, by simp⟩
  · rintro ⟨Y, hY⟩
    refine ⟨⟨firstOrderMatrix 1 (-Y), firstOrderMatrix_one_mem_glDualNumberKernel _⟩,
      (cocycleEquiv ρ).symm.injective (cocycles₁_ext fun g ↦ ?_)⟩
    have := congr_fun hY g
    rw [cocycleEquiv_symm_apply, cocycleEquiv_symm_apply, cocycleFun_smul_firstOrderMatrix,
      map_neg]
    simp only [Pi.sub_apply, Pi.neg_apply] at this ⊢
    rw [this]
    abel

/-- The restriction `σ ∘ f` of a lift along a group homomorphism `f : G' →* G`. -/
def restrict (f : G' →* G) (σ : DualNumberLift ρ) : DualNumberLift (ρ.comp f) :=
  ⟨σ.toHom.comp f, by
    rw [← MonoidHom.comp_assoc]
    exact congr_arg (·.comp f) σ.glDualNumberReduction_comp_toHom⟩

@[simp]
theorem toHom_restrict (f : G' →* G) (σ : DualNumberLift ρ) (g : G') :
    (restrict f σ).toHom g = σ.toHom (f g) :=
  (rfl)

theorem restrict_smul (f : G' →* G) (β : glDualNumberKernel n A) (σ : DualNumberLift ρ) :
    restrict f (β • σ) = β • restrict f σ := by
  ext1; ext1 g
  simp

@[simp]
theorem cocycleFun_restrict (f : G' →* G) (σ : DualNumberLift ρ) :
    (restrict f σ).cocycleFun = σ.cocycleFun ∘ f :=
  (rfl)

/-- A lift has constant determinant exactly when its cocycle takes values in trace-zero
matrices. -/
theorem det_eq_iff_trace_cocycleFun_eq_zero (σ : DualNumberLift ρ) :
    (∀ g, det (σ.toHom g : Matrix n n (DualNumber A)) = inl (det (ρ g : Matrix n n A))) ↔
      ∀ g, trace (σ.cocycleFun g) = 0 := by
  refine forall_congr' fun g ↦ ?_
  rw [toHom_eq_firstOrderMatrix, det_firstOrderMatrix, add_eq_left,
    (inr_injective (R := A)).eq_iff' (inr_zero A)]
  exact ((ρ g).isUnit.map (detMonoidHom (n := n) (R := A))).mul_left_eq_zero

/-- A lift has constant determinant exactly when its class in `H¹(G, ad ρ)` is represented by a
cocycle with values in trace-zero matrices. -/
theorem det_eq_iff_exists_trace_eq_zero (σ : DualNumberLift ρ) :
    (∀ g, det (σ.toHom g : Matrix n n (DualNumber A)) = inl (det (ρ g : Matrix n n A))) ↔
      ∃ X : cocycles₁ (Rep.of (adRepresentation ρ)), (∀ g, trace (X g) = 0) ∧
        H1π _ X = H1π _ ((cocycleEquiv ρ).symm σ) := by
  rw [det_eq_iff_trace_cocycleFun_eq_zero]
  refine ⟨fun h ↦ ⟨_, h, rfl⟩, ?_⟩
  rintro ⟨X, hX, hXσ⟩ g
  obtain ⟨Y, hY⟩ := (H1π_eq_iff _ _).1 hXσ
  have h := congr_fun hY g
  rw [d₀₁_hom_apply, Pi.sub_apply, cocycleEquiv_symm_apply] at h
  have h₂ : σ.cocycleFun g = X g - ((Rep.of (adRepresentation ρ)).ρ g Y - Y) := by
    rw [h]
    exact (sub_sub_cancel _ _).symm
  rw [h₂, trace_sub, hX, trace_sub, zero_sub, neg_eq_zero, sub_eq_zero, Rep.of_ρ]
  exact trace_adRepresentation ρ g Y

end DualNumberLift

/-- The first-order deformations of `ρ`: lifts of `ρ` to the dual numbers up to conjugation by
matrices congruent to the identity modulo `ε`. -/
abbrev DualNumberDeformation (ρ : G →* GL n A) : Type u :=
  MulAction.orbitRel.Quotient (glDualNumberKernel n A) (DualNumberLift ρ)

namespace DualNumberDeformation

open DualNumberLift

variable (ρ : G →* GL n A)

/-- The class in `H¹(G, ad ρ)` of a first-order deformation. -/
private noncomputable def toH1 : DualNumberDeformation ρ → H1 (Rep.of (adRepresentation ρ)) :=
  Quotient.lift (fun σ ↦ H1π _ ((cocycleEquiv ρ).symm σ)) fun σ τ h ↦
    (H1π_eq_iff _ _).2 ((orbitRel_iff σ τ).1 h)

private theorem toH1_bijective : Function.Bijective (toH1 ρ) := by
  refine ⟨fun x y h ↦ ?_, fun c ↦ ?_⟩
  · induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact Quotient.sound ((orbitRel_iff _ _).2 ((H1π_eq_iff _ _).1 h))
  · obtain ⟨X, rfl⟩ := (ModuleCat.epi_iff_surjective (H1π (Rep.of (adRepresentation ρ)))).1
      inferInstance c
    exact ⟨Quotient.mk'' (cocycleEquiv ρ X), 
      congr_arg (H1π _) ((cocycleEquiv ρ).symm_apply_apply X)⟩

/-- **First-order deformations and `H¹`.** The first-order deformations of `ρ : G →* GL n A`
are in bijection with `H¹(G, ad ρ)`, the class of `g ↦ (1 + ε X(g)) ρ(g)` going to the class
of `X`. -/
noncomputable def equivH1 : DualNumberDeformation ρ ≃ H1 (Rep.of (adRepresentation ρ)) :=
  Equiv.ofBijective _ (toH1_bijective ρ)

theorem equivH1_mk (σ : DualNumberLift ρ) :
    equivH1 ρ (Quotient.mk'' σ) = H1π _ ((cocycleEquiv ρ).symm σ) :=
  (rfl)

variable {ρ} in
/-- The restriction of first-order deformations along a group homomorphism `f : G' →* G`. -/
def restrict (f : G' →* G) : DualNumberDeformation ρ → DualNumberDeformation (ρ.comp f) :=
  Quotient.map' (DualNumberLift.restrict f) fun _ _ ⟨β, h⟩ ↦
    ⟨β, by rw [← h]; exact (DualNumberLift.restrict_smul f β _).symm⟩

variable {ρ} in
@[simp]
theorem restrict_mk (f : G' →* G) (σ : DualNumberLift ρ) :
    restrict f (Quotient.mk'' σ) = Quotient.mk'' (DualNumberLift.restrict f σ) :=
  (rfl)

/-- The bijection with `H¹` is natural in the group: restriction of deformations along
`f : G' →* G` corresponds to the map `H¹(G, ad ρ) → H¹(G', ad (ρ ∘ f))` induced by `f`. -/
theorem equivH1_restrict (f : G' →* G) (x : DualNumberDeformation ρ) :
    equivH1 (ρ.comp f) (DualNumberDeformation.restrict f x) =
      map f (adRepresentationResHom ρ f) 1 (equivH1 ρ x) := by
  induction x using Quotient.inductionOn
  rw [← Quotient.mk''_eq_mk, restrict_mk, equivH1_mk, equivH1_mk, H1π_comp_map_apply]
  congr 1

end DualNumberDeformation

end TauCeti
