/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.DualNumber
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# First-order deformations of a matrix representation and `H¹(G, ad ρ)`

Let `A` be a commutative ring, `G` a group and `ρ : G →* GL n A` a representation. A *first-order
deformation* of `ρ` is a lift of `ρ` along the reduction `GL n A[ε] →* GL n A` modulo `ε`, where
`A[ε] = A[ε]/ε²` is the ring of dual numbers. Two lifts are *equivalent* when they are conjugate by
a matrix congruent to the identity modulo `ε`, that is, by an element of the kernel of the
reduction.

Every invertible matrix over `A[ε]` reducing to `P` is `(1 + εQ) P` for a unique matrix `Q` over
`A`. Writing a lift as `g ↦ (1 + ε X(g)) ρ(g)`, the lift is multiplicative exactly when
`X(gh) = ρ(g) X(h) ρ(g)⁻¹ + X(g)`, that is, when `X` is a `1`-cocycle of the adjoint
representation `ad ρ` of `G` on `n × n` matrices. Conjugating by `1 + εY` changes `X` by the
coboundary of `-Y`. So the equivalence classes of first-order deformations are in bijection with
`H¹(G, ad ρ)`, and this bijection is compatible with restriction along group homomorphisms.

The determinant of `(1 + εQ) P` is `det P + ε tr(Q) det P`. Hence a lift has constant determinant
(the determinant of `ρ`, viewed over `A[ε]`) exactly when its cocycle takes values in trace-zero
matrices, and the classes of constant-determinant deformations are the classes in
`H¹(G, ad ρ)` represented by trace-zero cocycles. In rank one, for instance, `ad ρ` is the trivial
representation on `A`, so `H¹(G, ad ρ) = Hom(G, A)`, while the only constant-determinant
deformation is the constant one.

## Main definitions

* `TauCeti.adRepresentation ρ`: the adjoint representation `g ↦ (X ↦ ρ(g) X ρ(g)⁻¹)` on matrices.
* `TauCeti.firstOrderMatrix P Q`: the invertible matrix `(1 + εQ) P` over the dual numbers.
* `TauCeti.DualNumberLift ρ`: the lifts of `ρ` to the dual numbers, with the conjugation action
  of the kernel `TauCeti.glDualNumberKernel n A` of the reduction modulo `ε`.
* `TauCeti.DualNumberDeformation ρ`: the first-order deformations of `ρ`, the orbits of that
  action.
* `TauCeti.DualNumberLift.cocycleEquiv ρ`: lifts are the same as `1`-cocycles of `ad ρ`.
* `TauCeti.DualNumberDeformation.equivH1 ρ`: first-order deformations are classes in `H¹(G, ad ρ)`.

## Main results

* `TauCeti.DualNumberLift.cocycle_smul_firstOrderMatrix`: conjugating by `1 + εY` subtracts the
  coboundary of `Y`.
* `TauCeti.DualNumberDeformation.equivH1_restrict`: the bijection commutes with restriction along a
  group homomorphism and the induced map on `H¹`.
* `TauCeti.det_firstOrderMatrix`: `det((1 + εQ) P) = det P + ε tr(Q) det P`.
* `TauCeti.DualNumberLift.det_eq_iff_exists_trace_eq_zero`: a lift has constant determinant exactly
  when its class in `H¹(G, ad ρ)` is represented by a trace-zero cocycle.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), arXiv:2205.15352v4, Lemma 3.1.1.
-/

@[expose] public section

open Matrix TrivSqZeroExt groupCohomology CategoryTheory
open scoped DualNumber

namespace TauCeti

universe u

variable {A G G' n : Type u} [CommRing A] [Group G] [Group G'] [Fintype n] [DecidableEq n]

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
  rfl

theorem adRepresentation_comp (ρ : G →* GL n A) (f : G' →* G) :
    adRepresentation (ρ.comp f) = (adRepresentation ρ).comp f :=
  rfl

theorem trace_adRepresentation (ρ : G →* GL n A) (g : G) (X : Matrix n n A) :
    trace (adRepresentation ρ g X) = trace X := by
  rw [adRepresentation_apply, trace_mul_cycle, Units.inv_mul, one_mul]

/-- The reduction `GL n A[ε] →* GL n A` modulo `ε`. -/
abbrev glDualNumberReduction (n A : Type u) [CommRing A] [Fintype n] [DecidableEq n] :
    GL n (DualNumber A) →* GL n A :=
  GeneralLinearGroup.map (fstHom A A A).toRingHom

/-- The kernel of the reduction `GL n A[ε] →* GL n A`: the invertible matrices congruent to the
identity modulo `ε`. -/
abbrev glDualNumberKernel (n A : Type u) [CommRing A] [Fintype n] [DecidableEq n] :
    Subgroup (GL n (DualNumber A)) :=
  (glDualNumberReduction n A).ker

/-- The matrix with entries `P i j + ε Q i j` over the dual numbers. -/
def dualNumberMatrix (P Q : Matrix n n A) : Matrix n n (DualNumber A) :=
  dualNumberEquiv.symm (inl P + inr Q)

theorem dualNumberEquiv_dualNumberMatrix (P Q : Matrix n n A) :
    dualNumberEquiv (dualNumberMatrix P Q) = inl P + inr Q :=
  dualNumberEquiv.apply_symm_apply _

@[simp]
theorem fst_dualNumberMatrix_apply (P Q : Matrix n n A) (i j : n) :
    (dualNumberMatrix P Q i j).fst = P i j := by
  simp only [dualNumberMatrix, dualNumberEquiv_symm_apply, fst_add, fst_inl,
    fst_inr, add_zero]
  exact fst_mk _ _

@[simp]
theorem snd_dualNumberMatrix_apply (P Q : Matrix n n A) (i j : n) :
    (dualNumberMatrix P Q i j).snd = Q i j := by
  simp only [dualNumberMatrix, dualNumberEquiv_symm_apply, snd_add, snd_inl,
    snd_inr, zero_add]
  exact snd_mk _ _

theorem dualNumberMatrix_mul (P Q P' Q' : Matrix n n A) :
    dualNumberMatrix P Q * dualNumberMatrix P' Q' =
      dualNumberMatrix (P * P') (P * Q' + Q * P') := by
  apply dualNumberEquiv.injective
  rw [map_mul, dualNumberEquiv_dualNumberMatrix, dualNumberEquiv_dualNumberMatrix,
    dualNumberEquiv_dualNumberMatrix]
  ext1 <;> simp

theorem dualNumberMatrix_one_zero : dualNumberMatrix (1 : Matrix n n A) 0 = 1 := by
  apply dualNumberEquiv.injective
  rw [dualNumberEquiv_dualNumberMatrix, map_one]
  ext1 <;> simp

/-- The invertible matrix `(1 + εQ) P` over the dual numbers, for `P ∈ GL n A`; its inverse is
`P⁻¹ (1 - εQ)`. -/
def firstOrderMatrix (P : GL n A) (Q : Matrix n n A) : GL n (DualNumber A) where
  val := dualNumberMatrix P (Q * P)
  inv := dualNumberMatrix (P⁻¹ : GL n A) (-((P⁻¹ : GL n A) * Q))
  val_inv := by
    rw [dualNumberMatrix_mul, ← dualNumberMatrix_one_zero]
    congr 1
    · simp
    · rw [mul_neg, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one,
        neg_add_cancel]
  inv_val := by
    rw [dualNumberMatrix_mul, ← dualNumberMatrix_one_zero]
    congr 1
    · simp
    · rw [neg_mul, mul_assoc, add_neg_cancel]

theorem dualNumberEquiv_firstOrderMatrix (P : GL n A) (Q : Matrix n n A) :
    dualNumberEquiv (firstOrderMatrix P Q : Matrix n n (DualNumber A)) =
      inl (P : Matrix n n A) + inr (Q * P) :=
  dualNumberEquiv_dualNumberMatrix _ _

theorem firstOrderMatrix_mul (P P' : GL n A) (Q Q' : Matrix n n A) :
    firstOrderMatrix P Q * firstOrderMatrix P' Q' =
      firstOrderMatrix (P * P') (Q + (P : Matrix n n A) * Q' * (P⁻¹ : GL n A)) := by
  ext1
  change dualNumberMatrix _ _ * dualNumberMatrix _ _ = dualNumberMatrix _ _
  rw [dualNumberMatrix_mul]
  congr 1
  simp [add_mul, mul_assoc, add_comm]

@[simp]
theorem firstOrderMatrix_one_zero : firstOrderMatrix (1 : GL n A) 0 = 1 := by
  ext1
  change dualNumberMatrix _ _ = _
  rw [zero_mul]
  exact dualNumberMatrix_one_zero

theorem firstOrderMatrix_one_inv (Y : Matrix n n A) :
    (firstOrderMatrix 1 Y)⁻¹ = firstOrderMatrix 1 (-Y) := by
  rw [inv_eq_iff_mul_eq_one, firstOrderMatrix_mul]
  simp

@[simp]
theorem glDualNumberReduction_firstOrderMatrix (P : GL n A) (Q : Matrix n n A) :
    glDualNumberReduction n A (firstOrderMatrix P Q) = P := by
  ext i j
  simp [firstOrderMatrix, GeneralLinearGroup.map]

theorem firstOrderMatrix_injective (P : GL n A) :
    Function.Injective (firstOrderMatrix P) := by
  intro Q Q' h
  have := congr_arg (fun M : GL n (DualNumber A) ↦
    (dualNumberEquiv (M : Matrix n n (DualNumber A))).snd) h
  simp only [dualNumberEquiv_firstOrderMatrix, snd_add, snd_inl, snd_inr, zero_add] at this
  exact P.isUnit.mul_right_cancel this

/-- Every invertible matrix over `A[ε]` is `(1 + εQ) P`, where `P` is its reduction. -/
theorem eq_firstOrderMatrix (M : GL n (DualNumber A)) :
    M = firstOrderMatrix (glDualNumberReduction n A M)
      ((dualNumberEquiv (M : Matrix n n (DualNumber A))).snd *
        ((glDualNumberReduction n A M)⁻¹ : GL n A)) := by
  ext1
  apply dualNumberEquiv.injective
  rw [dualNumberEquiv_firstOrderMatrix, mul_assoc, Units.inv_mul, mul_one]
  ext1
  · ext i j
    simp [GeneralLinearGroup.map]
  · simp

theorem mem_glDualNumberKernel_iff (β : GL n (DualNumber A)) :
    β ∈ glDualNumberKernel n A ↔ ∃ Y : Matrix n n A, β = firstOrderMatrix 1 Y := by
  constructor
  · intro h
    have := eq_firstOrderMatrix β
    rw [MonoidHom.mem_ker.1 h, inv_one, Units.val_one, mul_one] at this
    exact ⟨_, this⟩
  · rintro ⟨Y, rfl⟩
    exact MonoidHom.mem_ker.2 (glDualNumberReduction_firstOrderMatrix 1 Y)

/-- The determinant of `(1 + εQ) P` is `det P + ε tr(Q) det P`. -/
theorem det_firstOrderMatrix (P : GL n A) (Q : Matrix n n A) :
    det (firstOrderMatrix P Q : Matrix n n (DualNumber A)) =
      inl (det (P : Matrix n n A)) + inr (trace Q * det (P : Matrix n n A)) := by
  have h₁ : (1 + (ε : DualNumber A) • (inlHom A A).mapMatrix Q) = dualNumberMatrix 1 Q := by
    ext i j : 1
    by_cases h : i = j <;> ext1 <;> simp [h]
  have h₂ : (inlHom A A).mapMatrix (P : Matrix n n A) = dualNumberMatrix P 0 := by
    ext i j : 1
    ext1 <;> simp
  have hM : (firstOrderMatrix P Q : Matrix n n (DualNumber A)) =
      (1 + (ε : DualNumber A) • (inlHom A A).mapMatrix Q) *
        (inlHom A A).mapMatrix (P : Matrix n n A) := by
    rw [h₁, h₂, dualNumberMatrix_mul, one_mul, mul_zero, zero_add]
    rfl
  have ht : trace ((inlHom A A).mapMatrix Q) = inl (trace Q) := by
    simp [trace, inl_sum]
  rw [hM, det_mul, det_one_add_smul, ← RingHom.map_det, pow_two, DualNumber.eps_mul_eps,
    mul_zero, add_zero, ht]
  ext1 <;> simp

/-- The first-order deformations (lifts) of `ρ` to the dual numbers: the homomorphisms
`G →* GL n A[ε]` reducing to `ρ` modulo `ε`. -/
def DualNumberLift (ρ : G →* GL n A) : Type u :=
  {σ : G →* GL n (DualNumber A) // (glDualNumberReduction n A).comp σ = ρ}

namespace DualNumberLift

variable {ρ : G →* GL n A}

/-- The underlying homomorphism `G →* GL n A[ε]` of a lift. -/
def toHom (σ : DualNumberLift ρ) : G →* GL n (DualNumber A) :=
  σ.val

@[simp]
theorem glDualNumberReduction_toHom (σ : DualNumberLift ρ) (g : G) :
    glDualNumberReduction n A (σ.toHom g) = ρ g :=
  DFunLike.congr_fun σ.property g

@[ext]
theorem ext {σ τ : DualNumberLift ρ} (h : σ.toHom = τ.toHom) : σ = τ :=
  Subtype.ext h

/-- The conjugate `β σ β⁻¹` of a lift by an element of the kernel of the reduction. -/
def conj (β : glDualNumberKernel n A) (σ : DualNumberLift ρ) : DualNumberLift ρ :=
  ⟨(MulAut.conj (β : GL n (DualNumber A))).toMonoidHom.comp σ.toHom, by
    ext1 g
    simp [MonoidHom.mem_ker.1 β.property]⟩

theorem toHom_conj (β : glDualNumberKernel n A) (σ : DualNumberLift ρ) (g : G) :
    (conj β σ).toHom g = β * σ.toHom g * (β : GL n (DualNumber A))⁻¹ :=
  rfl

/-- Conjugation by the kernel of the reduction modulo `ε` acts on lifts. -/
instance instMulAction : MulAction (glDualNumberKernel n A) (DualNumberLift ρ) where
  smul := conj
  one_smul σ := by
    ext1; ext1 g
    change (conj 1 σ).toHom g = _
    simp [toHom_conj]
  mul_smul β γ σ := by
    ext1; ext1 g
    change (conj (β * γ) σ).toHom g = (conj β (conj γ σ)).toHom g
    simp [toHom_conj, mul_assoc]

theorem toHom_smul (β : glDualNumberKernel n A) (σ : DualNumberLift ρ) (g : G) :
    (β • σ).toHom g = β * σ.toHom g * (β : GL n (DualNumber A))⁻¹ :=
  rfl

variable (ρ) in
/-- The lift `g ↦ (1 + ε X(g)) ρ(g)` of `ρ` attached to a `1`-cocycle `X` of the adjoint
representation. -/
def ofCocycle (X : cocycles₁ (Rep.of (adRepresentation ρ))) : DualNumberLift ρ :=
  ⟨{ toFun g := firstOrderMatrix (ρ g) (X g)
     map_one' := by simp
     map_mul' g h := by
       rw [firstOrderMatrix_mul, map_mul, (mem_cocycles₁_iff X).1 X.property g h, add_comm]
       rfl }, by ext1 g; simp⟩

@[simp]
theorem toHom_ofCocycle (X : cocycles₁ (Rep.of (adRepresentation ρ))) (g : G) :
    (ofCocycle ρ X).toHom g = firstOrderMatrix (ρ g) (X g) :=
  rfl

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
  rw [this, add_comm]
  rfl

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
theorem cocycleEquiv_symm_apply (σ : DualNumberLift ρ) (g : G) :
    (cocycleEquiv ρ).symm σ g = σ.cocycleFun g :=
  rfl

/-- Conjugating a lift by `1 + εY` subtracts the coboundary of `Y` from its cocycle. -/
theorem cocycleFun_smul_firstOrderMatrix (σ : DualNumberLift ρ) (Y : Matrix n n A)
    (hY : firstOrderMatrix 1 Y ∈ glDualNumberKernel n A) :
    ((⟨firstOrderMatrix 1 Y, hY⟩ : glDualNumberKernel n A) • σ).cocycleFun =
      σ.cocycleFun - (d₀₁ (Rep.of (adRepresentation ρ))).hom Y := by
  funext g
  apply firstOrderMatrix_injective (ρ g)
  rw [← toHom_eq_firstOrderMatrix, toHom_smul, toHom_eq_firstOrderMatrix, firstOrderMatrix_one_inv,
    firstOrderMatrix_mul, firstOrderMatrix_mul]
  simp only [one_mul, mul_one, Units.val_one, inv_one, Pi.sub_apply]
  congr 1
  change _ = _ - ((ρ g : Matrix n n A) * Y * ((ρ g)⁻¹ : GL n A) - Y)
  simp only [mul_neg, neg_mul]
  abel

@[inherit_doc cocycleFun_smul_firstOrderMatrix]
theorem cocycle_smul_firstOrderMatrix (σ : DualNumberLift ρ) (Y : Matrix n n A)
    (hY : firstOrderMatrix 1 Y ∈ glDualNumberKernel n A) :
    ⇑((cocycleEquiv ρ).symm ((⟨firstOrderMatrix 1 Y, hY⟩ : glDualNumberKernel n A) • σ)) =
      ⇑((cocycleEquiv ρ).symm σ) - (d₀₁ (Rep.of (adRepresentation ρ))).hom Y :=
  cocycleFun_smul_firstOrderMatrix σ Y hY

/-- Two lifts are equivalent exactly when their cocycles differ by a coboundary. -/
theorem orbitRel_iff (σ τ : DualNumberLift ρ) :
    MulAction.orbitRel (glDualNumberKernel n A) (DualNumberLift ρ) σ τ ↔
      ⇑((cocycleEquiv ρ).symm σ) - ⇑((cocycleEquiv ρ).symm τ) ∈
        coboundaries₁ (Rep.of (adRepresentation ρ)) := by
  constructor
  · rintro ⟨⟨β, hβ⟩, rfl⟩
    obtain ⟨Y, rfl⟩ := (mem_glDualNumberKernel_iff β).1 hβ
    rw [cocycle_smul_firstOrderMatrix, sub_sub_cancel_left]
    exact ⟨-Y, by simp⟩
  · rintro ⟨Y, hY⟩
    have hk := (mem_glDualNumberKernel_iff (firstOrderMatrix 1 (-Y))).2 ⟨-Y, rfl⟩
    refine ⟨⟨firstOrderMatrix 1 (-Y), hk⟩, (cocycleEquiv ρ).symm.injective ?_⟩
    ext1 g
    rw [cocycle_smul_firstOrderMatrix, map_neg]
    have := congr_fun hY g
    simp only [cocycleEquiv_symm_apply, Pi.sub_apply, Pi.neg_apply] at this ⊢
    rw [this]
    abel

/-- The restriction `σ ∘ f` of a lift along a group homomorphism `f : G' →* G`. -/
def restrict (f : G' →* G) (σ : DualNumberLift ρ) : DualNumberLift (ρ.comp f) :=
  ⟨σ.toHom.comp f, by rw [← MonoidHom.comp_assoc]; exact congr_arg (·.comp f) σ.property⟩

theorem restrict_smul (f : G' →* G) (β : glDualNumberKernel n A) (σ : DualNumberLift ρ) :
    restrict f (β • σ) = β • restrict f σ :=
  rfl

theorem cocycleFun_restrict (f : G' →* G) (σ : DualNumberLift ρ) :
    (restrict f σ).cocycleFun = σ.cocycleFun ∘ f :=
  rfl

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
  rw [d₀₁_hom_apply, Pi.sub_apply] at h
  have h₂ : σ.cocycleFun g = X g - ((Rep.of (adRepresentation ρ)).ρ g Y - Y) := by
    rw [h]
    exact (sub_sub_cancel _ _).symm
  rw [h₂, trace_sub, hX, trace_sub, zero_sub, neg_eq_zero, sub_eq_zero]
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
noncomputable def toH1 : DualNumberDeformation ρ → H1 (Rep.of (adRepresentation ρ)) :=
  Quotient.lift (fun σ ↦ H1π _ ((cocycleEquiv ρ).symm σ)) fun σ τ h ↦
    (H1π_eq_iff _ _).2 ((orbitRel_iff σ τ).1 h)

theorem toH1_bijective : Function.Bijective (toH1 ρ) := by
  refine ⟨fun x y h ↦ ?_, fun c ↦ ?_⟩
  · induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact Quotient.sound ((orbitRel_iff _ _).2 ((H1π_eq_iff _ _).1 h))
  · obtain ⟨X, rfl⟩ := (ModuleCat.epi_iff_surjective (H1π (Rep.of (adRepresentation ρ)))).1
      inferInstance c
    exact ⟨Quotient.mk'' (cocycleEquiv ρ X), by simp [toH1]⟩

/-- **First-order deformations and `H¹`.** The first-order deformations of `ρ : G →* GL n A`
are in bijection with `H¹(G, ad ρ)`, the class of `g ↦ (1 + ε X(g)) ρ(g)` going to the class
of `X`. -/
noncomputable def equivH1 : DualNumberDeformation ρ ≃ H1 (Rep.of (adRepresentation ρ)) :=
  Equiv.ofBijective _ (toH1_bijective ρ)

theorem equivH1_mk (σ : DualNumberLift ρ) :
    equivH1 ρ (Quotient.mk'' σ) = H1π _ ((cocycleEquiv ρ).symm σ) :=
  rfl

variable {ρ} in
/-- The restriction of first-order deformations along a group homomorphism `f : G' →* G`. -/
def restrict (f : G' →* G) : DualNumberDeformation ρ → DualNumberDeformation (ρ.comp f) :=
  Quotient.map' (DualNumberLift.restrict f) fun _ _ ⟨β, h⟩ ↦
    ⟨β, by rw [← h]; exact (DualNumberLift.restrict_smul f β _).symm⟩

variable {ρ} in
/-- The identification of the restriction of `ad ρ` along `f : G' →* G` with `ad (ρ ∘ f)`. -/
def adRepresentationResHom (f : G' →* G) :
    Rep.res f (Rep.of (adRepresentation ρ)) ⟶ Rep.of (adRepresentation (ρ.comp f)) :=
  Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩

/-- The bijection with `H¹` is natural in the group: restriction of deformations along
`f : G' →* G` corresponds to the map `H¹(G, ad ρ) → H¹(G', ad (ρ ∘ f))` induced by `f`. -/
theorem equivH1_restrict (f : G' →* G) (x : DualNumberDeformation ρ) :
    equivH1 (ρ.comp f) (DualNumberDeformation.restrict f x) =
      map f (adRepresentationResHom f) 1 (equivH1 ρ x) := by
  induction x using Quotient.inductionOn
  change H1π _ _ = groupCohomology.map f _ 1 (H1π _ _)
  rw [H1π_comp_map_apply]
  congr 1

end DualNumberDeformation

end TauCeti
