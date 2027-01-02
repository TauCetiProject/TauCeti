/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.RingTheory.TensorProduct.Maps

import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Algebra homomorphisms and ideals under pushout

Let `S'` be the pushout of `R → S` along `R → R'`, as expressed by `Algebra.IsPushout R S R' S'`.
Mathlib's `Algebra.pushoutDesc` describes the `R`-algebra homomorphisms out of `S'`. This file
describes the `R'`-algebra homomorphisms out of `S'`: they are determined by their restrictions to
`S`, and every `R`-algebra homomorphism out of `S` extends to one. It also describes the ring
homomorphisms out of `S'`, into a ring carrying no algebra structure: they are determined by their
restrictions to `S` and `R'`, and every pair of ring homomorphisms out of `S` and `R'` which agree
on `R` glues to one. It also records the naturality of `Algebra.IsPushout.cancelBaseChangeAlg` in
the coefficient algebra, and the comparison `T ⊗[R] R' ≃ T ⊗[S] S'` for an `S`-algebra `T`. For an
order `O` in a rational algebra `E` the latter identifies `ℝ ⊗[ℤ] O` with `ℝ ⊗[ℚ] E`.

For an ideal of `R'`, its extension to the pushout `S'` is spanned over `S` by its image.
This identifies extension of ideals with extension of the underlying submodule.

A subalgebra `A` of `R'` gives a homomorphism `S ⊗[R] A → S'`. It is injective if `S` is flat over
`R`, and `S'` is the union of its ranges for the finitely generated subalgebras `A`.

## Main definitions

* `Algebra.IsPushout.lift f`: the `R'`-algebra homomorphism `S' →ₐ[R'] A` extending an
  `R`-algebra homomorphism `f : S →ₐ[R] A` along `S → S'`.
* `Algebra.IsPushout.liftRingHom x y h`: the ring homomorphism `S' →+* T` restricting to ring
  homomorphisms `x : S →+* T` and `y : R' →+* T` which agree on `R`.
* `Algebra.IsPushout.tensorSubalgebraHom S S' A`: the homomorphism `S ⊗[R] A →ₐ[S] S'` for a
  subalgebra `A` of `R'`.
* `Algebra.IsPushout.baseChangeEquiv R S T S'`: the algebra isomorphism
  `T ⊗[R] R' ≃ₐ[T] T ⊗[S] S'` for an `S`-algebra `T`.
* `Algebra.IsPushout.cancelBaseChangeₛ R S R' S' M`: the `S`-linear isomorphism
  `S' ⊗[R'] M ≃ₗ[S] S ⊗[R] M` for an `R'`-module `M` over commutative semirings.

## Main results

* `Algebra.IsPushout.lift_algebraMap`: `lift f` restricts to `f` on `S`.
* `Algebra.IsPushout.algHom_ext'`: `R'`-algebra homomorphisms out of `S'` agreeing on `S` are
  equal.
* `Algebra.IsPushout.ringHom_ext`: ring homomorphisms out of `S'` agreeing on `S` and on `R'` are
  equal.
* `Ideal.restrictScalars_map_eq_span`: the extension to `S'` of an ideal `J` of `R'` is the
  `S`-span of the image of `J`.
* `Module.Finite.of_isPushout`, `Module.Projective.of_isPushout`,
  `Algebra.FinitePresentation.of_isPushout`, `Algebra.FormallyUnramified.of_isPushout`: finiteness,
  projectivity, finite presentation and formal unramifiedness are stable under pushout.
* `Algebra.IsPushout.adjoin_image_eq_top`: generators of `S` over `R` map to generators of `S'`
  over `R'`; `Algebra.IsPushout.adjoin_zero_union_one_eq_top` is the case of generation in degrees
  `0` and `1` along a graded ring homomorphism.
* `Algebra.IsPushout.tensorSubalgebraHom_injective`: `S ⊗[R] A → S'` is injective if `S` is flat.
* `Algebra.IsPushout.exists_fg_subset_range_tensorSubalgebraHom`: a finite subset of `S'` comes from
  `S ⊗[R] A` for a finitely generated subalgebra `A` of `R'`.
* `Algebra.IsPushout.cancelBaseChangeAlg_symm_lTensor`: the isomorphism
  `S ⊗[R] T ≃ₐ[S] S' ⊗[R'] T` is natural in the `R'`-algebra `T`.
* `Algebra.IsPushout.rid_cancelBaseChangeAlg_symm_lTensor_ofId`: for `T = R'`, composing this
  isomorphism with the map induced by `R → R'` gives `S → S'`, under the unitors.
* `Algebra.IsPushout.equiv_smul`: under `S ⊗[R] R' ≃ₐ[S] S'`, an action on the scalar factor `S`
  corresponds to the endomorphism of `S'` which is this action on `S` and the identity on `R'`.
* `Algebra.IsPushout.isBaseChange_includeRight`: for an `R'`-algebra `D`, the map `D → S' ⊗[R'] D`
  is a base change along `R → S`.
* `Algebra.IsPushout.exists_algebra_isPushout_of_tower`: for an `S`-algebra `T`, the pushout
  `R' ⊗[R] T` is `(R' ⊗[R] S) ⊗[S] T`.
* `Algebra.IsPushout.exists_algebra_tensorProduct_isPushout`: for an `R'`-algebra `C`, the base
  change `C ⊗[R'] (R' ⊗[R] S)` is `C ⊗[R] S`.
-/

public section

open scoped TensorProduct

namespace Algebra.IsPushout

section CommSemiring

variable {R S R' S' : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring R'] [CommSemiring S']
  [Algebra R S] [Algebra R R'] [Algebra R' S'] [Algebra R S'] [Algebra S S'] [IsScalarTower R R' S']
  [IsScalarTower R S S'] [h : IsPushout R S R' S']

section Lift

variable {A : Type*} [Semiring A] [Algebra R' A] [Algebra R A] [IsScalarTower R R' A]

variable (R') in
/-- The `R'`-algebra homomorphism out of the pushout `S'` extending an `R`-algebra homomorphism
`f : S →ₐ[R] A` along `S → S'`. -/
noncomputable def lift (f : S →ₐ[R] A) : S' →ₐ[R'] A :=
  { (pushoutDesc S' f (IsScalarTower.toAlgHom R R' A) fun x y ↦
      (Algebra.commutes y (f x)).symm).toRingHom with
    commutes' := pushoutDesc_right S' f _ _ }

/-- `lift R' f` restricts to `f` on `S`. -/
@[simp]
theorem lift_algebraMap (f : S →ₐ[R] A) (s : S) : lift R' f (algebraMap S S' s) = f s := by
  unfold lift
  exact pushoutDesc_left S' f _ _ s

/-- Two `R'`-algebra homomorphisms out of the pushout `S'` that agree on `S` are equal. -/
@[ext (iff := false)]
theorem algHom_ext' {f g : S' →ₐ[R'] A}
    (h : (f.restrictScalars R).comp (IsScalarTower.toAlgHom R S S') =
      (g.restrictScalars R).comp (IsScalarTower.toAlgHom R S S')) : f = g :=
  AlgHom.restrictScalars_injective R <| IsPushout.algHom_ext (R' := R') S' (by ext; simp) h

end Lift

section LiftRingHom

include h in
/-- Two ring homomorphisms out of the pushout `S'` that agree on `S` and on `R'` are equal. -/
theorem ringHom_ext {T : Type*} [Semiring T] {f g : S' →+* T}
    (hS : f.comp (algebraMap S S') = g.comp (algebraMap S S'))
    (hR' : f.comp (algebraMap R' S') = g.comp (algebraMap R' S')) : f = g := by
  ext x
  induction x using h.out.inductionOn with
  | tmul x => simpa using congr($hR' x)
  | smul s x hx => rw [Algebra.smul_def, map_mul, map_mul, hx, ← f.comp_apply, hS, g.comp_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {T : Type*} [CommSemiring T] (x : S →+* T) (y : R' →+* T)
  (hxy : x.comp (algebraMap R S) = y.comp (algebraMap R R'))

variable (S') in
/-- The ring homomorphism out of the pushout `S' = S ⊗[R] R'` restricting to ring homomorphisms
`x : S →+* T` and `y : R' →+* T` which agree on `R`. No algebra structure on `T` is involved. -/
noncomputable def liftRingHom : S' →+* T :=
  (Algebra.TensorProduct.liftRingHom x y hxy).comp (equiv R S R' S').symm.toRingEquiv.toRingHom

/-- `liftRingHom S' x y hxy` restricts to `x` on `S`. -/
@[simp]
theorem liftRingHom_algebraMap_left (s : S) :
    liftRingHom S' x y hxy (algebraMap S S' s) = x s := by
  simp [liftRingHom]

/-- `liftRingHom S' x y hxy` restricts to `y` on `R'`. -/
@[simp]
theorem liftRingHom_algebraMap_right (r : R') :
    liftRingHom S' x y hxy (algebraMap R' S' r) = y r := by
  simp [liftRingHom, equiv_symm_algebraMap_right]

end LiftRingHom

open Submodule in
include h in
/-- In a pushout `S' = S ⊗[R] R'`, the extension of an ideal `J` of `R'` is spanned over `S` by
the image of `J`. -/
theorem _root_.Ideal.restrictScalars_map_eq_span (J : Ideal R') :
    (Ideal.map (algebraMap R' S') J).restrictScalars S = span S (algebraMap R' S' '' J) := by
  refine le_antisymm (fun y hy ↦ ?_) (span_le.2 fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ J.mem_map_of_mem _ hx)
  -- the `S`-span of the image of `J` is stable under multiplication by `S'`
  have key (b : S') {y : S'} (hy : y ∈ span S (algebraMap R' S' '' J)) :
      b * y ∈ span S (algebraMap R' S' '' J) := by
    induction b using h.out.inductionOn with
    | tmul b =>
      induction hy using span_induction with
      | mem y hy =>
        obtain ⟨x, hx, rfl⟩ := hy
        exact subset_span ⟨b * x, J.mul_mem_left b hx, by simp⟩
      | zero => simp
      | add y z _ _ hy hz => simpa [mul_add] using add_mem hy hz
      | smul a y _ hy => simpa [mul_smul_comm] using smul_mem _ a hy
    | smul a b hb => simpa [smul_mul_assoc] using smul_mem _ a hb
    | add b c hb hc => simpa [add_mul] using add_mem hb hc
  induction hy using span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact subset_span ⟨x, hx, rfl⟩
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul b y _ hy => exact key b hy

section Finiteness

variable (R S R' S')

/-- Finiteness as a module is stable under pushout: if `S` is a finite `R`-module, then the pushout
`S'` is a finite `R'`-module. -/
theorem _root_.Module.Finite.of_isPushout [Module.Finite R S] : Module.Finite R' S' := by
  have := IsPushout.symm (inferInstance : IsPushout R S R' S')
  exact Module.Finite.equiv (IsPushout.equiv R R' S S').toLinearEquiv

/-- Projectivity as a module is stable under pushout: if `S` is a projective `R`-module, then the
pushout `S'` is a projective `R'`-module. -/
theorem _root_.Module.Projective.of_isPushout [Module.Projective R S] :
    Module.Projective R' S' := by
  have := IsPushout.symm (inferInstance : IsPushout R S R' S')
  exact Module.Projective.of_equiv (IsPushout.equiv R R' S S').toLinearEquiv

end Finiteness

/-- Generators pass to the pushout: if `s` generates `S` as an `R`-algebra, then its image
generates the pushout `S'` as an `R'`-algebra. -/
theorem adjoin_image_eq_top {s : Set S} (hs : Algebra.adjoin R s = ⊤) :
    Algebra.adjoin R' (algebraMap S S' '' s) = ⊤ := by
  have := h.symm
  -- `S'` is `R' ⊗[R] S`, which is generated by the elements `1 ⊗ x` for `x ∈ s`.
  have he : ⇑(equiv R R' S S') ∘ ((1 : R') ⊗ₜ[R] ·) = algebraMap S S' :=
    funext fun _ ↦ by simp [equiv_tmul]
  rw [← he, Set.image_comp, ← AlgEquiv.coe_toAlgHom, ← AlgHom.map_adjoin,
    Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := R') s hs, Algebra.map_top,
    AlgHom.range_eq_top]
  exact (equiv R R' S S').surjective

/-- Generation in degrees `0` and `1` passes to the pushout along a graded ring homomorphism: if
`S` is generated over `R` by its homogeneous elements of degrees `0` and `1`, and `S → S'`
underlies a graded ring homomorphism, then `S'` is generated over `R'` by its homogeneous elements
of degrees `0` and `1`. -/
theorem adjoin_zero_union_one_eq_top {σ τ : Type*} [SetLike σ S] [SetLike τ S'] {𝒜 : ℕ → σ}
    {ℬ : ℕ → τ} (φ : 𝒜 →+*ᵍ ℬ) (hφ : ∀ x, φ x = algebraMap S S' x)
    (hs : Algebra.adjoin R ((𝒜 0 : Set S) ∪ 𝒜 1) = ⊤) :
    Algebra.adjoin R' ((ℬ 0 : Set S') ∪ ℬ 1) = ⊤ := by
  refine top_unique ((adjoin_image_eq_top hs).ge.trans (Algebra.adjoin_mono ?_))
  rintro _ ⟨y, hy, rfl⟩
  rw [← hφ]
  exact hy.imp φ.map_mem φ.map_mem

variable (R S R' S') in
/-- Let `S'` be the pushout of `S` and `R'` over `R`, and let `g` act on `S` over `R`. Under the
identification of `S'` with `S ⊗[R] R'`, the action of `g` on the scalar factor is the endomorphism
of `S'` which is the identity on `R'` and `g` on `S`. -/
theorem equiv_smul {G : Type*} [Monoid G] [DistribMulAction G S] [SMulCommClass R G S] {g : G}
    {φ : S' →+* S'} (hR' : ∀ r, φ (algebraMap R' S' r) = algebraMap R' S' r)
    (hS : ∀ s, φ (algebraMap S S' s) = algebraMap S S' (g • s)) (x : S ⊗[R] R') :
    equiv R S R' S' (g • x) = φ (equiv R S R' S' x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s r => simp [TensorProduct.smul_tmul', equiv_tmul, hR', hS]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

section Subalgebra

variable (S S') in
/-- For a subalgebra `A` of `R'`, the `S`-algebra homomorphism `S ⊗[R] A → S'` into the pushout
`S' = S ⊗[R] R'`. -/
noncomputable def tensorSubalgebraHom (A : Subalgebra R R') : S ⊗[R] A →ₐ[S] S' :=
  (equiv R S R' S').toAlgHom.comp (Algebra.TensorProduct.map (.id S S) A.val)

/-- `tensorSubalgebraHom S S' A` sends `s ⊗ a` to the product of the images of `s` and `a`. -/
@[simp]
theorem tensorSubalgebraHom_tmul (A : Subalgebra R R') (s : S) (a : A) :
    tensorSubalgebraHom S S' A (s ⊗ₜ a) = algebraMap S S' s * algebraMap R' S' a := by
  simp [tensorSubalgebraHom, equiv_tmul]

/-- If `S` is flat over `R`, then `S ⊗[R] A → S'` is injective for every subalgebra `A` of `R'`. -/
theorem tensorSubalgebraHom_injective [Module.Flat R S] (A : Subalgebra R R') :
    Function.Injective (tensorSubalgebraHom S S' A) := by
  have hA : ⇑(Algebra.TensorProduct.map (.id S S) A.val) = A.val.toLinearMap.lTensor S :=
    funext fun x ↦ by induction x <;> simp_all
  rw [tensorSubalgebraHom, AlgHom.coe_comp, hA]
  exact (equiv R S R' S').injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective)

variable (R S R') in
/-- Every finite subset of the pushout `S' = S ⊗[R] R'` comes from `S ⊗[R] A` for a finitely
generated subalgebra `A` of `R'`. -/
theorem exists_fg_subset_range_tensorSubalgebraHom (T : Finset S') :
    ∃ A : Subalgebra R R', A.FG ∧ (T : Set S') ⊆ (tensorSubalgebraHom S S' A).range := by
  classical
  have hT : (T : Set S') ⊆ Submodule.span S (algebraMap R' S' '' Set.univ) := by
    rw [Set.image_univ]
    exact fun x _ ↦ h.out.span_range_eq_top.ge trivial
  obtain ⟨t, ht, hTt⟩ := Submodule.subset_span_finite_of_subset_span hT
  obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 ht
  refine ⟨Algebra.adjoin R t, ⟨t, rfl⟩, hTt.trans ?_⟩
  refine Submodule.span_le (p := (tensorSubalgebraHom S S' _).range.toSubmodule).2 ?_
  rw [Finset.coe_image]
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨1 ⊗ₜ ⟨a, Algebra.subset_adjoin ha⟩, by simp⟩

end Subalgebra

end CommSemiring

section Tower

variable {R S R' S' : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring R'] [CommSemiring S']
  [Algebra R S] [Algebra R R'] [Algebra R' S'] [Algebra R S'] [Algebra S S']
  [IsScalarTower R R' S'] [IsScalarTower R S S'] [h : IsPushout R R' S S']

variable (R S R' S') in
include h in
/-- **Pushouts in a tower.** Let `T` be an `S`-algebra, let `S'` be `R' ⊗[R] S`, and let `T'` be
`R' ⊗[R] T`. Then `T'` is an `S'`-algebra, compatibly with its structures over `R'` and `T`, and it
is the pushout `S' ⊗[S] T`. -/
theorem exists_algebra_isPushout_of_tower (T T' : Type*) [CommSemiring T] [CommSemiring T']
    [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra R' T'] [Algebra R T'] [Algebra T T']
    [IsScalarTower R R' T'] [IsScalarTower R T T'] [IsPushout R R' T T'] :
    ∃ (_ : Algebra S T') (_ : Algebra S' T') (_ : IsScalarTower S T T')
      (_ : IsScalarTower S S' T'), IsScalarTower R' S' T' ∧ IsPushout S S' T T' := by
  have : IsPushout R S R' S' := h.symm
  have : IsPushout R T R' T' := .symm ‹_›
  let := ((algebraMap T T').comp (algebraMap S T)).toAlgebra
  have : IsScalarTower S T T' := .of_algebraMap_eq' rfl
  have : IsScalarTower R S T' := .to₁₂₄ R S T T'
  let g : S' →ₐ[R'] T' := lift R' (IsScalarTower.toAlgHom R S T')
  let := g.toRingHom.toAlgebra
  have : IsScalarTower R' S' T' := .of_algebraMap_eq' g.comp_algebraMap.symm
  have : IsScalarTower S S' T' := .of_algebraMap_eq fun x ↦
    (lift_algebraMap (R' := R') (IsScalarTower.toAlgHom R S T') x).symm
  have : IsScalarTower R S' T' := .to₁₃₄ R R' S' T'
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    .symm ((IsPushout.comp_iff R S R' S').1 ‹_›)⟩

variable (R S R' S') in
include h in
/-- **Base change of a pushout.** Let `S'` be the pushout `R' ⊗[R] S`, and let `C` be an
`R'`-algebra. Then `C ⊗[R'] S'` is an `S`-algebra by `s ↦ 1 ⊗ s`, and it is the pushout
`C ⊗[R] S`. For `C` the residue field of a prime of `R'`, this describes the fibre of `S'` there. -/
theorem exists_algebra_tensorProduct_isPushout (C : Type*) [CommSemiring C] [Algebra R' C]
    [Algebra R C] [IsScalarTower R R' C] :
    ∃ (_ : Algebra S (C ⊗[R'] S')) (_ : IsScalarTower R S (C ⊗[R'] S')),
      (∀ s, algebraMap S (C ⊗[R'] S') s = 1 ⊗ₜ algebraMap S S' s) ∧
        IsPushout R C S (C ⊗[R'] S') := by
  let := Algebra.TensorProduct.rightAlgebra (R := R') (A := C) (B := S')
  let := ((algebraMap S' (C ⊗[R'] S')).comp (algebraMap S S')).toAlgebra
  have : IsScalarTower S S' (C ⊗[R'] S') := .of_algebraMap_eq' rfl
  have : IsScalarTower R S' (C ⊗[R'] S') := .to₁₃₄ R R' S' _
  have : IsScalarTower R S (C ⊗[R'] S') := .to₁₂₄ R S S' _
  exact ⟨inferInstance, inferInstance, fun _ ↦ rfl,
    (IsPushout.comp_iff R R' S S').2 inferInstance⟩

end Tower

section CommRing

variable {R S R' S' : Type*} [CommRing R] [CommRing S] [CommRing R'] [CommRing S'] [Algebra R S]
  [Algebra R R'] [Algebra R' S'] [Algebra R S'] [Algebra S S'] [IsScalarTower R R' S']
  [IsScalarTower R S S'] [IsPushout R S R' S']

variable (R S R' S') in
/-- Finite presentation is stable under pushout: if `S` is a finitely presented `R`-algebra, then
the pushout `S'` is a finitely presented `R'`-algebra. -/
theorem _root_.Algebra.FinitePresentation.of_isPushout [FinitePresentation R S] :
    FinitePresentation R' S' := by
  have := IsPushout.symm (inferInstance : IsPushout R S R' S')
  exact FinitePresentation.equiv (IsPushout.equiv R R' S S')

variable (R S R' S') in
/-- Formal unramifiedness is stable under pushout: if `S` is a formally unramified `R`-algebra, then
the pushout `S'` is a formally unramified `R'`-algebra. -/
theorem _root_.Algebra.FormallyUnramified.of_isPushout [FormallyUnramified R S] :
    FormallyUnramified R' S' := by
  have := IsPushout.symm (inferInstance : IsPushout R S R' S')
  exact FormallyUnramified.of_equiv (IsPushout.equiv R R' S S')

end CommRing

section CancelBaseChange

variable {R S R' S' : Type*} [CommSemiring R] [CommSemiring S] [CommRing R'] [CommRing S']
  [Algebra R S] [Algebra R R'] [Algebra R' S'] [Algebra R S'] [Algebra S S']
  [IsScalarTower R R' S'] [IsScalarTower R S S'] [IsPushout R S R' S']

variable (S') in
/-- The isomorphism `S ⊗[R] T ≃ₐ[S] S' ⊗[R'] T` is natural in the `R'`-algebra `T`. -/
theorem cancelBaseChangeAlg_symm_lTensor {T T' : Type*} [CommRing T] [Algebra R' T]
    [Algebra R T] [IsScalarTower R R' T] [CommRing T'] [Algebra R' T'] [Algebra R T']
    [IsScalarTower R R' T'] (g : T →ₐ[R'] T') (z : S ⊗[R] T) :
    (cancelBaseChangeAlg R S R' S' T').symm
        (Algebra.TensorProduct.lTensor (S := S) S (g.restrictScalars R) z) =
      Algebra.TensorProduct.lTensor (S := S') S' g ((cancelBaseChangeAlg R S R' S' T).symm z) := by
  induction z <;> simp [*]

/-- The map `S ⊗[R] R → S ⊗[R] R' ≃ S' ⊗[R'] R'` induced by `R → R'` is `S → S'`, under the unitors
`S ⊗[R] R ≃ S` and `S' ⊗[R'] R' ≃ S'`. -/
theorem rid_cancelBaseChangeAlg_symm_lTensor_ofId (z : S ⊗[R] R) :
    Algebra.TensorProduct.rid R' S' S' ((cancelBaseChangeAlg R S R' S' R').symm
      (Algebra.TensorProduct.lTensor (S := S) S (Algebra.ofId R R') z)) =
      algebraMap S S' (Algebra.TensorProduct.rid R S S z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b r => simp [Algebra.ofId_apply, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]

end CancelBaseChange

section BaseChangeEquiv

variable (R S T S' : Type*) {R' : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
  [CommSemiring R'] [CommSemiring S'] [Algebra R S] [Algebra R T] [Algebra S T]
  [IsScalarTower R S T] [Algebra R R'] [Algebra S S'] [Algebra R' S'] [Algebra R S']
  [IsScalarTower R S S'] [IsScalarTower R R' S'] [IsPushout R S R' S']

/-- If `S'` is the base change of `R'` from `R` to `S`, then `T ⊗[R] R' ≃ T ⊗[S] S'` for every
`S`-algebra `T`, by `t ⊗ a ↦ t ⊗ a`. -/
noncomputable def baseChangeEquiv : T ⊗[R] R' ≃ₐ[T] T ⊗[S] S' :=
  (Algebra.TensorProduct.cancelBaseChange R S T T R').symm.trans
    (Algebra.TensorProduct.congr .refl (equiv R S R' S'))

@[simp]
theorem baseChangeEquiv_tmul (t : T) (a : R') :
    baseChangeEquiv R S T S' (t ⊗ₜ a) = t ⊗ₜ algebraMap R' S' a := by
  simp [baseChangeEquiv, equiv_tmul]

@[simp]
theorem baseChangeEquiv_symm_tmul (t : T) (a : R') :
    (baseChangeEquiv R S T S').symm (t ⊗ₜ algebraMap R' S' a) = t ⊗ₜ a := by
  rw [AlgEquiv.symm_apply_eq, baseChangeEquiv_tmul]

end BaseChangeEquiv

section CancelBaseChangeSemiring

variable (R S R' S' M : Type*) [CommSemiring R] [CommSemiring S] [CommSemiring R']
  [CommSemiring S'] [Algebra R S] [Algebra R R'] [Algebra R' S'] [Algebra R S'] [Algebra S S']
  [IsScalarTower R R' S'] [IsScalarTower R S S'] [IsPushout R S R' S']
  [AddCommMonoid M] [Module R M] [Module R' M] [IsScalarTower R R' M]

/-- If `S'` is the pushout of `S` and `R'` over `R`, then `S' ⊗[R'] M ≃ₗ[S] S ⊗[R] M` for any
`R'`-module `M`. This is the semiring version of `Algebra.IsPushout.cancelBaseChange`. -/
noncomputable def cancelBaseChangeₛ : S' ⊗[R'] M ≃ₗ[S] S ⊗[R] M := by
  have : IsPushout R R' S S' := IsPushout.symm inferInstance
  let eAux : S' ⊗[R'] M ≃ₗ[R] S ⊗[R] M :=
    (TensorProduct.AlgebraTensorModule.congr (equiv R R' S S').toLinearEquiv.symm
      (LinearEquiv.refl R' M)).restrictScalars R ≪≫ₗ
      TensorProduct.cancelBaseChangeLeft R R' S M
  exact LinearEquiv.symm <| AddEquiv.toLinearEquiv eAux.symm fun s x ↦ by
    induction x with
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul s' m => simp [eAux, equiv_tmul, Algebra.smul_def, TensorProduct.smul_tmul']

@[simp]
theorem cancelBaseChangeₛ_symm_tmul (s : S) (m : M) :
    (cancelBaseChangeₛ R S R' S' M).symm (s ⊗ₜ m) = algebraMap S S' s ⊗ₜ m := by
  simp [cancelBaseChangeₛ, equiv_tmul]

@[simp]
theorem cancelBaseChangeₛ_algebraMap_tmul (s : S) (m : M) :
    cancelBaseChangeₛ R S R' S' M (algebraMap S S' s ⊗ₜ m) = s ⊗ₜ m := by
  rw [← cancelBaseChangeₛ_symm_tmul R S R' S' M, LinearEquiv.apply_symm_apply]

@[simp]
theorem cancelBaseChangeₛ_tmul (m : M) :
    cancelBaseChangeₛ R S R' S' M (1 ⊗ₜ m) = 1 ⊗ₜ m := by
  simpa only [map_one] using cancelBaseChangeₛ_algebraMap_tmul R S R' S' M 1 m

end CancelBaseChangeSemiring

/-- Let `S'` be the pushout of `S` and `R'` over `R`, and let `D` be an `R'`-algebra, not
necessarily commutative. Then `D → S' ⊗[R'] D`, `d ↦ 1 ⊗ d`, exhibits `S' ⊗[R'] D` as the base
change of `D` along `R → S`. -/
theorem isBaseChange_includeRight (R S R' S' D : Type*) [CommSemiring R] [CommSemiring S]
    [CommRing R'] [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra R' S'] [Algebra R S']
    [Algebra S S'] [IsScalarTower R R' S'] [IsScalarTower R S S'] [IsPushout R S R' S'] [Ring D]
    [Algebra R' D] [Algebra R D] [IsScalarTower R R' D] :
    IsBaseChange S ((Algebra.TensorProduct.includeRight : D →ₐ[R'] S' ⊗[R'] D).restrictScalars
      R).toLinearMap :=
  have : IsPushout R R' S S' := .symm inferInstance
  (TensorProduct.isBaseChange R' D S').restrictScalars_of_isPushout

end Algebra.IsPushout
