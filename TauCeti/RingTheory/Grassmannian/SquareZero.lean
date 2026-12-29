/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.RingTheory.Grassmannian.Basic

import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.TrivSqZeroExt.TensorProduct
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Points of the Grassmannian over a trivial square-zero extension

Let `A` be a commutative `R`-algebra, `I` an `A`-module and `N` a point of `G(k, A ⊗[R] M; A)`,
with quotient `Q = (A ⊗[R] M) ⧸ N`. The points of the Grassmannian of `M` over the square-zero
extension `A ⊕ I` which reduce to `N` modulo `I` are the `A`-linear maps `N → I ⊗[A] Q`. The map
`φ` corresponds to the submodule of all `v + t` with `v ∈ N`, `t ∈ I ⊗[R] M` and `φ v = [t]`,
where `[t]` is the image of `t` in `I ⊗[A] Q`.

No finiteness is assumed of `M` or `I`.

## Main definitions

* `Module.Grassmannian.squareZeroLift`: the deformation of `N` along `φ : N → I ⊗[A] Q`.
* `Module.Grassmannian.squareZeroLiftEquiv`: linear maps `N → I ⊗[A] Q` are the points over
  `A ⊕ I` reducing to `N`.

## Main results

* `Module.Grassmannian.inl_add_inr_mem_squareZeroLift`: membership in the deformation along `φ`.
* `Module.Grassmannian.map_squareZeroLift_eq`: compatibility with a change of the algebra `A` and
  the module `I`.
* `Module.Grassmannian.map_trivSqZeroExtMap_squareZeroLift`: naturality in `I`.
* `Module.Grassmannian.map_trivSqZeroExtMap_coprod_squareZeroLift`: the images of the deformation
  over `A ⊕ (I × J)` with given components.

## References

* A. Grothendieck and J. A. Dieudonné, *Éléments de géométrie algébrique I*, Springer, 1971,
  (9.7.5), for the Grassmannian of quotients.
* M. Demazure, *Fibrés tangents – Algèbres de Lie*, SGA 3 I, Springer, 1970, Exposé II,
  Definitions 3.1 and 3.2, for the tangent functor and its fiber for finite free coefficients.
-/

public section

universe u v w

open TensorProduct TrivSqZeroExt

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}
  {A : Type w} [CommRing A] [Algebra R A]

variable {I : Type w} [AddCommGroup I] [Module A I] [Module Aᵐᵒᵖ I] [IsCentralScalar A I]
  [Module R I] [IsScalarTower R A I]

section Lift

variable (N : G(k, A ⊗[R] M; A))

-- The components of `(A ⊕ I) ⊗[A] Q` in `Q` and in `I ⊗[A] Q`, and the inclusion of `I ⊗[A] Q`.
local notation "fstQ" x:max =>
  TensorProduct.lid A _ (LinearMap.rTensor _ (AlgHom.toLinearMap (fstHom A A I)) x)
local notation "sndQ" => LinearMap.rTensor _ (sndHom A I)
local notation "inrQ" => LinearMap.rTensor _ (inrHom A I)

/-- The quotient map of the deformation of `N` along the restriction of `Φ` to `N`. It sends `1 ⊗ m`
to `1 ⊗ [1 ⊗ m] - Φ (1 ⊗ m)`. -/
private noncomputable def liftMap (Φ : A ⊗[R] M →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) :
    TrivSqZeroExt A I ⊗[R] M →ₗ[TrivSqZeroExt A I]
      TrivSqZeroExt A I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule) :=
  baseChangeMkQ (TrivSqZeroExt A I) N.toSubmodule -
    ((inrQ ∘ₗ Φ).liftBaseChange (TrivSqZeroExt A I)) ∘ₗ
      (AlgebraTensorModule.cancelBaseChange R A (TrivSqZeroExt A I) (TrivSqZeroExt A I)
        M).symm.toLinearMap

variable {N}

private theorem liftMap_tmul (Φ : A ⊗[R] M →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule))
    (b : TrivSqZeroExt A I) (m : M) : liftMap N Φ (b ⊗ₜ m) =
      b • (1 ⊗ₜ Submodule.Quotient.mk (1 ⊗ₜ m) - inrQ (Φ (1 ⊗ₜ m))) := by
  simp [liftMap, smul_sub, smul_tmul']

private theorem fstQ_liftMap (Φ : A ⊗[R] M →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule))
    (w : TrivSqZeroExt A I ⊗[R] M) :
    fstQ (liftMap N Φ w) = N.toSubmodule.mkQ ((fstHom R A I).toLinearMap.rTensor M w) := by
  induction w with
  | tmul b m =>
    simp [liftMap_tmul, ← Submodule.Quotient.mk_smul, smul_tmul']
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem sndQ_liftMap (Φ : A ⊗[R] M →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule))
    (w : TrivSqZeroExt A I ⊗[R] M) :
    sndQ (liftMap N Φ w) =
      coeffMkQ I N.toSubmodule (((sndHom A I).restrictScalars R).rTensor M w) -
        Φ ((fstHom R A I).toLinearMap.rTensor M w) := by
  induction w with
  | tmul b m =>
    rw [liftMap_tmul, rTensor_sndHom_smul_eq_add_tmul_lid]
    simp [TensorProduct.tmul_eq_smul_one_tmul b.fst m, sub_eq_neg_add]
  | add x y hx hy => simp only [map_add, hx, hy]; abel

private theorem mem_ker_liftMap (Φ : A ⊗[R] M →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule))
    (w : TrivSqZeroExt A I ⊗[R] M) :
    w ∈ LinearMap.ker (liftMap N Φ) ↔
      (fstHom R A I).toLinearMap.rTensor M w ∈ N.toSubmodule ∧
        Φ ((fstHom R A I).toLinearMap.rTensor M w) =
          coeffMkQ I N.toSubmodule (((sndHom A I).restrictScalars R).rTensor M w) := by
  rw [LinearMap.mem_ker, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
    ← fstQ_liftMap Φ w]
  rw [eq_comm (a := Φ _), ← sub_eq_zero (a := coeffMkQ _ _ _), ← sndQ_liftMap]
  exact ⟨fun h ↦ by simp [h], fun h ↦
    rTensor_ext ((TensorProduct.lid A _).injective (by rw [h.1, map_zero, map_zero]))
      (by rw [LinearMap.restrictScalars_self, h.2, map_zero])⟩

private theorem liftMap_surjective
    (Φ : A ⊗[R] M →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) :
    Function.Surjective (liftMap N Φ) := fun x ↦ by
  obtain ⟨v, hv⟩ := N.toSubmodule.mkQ_surjective (fstQ x)
  obtain ⟨t, ht⟩ := coeffMkQ_surjective I N.toSubmodule (sndQ x + Φ v)
  refine ⟨(inlAlgHom R A I).toLinearMap.rTensor M v +
    ((inrHom A I).restrictScalars R).rTensor M t,
    rTensor_ext ((TensorProduct.lid A _).injective ?_) ?_⟩
  · rw [← hv, fstQ_liftMap]
    simp
  · rw [LinearMap.restrictScalars_self, sndQ_liftMap]
    simp [ht]

variable (N) in
/-- The deformation of `N` over `A ⊕ I` along an `A`-linear map `φ : N → I ⊗[A] Q`, where
`Q = (A ⊗[R] M) ⧸ N`. It consists of the `v + t` with `v ∈ N`, `t ∈ I ⊗[R] M` and `φ v = [t]`; see
`inl_add_inr_mem_squareZeroLift`. -/
noncomputable def squareZeroLift
    (φ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) :
    G(k, TrivSqZeroExt A I ⊗[R] M; TrivSqZeroExt A I) :=
  let Φ := (LinearMap.surjective_comp_subtype_of_isComplemented
    N.toSubmodule.isComplemented_of_projective_quotient φ).choose
  ofSurjective (liftMap N Φ) (liftMap_surjective Φ) fun p ↦ by
    rw [rankAtStalk_baseChange, N.rankAtStalk_eq]

/-- An element of `(A ⊕ I) ⊗[R] M` lies in the deformation of `N` along `φ` if and only if its first
component lies in `N` and is sent by `φ` to the class of its second component. -/
@[simp]
theorem mem_squareZeroLift {φ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)}
    {w : TrivSqZeroExt A I ⊗[R] M} :
    w ∈ (N.squareZeroLift φ).toSubmodule ↔
      ∃ h : (fstHom R A I).toLinearMap.rTensor M w ∈ N.toSubmodule,
        φ ⟨_, h⟩ =
          coeffMkQ I N.toSubmodule (((sndHom A I).restrictScalars R).rTensor M w) := by
  rw [squareZeroLift, toSubmodule_ofSurjective, mem_ker_liftMap, ← exists_prop]
  refine exists_congr fun h ↦ ?_
  rw [← LinearMap.congr_fun (LinearMap.surjective_comp_subtype_of_isComplemented
      N.toSubmodule.isComplemented_of_projective_quotient φ).choose_spec ⟨_, h⟩,
    LinearMap.comp_apply, Submodule.subtype_apply]

/-- The deformation of `N` along `φ` reduces to `N`. -/
@[simp]
theorem map_fstHom_squareZeroLift
    (φ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) :
    map (fstHom R A I) (N.squareZeroLift φ) = N := by
  refine eq_of_le ?_
  rw [map_toSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  exact (mem_squareZeroLift.mp hw).1

/-- An element `v + t`, with `v ∈ A ⊗[R] M` and `t ∈ I ⊗[R] M`, lies in the deformation of `N`
along `φ` if and only if `v ∈ N` and `φ v` is the class of `t`. -/
theorem inl_add_inr_mem_squareZeroLift
    {φ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)}
    {v : A ⊗[R] M} {t : I ⊗[R] M} :
    (inlAlgHom R A I).toLinearMap.rTensor M v + ((inrHom A I).restrictScalars R).rTensor M t ∈
        (N.squareZeroLift φ).toSubmodule ↔
      ∃ h : v ∈ N.toSubmodule, φ ⟨v, h⟩ = coeffMkQ I N.toSubmodule t := by
  simp only [mem_squareZeroLift, map_add, rTensor_fstHom_rTensor_inlAlgHom,
    rTensor_fstHom_rTensor_inrHom, rTensor_sndHom_rTensor_inlAlgHom, rTensor_sndHom_rTensor_inrHom,
    add_zero, zero_add]

/-- The deformation of `N` along `φ` determines `φ`. -/
theorem squareZeroLift_injective : Function.Injective (N.squareZeroLift (I := I)) := by
  intro φ ψ h
  refine LinearMap.ext fun n ↦ ?_
  obtain ⟨t, ht⟩ := coeffMkQ_surjective I N.toSubmodule (φ n)
  have hn := inl_add_inr_mem_squareZeroLift.mpr ⟨n.property, ht.symm⟩
  rw [h] at hn
  obtain ⟨_, hψ⟩ := inl_add_inr_mem_squareZeroLift.mp hn
  exact ht.symm.trans hψ.symm

/-- Two linear maps give the same deformation of `N` if and only if they are equal. -/
@[simp]
theorem squareZeroLift_inj {φ ψ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)} :
    N.squareZeroLift φ = N.squareZeroLift ψ ↔ φ = ψ :=
  squareZeroLift_injective.eq_iff

/-- Every point of `G(k, M)` over `A ⊕ I` reducing to `N` is `N.squareZeroLift φ` for some `φ`. -/
theorem exists_squareZeroLift_eq (N' : G(k, TrivSqZeroExt A I ⊗[R] M; TrivSqZeroExt A I))
    (h : map (fstHom R A I) N' = N) : ∃ φ, N.squareZeroLift φ = N' := by
  have hmem {w} (hw : w ∈ N'.toSubmodule) :
      (fstHom R A I).toLinearMap.rTensor M w ∈ N.toSubmodule := h ▸ rTensor_mem_map _ hw
  -- Let `A ⊕ I` act on `Q = (A ⊗[R] M) ⧸ N` through `A`. The quotient by `N'` is projective, so its
  -- reduction map to `Q` lifts along `(A ⊕ I) ⊗[A] Q → Q`.
  let := Module.compHom ((A ⊗[R] M) ⧸ N.toSubmodule) (fstHom A A I).toRingHom
  have hsmul (b : TrivSqZeroExt A I) (q : (A ⊗[R] M) ⧸ N.toSubmodule) : b • q = b.fst • q := rfl
  let p : TrivSqZeroExt A I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule) →ₗ[TrivSqZeroExt A I]
      (A ⊗[R] M) ⧸ N.toSubmodule :=
    { toFun x := fstQ x
      map_add' x y := by rw [map_add, map_add]
      map_smul' b x := by simp [hsmul] }
  have hp (x) : p x = fstQ x := rfl
  let red := p ∘ₗ liftMap N (I := I) 0
  have hred (w) : red w = N.toSubmodule.mkQ ((fstHom R A I).toLinearMap.rTensor M w) := by
    rw [LinearMap.comp_apply, hp, fstQ_liftMap]
  have hker : N'.toSubmodule ≤ LinearMap.ker red := fun w hw ↦ by
    rw [LinearMap.mem_ker, hred, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hmem hw
  obtain ⟨g', hg'⟩ := Module.projective_lifting_property p (N'.toSubmodule.liftQ red hker)
    fun q ↦ ⟨1 ⊗ₜ q, by simp [hp]⟩
  let g := g' ∘ₗ N'.toSubmodule.mkQ
  have hg (w) : fstQ (g w) = N.toSubmodule.mkQ ((fstHom R A I).toLinearMap.rTensor M w) := by
    have h := LinearMap.congr_fun hg' (N'.toSubmodule.mkQ w)
    rwa [LinearMap.comp_apply, hp, Submodule.mkQ_apply, Submodule.liftQ_apply, hred] at h
  have hginr (t : I ⊗[R] M) :
      sndQ (g (((inrHom A I).restrictScalars R).rTensor M t)) = coeffMkQ I N.toSubmodule t := by
    induction t with
    | tmul i m =>
      rw [LinearMap.rTensor_tmul, TensorProduct.tmul_eq_smul_one_tmul, map_smul,
        rTensor_sndHom_smul_eq_add_tmul_lid, hg]
      simp
    | add x y hx hy => simp only [map_add, hx, hy]
  -- `φ n` is minus the `I`-component of the image of `n` under `g`
  let Φ : A ⊗[R] M →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule) :=
    -(sndQ ∘ₗ g.restrictScalars A ∘ₗ
      AlgebraTensorModule.rTensor R M (inlAlgHom A A I).toLinearMap)
  have hΦ (v) : Φ v = -sndQ (g ((inlAlgHom R A I).toLinearMap.rTensor M v)) := by
    simp only [Φ, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      AlgebraTensorModule.coe_rTensor]
    have hinl : (inlAlgHom A A I).toLinearMap.restrictScalars R =
        (inlAlgHom R A I).toLinearMap := LinearMap.ext fun _ ↦ rfl
    rw [hinl]
  refine ⟨Φ ∘ₗ N.toSubmodule.subtype,
    Eq.symm (eq_of_le fun w hw ↦ mem_squareZeroLift.mpr ⟨hmem hw, ?_⟩)⟩
  have h0 : g w = 0 := by simp [g, (Submodule.Quotient.mk_eq_zero _).mpr hw]
  rw [← rTensor_inlAlgHom_fstHom_add_rTensor_inrHom_sndHom (R := R) w, map_add] at h0
  have := congrArg sndQ h0
  rw [map_add, hginr, map_zero, add_eq_zero_iff_neg_eq] at this
  rw [LinearMap.comp_apply, Submodule.subtype_apply, hΦ, this]

variable (N I) in
/-- The points of the Grassmannian over `A ⊕ I` which reduce to `N` are the `A`-linear maps
`N → I ⊗[A] Q`, where `Q = (A ⊗[R] M) ⧸ N`. -/
noncomputable def squareZeroLiftEquiv :
    (N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) ≃
      {N' : G(k, TrivSqZeroExt A I ⊗[R] M; TrivSqZeroExt A I) // map (fstHom R A I) N' = N} :=
  .ofBijective (fun φ ↦ ⟨N.squareZeroLift φ, map_fstHom_squareZeroLift φ⟩)
    ⟨fun _ _ h ↦ squareZeroLift_injective congr($(h).val), fun N' ↦
      (exists_squareZeroLift_eq N'.val N'.property).imp fun _ h ↦ Subtype.ext h⟩

/-- The point corresponding to `φ` is the deformation of `N` along `φ`. -/
@[simp]
theorem coe_squareZeroLiftEquiv_apply
    (φ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) :
    (squareZeroLiftEquiv I N φ).val = N.squareZeroLift φ :=
  (rfl)

/-- A point reducing to `N` is the deformation of `N` along its linear map. -/
@[simp]
theorem squareZeroLift_squareZeroLiftEquiv_symm
    (N' : {N' : G(k, TrivSqZeroExt A I ⊗[R] M; TrivSqZeroExt A I) // map (fstHom R A I) N' = N}) :
    N.squareZeroLift ((squareZeroLiftEquiv I N).symm N') = N'.val := by
  rw [← coe_squareZeroLiftEquiv_apply, Equiv.apply_symm_apply]

/-- The deformation of `N` along `0` is the constant one. -/
@[simp]
theorem squareZeroLift_zero : N.squareZeroLift (I := I) 0 = map (inlAlgHom R A I) N := by
  refine Eq.symm (eq_of_le ?_)
  rw [map_toSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  exact mem_squareZeroLift.mpr ⟨by rwa [rTensor_fstHom_rTensor_inlAlgHom], by simp⟩

end Lift

section Naturality

variable {J B : Type w} [CommRing B] [Algebra R B] [AddCommGroup J] [Module B J]
  [Module Bᵐᵒᵖ J] [IsCentralScalar B J] [Module R J] [IsScalarTower R B J]
  {N : G(k, A ⊗[R] M; A)}

/-- Let `F : A ⊕ I → B ⊕ J` be the map given by `f : A → B` and `g : I → J`, such as
`TrivSqZeroExt.map`, `AlgHom.dualNumberMap` or `AlgHom.trivSqZeroExtMapAlgHom`. If `φ` and `ψ` are
compatible with `f` and `g`, then `F` carries the deformation of `N` along `φ` to the deformation
along `ψ` of the point `N'` over `B`. Compatibility is checked on representatives of the values of
`φ`. -/
theorem map_squareZeroLift_eq {N' : G(k, B ⊗[R] M; B)} (f : A →ₐ[R] B) (g : I →ₗ[R] J)
    (F : TrivSqZeroExt A I →ₐ[R] TrivSqZeroExt B J) (hf : ∀ a, F (inl a) = inl (f a))
    (hg : ∀ i, F (inr i) = inr (g i))
    {φ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)}
    {ψ : N'.toSubmodule →ₗ[B] J ⊗[B] ((B ⊗[R] M) ⧸ N'.toSubmodule)}
    (h : ∀ (n : N.toSubmodule) (t : I ⊗[R] M), φ n = coeffMkQ I N.toSubmodule t →
      ∃ hn : f.toLinearMap.rTensor M n ∈ N'.toSubmodule,
        ψ ⟨_, hn⟩ = coeffMkQ J N'.toSubmodule (g.rTensor M t)) :
    map F (N.squareZeroLift φ) = N'.squareZeroLift ψ := by
  refine eq_of_le ?_
  rw [map_toSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨hv, hφ⟩ := mem_squareZeroLift.mp hw
  rw [SetLike.mem_coe, ← rTensor_inlAlgHom_fstHom_add_rTensor_inrHom_sndHom (R := R) w]
  generalize (fstHom R A I).toLinearMap.rTensor M w = v at *
  generalize ((sndHom A I).restrictScalars R).rTensor M w = t at *
  rw [map_add, rTensor_rTensor_inlAlgHom F.toLinearMap f.toLinearMap hf,
    rTensor_rTensor_inrHom F.toLinearMap g hg,
    inl_add_inr_mem_squareZeroLift]
  exact h ⟨v, hv⟩ t hφ

/-- The deformation of `N` along `φ` is natural in the module `I`. -/
theorem map_trivSqZeroExtMap_squareZeroLift {J : Type w} [AddCommGroup J] [Module A J]
    [Module Aᵐᵒᵖ J] [IsCentralScalar A J] [Module R J] [IsScalarTower R A J]
    (g : I →ₗ[A] J)
    (φ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) :
    map ((TrivSqZeroExt.map g).restrictScalars R) (N.squareZeroLift φ) =
      N.squareZeroLift (g.rTensor _ ∘ₗ φ) := by
  refine map_squareZeroLift_eq (.id R A) (g.restrictScalars R) _ (by simp) (by simp) ?_
  intro n t ht
  rw [AlgHom.toLinearMap_id, LinearMap.rTensor_id_apply]
  exact ⟨n.property, by rw [LinearMap.comp_apply, Subtype.coe_eta, ht, rTensor_coeffMkQ]⟩

/-- The deformation of `N` over `A ⊕ (I × J)` with components `φ` and `ψ` is carried by
`f : I → L` and `g : J → L` to the deformation along the sum of the images of `φ` and `ψ`. -/
theorem map_trivSqZeroExtMap_coprod_squareZeroLift {J L : Type w} [AddCommGroup J] [Module A J]
    [Module Aᵐᵒᵖ J] [IsCentralScalar A J] [Module R J] [IsScalarTower R A J] [AddCommGroup L]
    [Module A L] [Module Aᵐᵒᵖ L] [IsCentralScalar A L] [Module R L] [IsScalarTower R A L]
    (f : I →ₗ[A] L) (g : J →ₗ[A] L)
    (φ : N.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule))
    (ψ : N.toSubmodule →ₗ[A] J ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)) :
    map ((TrivSqZeroExt.map (f.coprod g)).restrictScalars R) (N.squareZeroLift
        ((LinearMap.inl A I J).rTensor _ ∘ₗ φ + (LinearMap.inr A I J).rTensor _ ∘ₗ ψ)) =
      N.squareZeroLift (f.rTensor _ ∘ₗ φ + g.rTensor _ ∘ₗ ψ) := by
  rw [map_trivSqZeroExtMap_squareZeroLift]
  congr 1
  ext n
  simp [← LinearMap.rTensor_comp_apply]

end Naturality

end Module.Grassmannian
