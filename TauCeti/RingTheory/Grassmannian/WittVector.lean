/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.WittVector
public import TauCeti.RingTheory.Grassmannian.SMulTop
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.RingTheory.Grassmannian.BaseChange
import TauCeti.RingTheory.TensorProduct.Pi
import TauCeti.RingTheory.WittVector.Quotient

/-!
# Grassmannians of the reduction of a Witt vector module

Let `p` be a prime, `R` a commutative ring and `Q` a module over the Witt vectors `W(R)`. For a
perfect `R`-algebra `S` of characteristic `p`, reduction modulo `p` identifies `W(S) ⧸ p` with `S`,
so the quotients of `(W(S) ⊗ Q) ⧸ p` which are finite projective of rank `k` over `W(S) ⧸ p` are the
quotients of `S ⊗ Q` which are finite projective of rank `k` over `S`. Here `W(R)` acts on `S`
through the zeroth Witt coordinate `W(R) → R`.

This file states the identification (`TauCeti.Grassmannian.wittReductionEquiv`) and describes both
sides by their kernels in `W(S) ⊗ Q`. The kernel in `W(S) ⊗ Q` of a quotient `g` of `S ⊗ Q` is the
preimage of the kernel of `g` under `W(S) ⊗ Q → S ⊗ Q`. Along a map `S → T` of perfect `R`-algebras
it goes to the kernel of the base change of `g`
(`TauCeti.Grassmannian.mem_span_rTensor_wittVector_image_iff`).

## Main declarations

* `TauCeti.Grassmannian.wittReductionEquiv`: points of the Grassmannian of `(W(S) ⊗ Q) ⧸ p` over
  `W(S) ⧸ p` as points of the Grassmannian of `Q` over `S`.
* `TauCeti.Grassmannian.rTensor_mem_wittReductionEquiv_iff`: its description by kernels.
* `TauCeti.Grassmannian.mem_span_rTensor_wittVector_image_iff`: base change of the kernels.
* `TauCeti.Grassmannian.wittReductionPiEquiv`: for a perfect `R`-algebra `S` with `p = 0`, points of
  the Grassmannian of `(W(S) ⧸ p)ᶥ` over `W(S) ⧸ p` as points of the Grassmannian of `Rᶥ` over `S`.
* `TauCeti.Grassmannian.mem_wittReductionPiEquiv_iff`: its description by the coordinatewise
  reduction `W(S) → S`.
-/

public section

open CategoryTheory TensorProduct CommAlgCat Module Module.Grassmannian TauCeti.CommAlgCat

universe v u

namespace TauCeti.Grassmannian

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] {k : ℕ} {Q : Type v} [AddCommGroup Q]
  [Module (WittVector p R) Q]

local notation "𝕎" => WittVector p

/-- **The Grassmannian modulo `p` of a Witt vector module.** For a perfect `R`-algebra `S` of
characteristic `p` and a `W(R)`-module `Q`, the points over `W(S) ⧸ p` of the Grassmannian of
`(W(S) ⊗ Q) ⧸ p` are the points over `S` of the Grassmannian of `Q`. The ideal `(p)` of `W(S)` is a
parameter `J`, since it occurs both as the extension of the ideal `(p)` of `W(R)` and as the span of
`p`. -/
noncomputable def wittReductionEquiv (S : PerfectFpAlgCat.{u} p R)
    (J : Ideal ((wittVector p R).obj S.obj))
    (hJ : (Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R) ((wittVector p R).obj S.obj)) = J) :
    G(k, ((wittVector p R).obj S.obj ⊗[𝕎 R] Q) ⧸ J •
        (⊤ : Submodule ((wittVector p R).obj S.obj) ((wittVector p R).obj S.obj ⊗[𝕎 R] Q));
        (wittVector p R).obj S.obj ⧸ J) ≃
      ((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ CommAlgCat.restrictScalars WittVector.constantCoeff ⋙
        functor (R := 𝕎 R) (M := Q) k).obj S :=
  hJ ▸ (reductionEquiv _).trans ((functor (R := 𝕎 R) (M := Q) k).mapIso
    ((wittVectorReductionIso p R).app S)).toEquiv

/-- For the extension of the ideal `(p)` of `W(R)`, the identification is reduction modulo `(p)`
followed by base change along `W(S) ⧸ p ≅ S`. -/
theorem wittReductionEquiv_rfl_apply {S : PerfectFpAlgCat.{u} p R}
    (y : G(k, ((wittVector p R).obj S.obj ⊗[𝕎 R] Q) ⧸
        (Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R) ((wittVector p R).obj S.obj)) •
        (⊤ : Submodule ((wittVector p R).obj S.obj) ((wittVector p R).obj S.obj ⊗[𝕎 R] Q));
        (wittVector p R).obj S.obj ⧸
          (Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R) ((wittVector p R).obj S.obj)))) :
    wittReductionEquiv S _ rfl y =
      map ((wittVectorReductionIso p R).hom.app S).hom (reductionEquiv _ y) :=
  (rfl)

/-- The kernel in `W(S) ⊗ Q` of `y` is the preimage of the kernel of `wittReductionEquiv y` under
`W(S) ⊗ Q → S ⊗ Q`. -/
theorem rTensor_mem_wittReductionEquiv_iff {S : PerfectFpAlgCat.{u} p R}
    {J : Ideal ((wittVector p R).obj S.obj)}
    (hJ : (Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R) ((wittVector p R).obj S.obj)) = J)
    {y : G(k, ((wittVector p R).obj S.obj ⊗[𝕎 R] Q) ⧸ J •
        (⊤ : Submodule ((wittVector p R).obj S.obj) ((wittVector p R).obj S.obj ⊗[𝕎 R] Q));
        (wittVector p R).obj S.obj ⧸ J)}
    {z : (wittVector p R).obj S.obj ⊗[𝕎 R] Q} :
    ((wittVectorConstantCoeff p R).app S.obj).hom.toLinearMap.rTensor Q z ∈
      (wittReductionEquiv S J hJ y).toSubmodule ↔ z ∈ y.comapMkQ := by
  subst hJ
  rw [wittReductionEquiv_rfl_apply, ← rTensor_mem_map_reductionEquiv_iff
    (ConcreteCategory.bijective_of_isIso ((wittVectorReductionIso p R).hom.app S)).1]
  -- The quotient map followed by `W(S) ⧸ p W(S) ≅ S` is the zeroth Witt coordinate.
  exact iff_of_eq (congrArg (fun f : (wittVector p R).obj S.obj →ₐ[𝕎 R]
      (CommAlgCat.restrictScalars (WittVector.constantCoeff : 𝕎 R →+* R)).obj S.obj ↦
      f.toLinearMap.rTensor Q z ∈ _) (wittVectorReductionIso_hom_app_hom_comp_mkₐ S).symm)

/-- The kernel in `W(S) ⊗ Q` of the point attached to a point `g` over `S` is the preimage of the
kernel of `g` under `W(S) ⊗ Q → S ⊗ Q`. -/
theorem mem_comapMkQ_wittReductionEquiv_symm_iff {S : PerfectFpAlgCat.{u} p R}
    {J : Ideal ((wittVector p R).obj S.obj)}
    (hJ : (Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R) ((wittVector p R).obj S.obj)) = J)
    {g : ((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙
      CommAlgCat.restrictScalars WittVector.constantCoeff ⋙
        functor (R := 𝕎 R) (M := Q) k).obj S} {z : (wittVector p R).obj S.obj ⊗[𝕎 R] Q} :
    z ∈ ((wittReductionEquiv S J hJ).symm g).comapMkQ ↔
      ((wittVectorConstantCoeff p R).app S.obj).hom.toLinearMap.rTensor Q z ∈ g.toSubmodule := by
  rw [← rTensor_mem_wittReductionEquiv_iff hJ, Equiv.apply_symm_apply]

/-- **Base change of kernels.** Let `φ : S ⟶ T` be a map of perfect `R`-algebras and `g` a point of
the Grassmannian of `Q` over `S`, with kernel `K` in `W(S) ⊗ Q`. The `W(T)`-span of the image of `K`
is the kernel in `W(T) ⊗ Q` of the base change of `g` to `T`. -/
theorem mem_span_rTensor_wittVector_image_iff {S T : PerfectFpAlgCat.{u} p R}
    {g : ((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙
      CommAlgCat.restrictScalars WittVector.constantCoeff ⋙
        functor (R := 𝕎 R) (M := Q) k).obj S}
    {K : Set ((wittVector p R).obj S.obj ⊗[𝕎 R] Q)}
    (hK : ∀ z, z ∈ K ↔ ((wittVectorConstantCoeff p R).app S.obj).hom.toLinearMap.rTensor Q z ∈
      g.toSubmodule) (φ : S ⟶ T) {z : (wittVector p R).obj T.obj ⊗[𝕎 R] Q} :
    z ∈ Submodule.span ((wittVector p R).obj T.obj)
        (((wittVector p R).map φ.hom).hom.toLinearMap.rTensor Q '' K) ↔
      ((wittVectorConstantCoeff p R).app T.obj).hom.toLinearMap.rTensor Q z ∈
        (((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙
          CommAlgCat.restrictScalars WittVector.constantCoeff ⋙
            functor (R := 𝕎 R) (M := Q) k).map φ g).toSubmodule := by
  obtain rfl : K = {z | _} := Set.ext hK
  refine mem_span_rTensor_image_iff
    (congrArg Hom.hom ((wittVectorConstantCoeff p R).naturality φ.hom))
    (wittVectorConstantCoeff_app_hom_surjective p S.obj) ?_ g
  have hp : (p : (wittVector p R).obj S.obj) ∈
      RingHom.ker ((wittVectorConstantCoeff p R).app S.obj).hom.toRingHom := by
    rw [RingHom.mem_ker, map_natCast]
    exact S.property.natCast_eq_zero
  intro y hy
  have hy : y ∈ RingHom.ker (WittVector.constantCoeff : 𝕎 T.obj →+* T.obj) :=
    RingHom.mem_ker.2 <|
      (wittVectorConstantCoeff_app_hom_apply p T.obj y).symm.trans (RingHom.mem_ker.1 hy)
  rw [ker_constantCoeff_eq_map_span T.property, Ideal.map_span_natCast] at hy
  refine (Ideal.span_singleton_le_iff_mem _).2 ?_ hy
  exact map_natCast ((wittVector p R).map φ.hom).hom.toRingHom p ▸ Ideal.mem_map_of_mem _ hp

section Pi

variable {S : Type u} [CommRing S] [Algebra R S] [PerfectRing S p] (hS : (p : S) = 0)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Grassmannian modulo `p` of a power of the Witt vectors.** For a perfect ring `S` with
`p = 0`, the points over `W(S) ⧸ p` of the Grassmannian of `(W(S) ⧸ p)ᶥ` are the points over `S` of
the Grassmannian of `S ⊗ Rᶥ`, for any `R`-algebra structure on `S`. The comparison goes through the
extensions of scalars of `ℤᶥ`, so the `R`-algebra structure of `S` need not be transported to
`W(S) ⧸ p`. -/
noncomputable def wittReductionPiEquiv :
    G(k, ι → 𝕎 S ⧸ Ideal.span {(p : 𝕎 S)}; 𝕎 S ⧸ Ideal.span {(p : 𝕎 S)}) ≃
      G(k, S ⊗[R] (ι → R); S) :=
  ((TensorProduct.piScalarRight ℤ _ _ ι).symm.grassmannianCongr.trans
    (mapEquiv (WittVector.quotientPEquivOfNatCastEqZero hS).toIntAlgEquiv)).trans
    ((IsBaseChange.finitePow ι (.linearMap ℤ R)).grassmannianEquiv S).symm

/-- `wittReductionPiEquiv` is given by the coordinatewise reduction `W(S) → S`. -/
theorem mem_wittReductionPiEquiv_iff
    {N : G(k, ι → 𝕎 S ⧸ Ideal.span {(p : 𝕎 S)}; 𝕎 S ⧸ Ideal.span {(p : 𝕎 S)})}
    {z : S ⊗[R] (ι → R)} {x : ι → 𝕎 S}
    (hz : TensorProduct.piScalarRight R S S ι z = fun i ↦ (x i).coeff 0) :
    z ∈ (wittReductionPiEquiv hS N).toSubmodule ↔
      (fun i ↦ Ideal.Quotient.mk _ (x i)) ∈ N.toSubmodule := by
  let Q := 𝕎 S ⧸ Ideal.span {(p : 𝕎 S)}
  let e : Q ≃ₐ[ℤ] S := (WittVector.quotientPEquivOfNatCastEqZero hS).toIntAlgEquiv
  let hf := IsBaseChange.finitePow ι (.linearMap ℤ R)
  let N' := (TensorProduct.piScalarRight ℤ Q Q ι).symm.grassmannianCongr N
  -- Under `S ⊗[R] Rᶥ ≃ S ⊗[ℤ] ℤᶥ`, the point `wittReductionPiEquiv hS N` is the base change of `N'`
  -- along the isomorphism `e`.
  have hN : hf.grassmannianEquiv S (wittReductionPiEquiv hS N) = map e.toAlgHom N' := by
    rw [wittReductionPiEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.trans_apply,
      mapEquiv_apply]
  have hz' : hf.cancelBaseChange S S z = e.toAlgHom.toLinearMap.rTensor (ι → ℤ)
      ((TensorProduct.piScalarRight ℤ Q Q ι).symm fun i ↦ Ideal.Quotient.mk _ (x i)) := by
    apply (TensorProduct.piScalarRight ℤ S S ι).injective
    rw [IsBaseChange.piScalarRight_cancelBaseChange, hz,
      TensorProduct.piScalarRight_rTensor Q, LinearEquiv.apply_symm_apply]
    exact funext fun i ↦ (WittVector.quotientPEquivOfNatCastEqZero_mk hS (x i)).symm
  rw [← (hf.cancelBaseChange S S).symm_apply_apply z, ← Submodule.mem_map_equiv,
    ← IsBaseChange.toSubmodule_grassmannianEquiv, hN, hz',
    rTensor_mem_map_iff_of_injective e.injective,
    LinearEquiv.toSubmodule_grassmannianCongr_apply, Submodule.mem_map_equiv,
    LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]

end Pi

end TauCeti.Grassmannian
