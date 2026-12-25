/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.LinearAlgebra.TensorProduct.Along
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Semilinear maps that exhibit a base change

Let `σ : R →+* S` be a homomorphism of commutative semirings, `M` an `R`-module and `N` an
`S`-module. A `σ`-semilinear map `f : M →ₛₗ[σ] N` has a linearization
`TauCeti.TensorAlong.lift f : TauCeti.TensorAlong σ M →ₗ[S] N`, `s ⊗ m ↦ s • f m`. This file
names the condition that this linearization is bijective (`LinearMap.IsSemilinearBaseChange`),
that is, that `f` exhibits `N` as the base change of `M` along `σ`, and records the resulting
universal property and functoriality for arbitrary target modules `N`.

Working over `TauCeti.TensorAlong` keeps `σ.toAlgebra` local so that `S = R` with a non-identity
endomorphism `σ` (such as Frobenius) does not compete with `Algebra.id`. This is the semilinear
analogue of Mathlib's `IsBaseChange` (`Mathlib.RingTheory.IsTensorProduct`, Andrew Yang), whose
API it follows; `LinearMap.isSemilinearBaseChange_iff_isBaseChange` identifies the two when
`σ = algebraMap R S`, and `of_lift_unique` reduces to `IsBaseChange.of_lift_unique` through it.

## Main definitions

* `LinearMap.IsSemilinearBaseChange`: `TauCeti.TensorAlong.lift f` is bijective.
* `LinearMap.IsSemilinearBaseChange.equiv`: the `S`-linear equivalence
  `TauCeti.TensorAlong σ M ≃ₗ[S] N`.
* `LinearMap.IsSemilinearBaseChange.lift`: the `S`-linear map out of `N` induced by a semilinear
  map out of `M`.
* `LinearMap.IsSemilinearBaseChange.map`: the base change of an `R`-linear map.

## Main results

* `LinearMap.isSemilinearBaseChange_iff_isBaseChange`: equivalence with Mathlib's `IsBaseChange`
  when `σ = algebraMap R S`.
* `LinearMap.IsSemilinearBaseChange.of_lift_unique`: universal-property constructor.
* `TauCeti.TensorAlong.isSemilinearBaseChange_includeRight`: the canonical base change
  `m ↦ 1 ⊗ m` into `TauCeti.TensorAlong σ M`.
* `LinearMap.IsSemilinearBaseChange.hom_ext`, `map_id`, `map_comp`: uniqueness and functoriality.
* `LinearEquiv.isSemilinearBaseChange`: a semilinear equivalence along a ring isomorphism is a
  base change.

## References

* A. Yang, `Mathlib.RingTheory.IsTensorProduct` (`IsBaseChange` API).
-/

public section

namespace LinearMap

universe uR uS uM uN uP

variable {R : Type uR} {S : Type uS} [CommSemiring R] [CommSemiring S] {σ : R →+* S}
  {M : Type uM} {N : Type uN} {P : Type uP} [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module S N] [AddCommMonoid P] [Module S P]

/-- A `σ`-semilinear map `f : M →ₛₗ[σ] N` exhibits `N` as the base change of `M` along `σ` if its
linearization `TauCeti.TensorAlong.lift f : S ⊗[R, σ] M →ₗ[S] N`, `s ⊗ m ↦ s • f m`, is
bijective. -/
def IsSemilinearBaseChange (f : M →ₛₗ[σ] N) : Prop :=
  Function.Bijective (TauCeti.TensorAlong.lift f)

/-- Unfolding of `LinearMap.IsSemilinearBaseChange`. -/
theorem isSemilinearBaseChange_iff (f : M →ₛₗ[σ] N) :
    f.IsSemilinearBaseChange ↔ Function.Bijective (TauCeti.TensorAlong.lift f) :=
  Iff.rfl

/-- When `S` is an `R`-algebra and `N` is an `S`-module with compatible `R`-action, an
`algebraMap R S`-semilinear map `f : M →ₛₗ[algebraMap R S] N` exhibits `N` as a semilinear base
change of `M` if and only if the underlying `R`-linear map `fR : M →ₗ[R] N` satisfies Mathlib's
`IsBaseChange S`. -/
theorem isSemilinearBaseChange_iff_isBaseChange [Algebra R S] [Module R N] [IsScalarTower R S N]
    {f : M →ₛₗ[algebraMap R S] N} {fR : M →ₗ[R] N} (h : ∀ m, f m = fR m) :
    f.IsSemilinearBaseChange ↔ IsBaseChange S fR := by
  have heq : ⇑(TauCeti.TensorAlong.lift f) ∘ ⇑(TauCeti.TensorAlong.algebraMapEquiv R S M) =
      ⇑(fR.liftBaseChange S) := by
    funext x
    induction x with
    | tmul s m =>
      rw [Function.comp_apply, TauCeti.TensorAlong.algebraMapEquiv_tmul,
        TauCeti.TensorAlong.lift_tmul, LinearMap.liftBaseChange_tmul, h]
    | add x y hx hy =>
      simp only [map_add, Function.comp_apply] at hx hy ⊢
      rw [hx, hy]
  rw [isSemilinearBaseChange_iff,
    ← (TauCeti.TensorAlong.algebraMapEquiv R S M).bijective.of_comp_iff, heq,
    IsBaseChange.iff_liftBaseChange_bijective]

namespace IsSemilinearBaseChange

variable {f : M →ₛₗ[σ] N}

/-- The `S`-linear equivalence `S ⊗[R, σ] M ≃ₗ[S] N` given by a semilinear base change. -/
noncomputable def equiv (h : f.IsSemilinearBaseChange) : TauCeti.TensorAlong σ M ≃ₗ[S] N :=
  LinearEquiv.ofBijective (TauCeti.TensorAlong.lift f) h

@[simp]
theorem equiv_tmul (h : f.IsSemilinearBaseChange) (s : S) (m : M) :
    h.equiv (TauCeti.TensorAlong.tmul s m) = s • f m :=
  TauCeti.TensorAlong.lift_tmul f s m

@[simp]
theorem equiv_symm_apply (h : f.IsSemilinearBaseChange) (m : M) :
    h.equiv.symm (f m) = TauCeti.TensorAlong.tmul 1 m := by
  apply h.equiv.injective
  simp

/-- **Universal-property constructor**: if every `σ`-semilinear map out of `M` factors uniquely
through `f`, then `f` exhibits `N` as the base change of `M` along `σ`. Adapted from Mathlib's
`IsBaseChange.of_lift_unique`. -/
theorem of_lift_unique
    (hlift : ∀ (Q : Type (max uS uM uN)) [AddCommMonoid Q] [Module S Q] (g : M →ₛₗ[σ] Q),
      ∃! g' : N →ₗ[S] Q, g'.comp f = g) : f.IsSemilinearBaseChange := by
  let _ : Algebra R S := σ.toAlgebra
  let _ : Module R N := Module.compHom N σ
  have _ : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let fR : M →ₗ[R] N :=
    { toFun := f, map_add' := f.map_add, map_smul' := fun r m ↦ f.map_smulₛₗ r m }
  rw [isSemilinearBaseChange_iff_isBaseChange (S := S) (f := f) (fR := fR) fun _ ↦ rfl]
  exact IsBaseChange.of_lift_unique fR fun Q _ _ _ _ g ↦ by
    let gσ : M →ₛₗ[σ] Q :=
      { toFun := g, map_add' := g.map_add,
        map_smul' := fun r m ↦ by
          rw [g.map_smul, ← algebraMap_smul S, RingHom.algebraMap_toAlgebra] }
    obtain ⟨g', hg', huniq⟩ := hlift Q gσ
    exact ⟨g', LinearMap.ext fun m ↦ LinearMap.congr_fun hg' m,
      fun h hh ↦ huniq h (LinearMap.ext fun m ↦ LinearMap.congr_fun hh m)⟩

/-- The `S`-linear map out of the base change `N` of `M` induced by a `σ`-semilinear map out of
`M`. -/
noncomputable def lift (h : f.IsSemilinearBaseChange) (g : M →ₛₗ[σ] P) : N →ₗ[S] P :=
  (TauCeti.TensorAlong.lift g).comp h.equiv.symm.toLinearMap

@[simp]
theorem lift_eq (h : f.IsSemilinearBaseChange) (g : M →ₛₗ[σ] P) (m : M) :
    h.lift g (f m) = g m := by
  simp [lift]

/-- An `S`-linear map out of the base change `N` of `M` is determined by its values on the image
of `M`. -/
theorem hom_ext (h : f.IsSemilinearBaseChange) {g₁ g₂ : N →ₗ[S] P}
    (hg : ∀ m, g₁ (f m) = g₂ (f m)) : g₁ = g₂ := by
  have heq : g₁.comp h.equiv.toLinearMap = g₂.comp h.equiv.toLinearMap :=
    TauCeti.TensorAlong.ext fun m ↦ by simpa using hg m
  refine LinearMap.ext fun n ↦ ?_
  simpa using LinearMap.congr_fun heq (h.equiv.symm n)

section Map

variable {M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂]
  [Module R M₂] [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid N₁] [Module S N₁]
  [AddCommMonoid N₂] [Module S N₂] [AddCommMonoid N₃] [Module S N₃]
  {f₁ : M₁ →ₛₗ[σ] N₁} {f₂ : M₂ →ₛₗ[σ] N₂}

/-- The base change along `σ` of an `R`-linear map `g : M₁ →ₗ[R] M₂`: the unique `S`-linear map
`N₁ → N₂` sending `f₁ m` to `f₂ (g m)`. -/
noncomputable def map (h : f₁.IsSemilinearBaseChange) (f₂ : M₂ →ₛₗ[σ] N₂) (g : M₁ →ₗ[R] M₂) :
    N₁ →ₗ[S] N₂ :=
  h.lift (f₂.comp g)

@[simp]
theorem map_eq (h : f₁.IsSemilinearBaseChange) (f₂ : M₂ →ₛₗ[σ] N₂) (g : M₁ →ₗ[R] M₂) (m : M₁) :
    h.map f₂ g (f₁ m) = f₂ (g m) :=
  h.lift_eq _ m

/-- The base change of the identity is the identity. -/
@[simp]
theorem map_id (h : f₁.IsSemilinearBaseChange) : h.map f₁ LinearMap.id = LinearMap.id :=
  h.hom_ext fun m ↦ by simp

/-- Base change preserves composition. -/
theorem map_comp (h₁ : f₁.IsSemilinearBaseChange) (h₂ : f₂.IsSemilinearBaseChange)
    (f₃ : M₃ →ₛₗ[σ] N₃) (g₂ : M₂ →ₗ[R] M₃) (g₁ : M₁ →ₗ[R] M₂) :
    h₁.map f₃ (g₂.comp g₁) = (h₂.map f₃ g₂).comp (h₁.map f₂ g₁) :=
  h₁.hom_ext fun m ↦ by simp

end Map

end IsSemilinearBaseChange

end LinearMap

/-- The canonical inclusion `m ↦ 1 ⊗ m` into `TauCeti.TensorAlong σ M` exhibits it as the base
change of `M` along `σ`. -/
theorem TauCeti.TensorAlong.isSemilinearBaseChange_includeRight {R S : Type*} [CommSemiring R]
    [CommSemiring S] (σ : R →+* S) (M : Type*) [AddCommMonoid M] [Module R M] :
    (TauCeti.TensorAlong.includeRight σ M).IsSemilinearBaseChange := by
  rw [LinearMap.isSemilinearBaseChange_iff]
  have h : TauCeti.TensorAlong.lift (TauCeti.TensorAlong.includeRight σ M) = LinearMap.id :=
    TauCeti.TensorAlong.ext fun m ↦ by simp
  rw [h]
  exact Function.bijective_id

/-- A semilinear equivalence along a ring isomorphism exhibits its target as a base change of its
source. -/
theorem LinearEquiv.isSemilinearBaseChange {R S : Type*} [CommSemiring R] [CommSemiring S]
    {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
    (e : M ≃ₛₗ[σ] N) : e.toLinearMap.IsSemilinearBaseChange := by
  have hσ : Function.Bijective σ :=
    Function.bijective_iff_has_inverse.2
      ⟨σ', fun _ ↦ RingHomInvPair.comp_apply_eq, fun _ ↦ RingHomInvPair.comp_apply_eq₂⟩
  have heq : ⇑(TauCeti.TensorAlong.lift e.toLinearMap) =
      ⇑e ∘ ⇑(TauCeti.TensorAlong.untwistEquiv (M := M) hσ) := by
    funext x
    induction x using TauCeti.TensorAlong.inductionOn with
    | tmul s m =>
      simp only [TauCeti.TensorAlong.lift_tmul, Function.comp_apply,
        TauCeti.TensorAlong.untwistEquiv_tmul, map_smulₛₗ, LinearEquiv.coe_toLinearMap,
        ← RingEquiv.ofBijective_apply σ hσ, RingEquiv.apply_symm_apply]
    | add x y hx hy =>
      simp only [map_add, Function.comp_apply] at hx hy ⊢
      rw [hx, hy]
  rw [LinearMap.isSemilinearBaseChange_iff, heq]
  exact e.bijective.comp (TauCeti.TensorAlong.untwistEquiv hσ).bijective
