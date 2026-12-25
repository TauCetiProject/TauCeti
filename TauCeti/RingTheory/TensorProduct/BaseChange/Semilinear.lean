/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Along

/-!
# Semilinear maps that exhibit a base change

Let `σ : R →+* S` be a homomorphism of commutative semirings, `M` an `R`-module and `N` an
`S`-module. A `σ`-semilinear map `f : M →ₛₗ[σ] N` has a linearization
`TauCeti.TensorAlong.lift f : TauCeti.TensorAlong σ M →ₗ[S] N`, `s ⊗ m ↦ s • f m`. This file
names the condition that this linearization is bijective (`LinearMap.IsSemilinearBaseChange`),
that is, that `f` exhibits `N` as the base change of `M` along `σ`, and records the resulting
universal property and functoriality for arbitrary target modules `N`.

Working over `TauCeti.TensorAlong` keeps `σ.toAlgebra` local so that `S = R` with a non-identity
endomorphism `σ` (such as Frobenius) does not compete with `Algebra.id`.

## Main definitions

* `LinearMap.IsSemilinearBaseChange`: `TauCeti.TensorAlong.lift f` is bijective.
* `LinearMap.IsSemilinearBaseChange.equiv`: the `S`-linear equivalence
  `TauCeti.TensorAlong σ M ≃ₗ[S] N`.
* `LinearMap.IsSemilinearBaseChange.lift`: the `S`-linear map out of `N` induced by a semilinear
  map out of `M`.
* `LinearMap.IsSemilinearBaseChange.map`: the base change of an `R`-linear map.

## Main results

* `LinearMap.isSemilinearBaseChange_iff`: characterization via bijectivity of `TensorAlong.lift`.
* `LinearMap.IsSemilinearBaseChange.of_lift_unique`: universal-property constructor.
* `TauCeti.TensorAlong.includeRight_isSemilinearBaseChange`: the canonical base change
  `m ↦ 1 ⊗ m` into `TauCeti.TensorAlong σ M`.
* `LinearMap.IsSemilinearBaseChange.hom_ext`, `map_id`, `map_comp`: uniqueness and functoriality.
* `LinearEquiv.isSemilinearBaseChange`: a semilinear equivalence along a ring isomorphism is a
  base change.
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

theorem isSemilinearBaseChange_iff (f : M →ₛₗ[σ] N) :
    f.IsSemilinearBaseChange ↔ Function.Bijective (TauCeti.TensorAlong.lift f) :=
  Iff.rfl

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
through `f`, then `f` exhibits `N` as the base change of `M` along `σ`. -/
theorem of_lift_unique
    (hlift : ∀ (Q : Type (max uS uM uN)) [AddCommMonoid Q] [Module S Q] (g : M →ₛₗ[σ] Q),
      ∃! g' : N →ₗ[S] Q, g'.comp f = g) : f.IsSemilinearBaseChange := by
  let eT : ULift.{uN} (TauCeti.TensorAlong σ M) ≃ₗ[S] TauCeti.TensorAlong σ M :=
    ULift.moduleEquiv
  let eN : ULift.{max uS uM} N ≃ₗ[S] N := ULift.moduleEquiv
  obtain ⟨ψ', hψ', _⟩ :=
    hlift (ULift.{uN} (TauCeti.TensorAlong σ M))
      (eT.symm.toLinearMap.comp (TauCeti.TensorAlong.includeRight σ M))
  let ψ : N →ₗ[S] TauCeti.TensorAlong σ M := eT.toLinearMap.comp ψ'
  have hψ : ∀ m, ψ (f m) = TauCeti.TensorAlong.tmul 1 m := fun m ↦ by
    have hm := LinearMap.congr_fun hψ' m
    simpa [ψ, eT] using congrArg eT hm
  have hleft : ψ.comp (TauCeti.TensorAlong.lift f) = LinearMap.id :=
    TauCeti.TensorAlong.ext fun m ↦ by simp [hψ]
  have hright : (TauCeti.TensorAlong.lift f).comp ψ = LinearMap.id := by
    obtain ⟨_, _, huniq⟩ := hlift (ULift.{max uS uM} N) (eN.symm.toLinearMap.comp f)
    have h1 : (eN.symm.toLinearMap.comp ((TauCeti.TensorAlong.lift f).comp ψ)).comp f =
        eN.symm.toLinearMap.comp f :=
      LinearMap.ext fun m ↦ by simp [hψ]
    have h2 : eN.symm.toLinearMap.comp f = eN.symm.toLinearMap.comp f := rfl
    have heq := (huniq _ h1).trans (huniq _ h2).symm
    refine LinearMap.ext fun n ↦ ?_
    simpa [eN] using congrArg eN (LinearMap.congr_fun heq n)
  exact Function.bijective_iff_has_inverse.2
    ⟨ψ, LinearMap.congr_fun hleft, LinearMap.congr_fun hright⟩

/-- The `S`-linear map out of the base change `N` of `M` induced by a `σ`-semilinear map out of
`M`. -/
noncomputable def lift (h : f.IsSemilinearBaseChange) (g : M →ₛₗ[σ] P) : N →ₗ[S] P :=
  (TauCeti.TensorAlong.lift g).comp h.equiv.symm.toLinearMap

@[simp]
theorem lift_apply (h : f.IsSemilinearBaseChange) (g : M →ₛₗ[σ] P) (m : M) :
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
theorem map_apply (h : f₁.IsSemilinearBaseChange) (f₂ : M₂ →ₛₗ[σ] N₂) (g : M₁ →ₗ[R] M₂) (m : M₁) :
    h.map f₂ g (f₁ m) = f₂ (g m) :=
  h.lift_apply _ m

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
theorem TauCeti.TensorAlong.includeRight_isSemilinearBaseChange {R S : Type*} [CommSemiring R]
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
