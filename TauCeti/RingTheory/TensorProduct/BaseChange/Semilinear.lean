/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Along
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import TauCeti.Algebra.DirectSum.BaseChange
import TauCeti.Algebra.Module.LinearMap.CompHom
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
* `LinearMap.IsSemilinearBaseChange.map`: the induced `S`-linear map extending `f₂.comp g`
  (representing the base change of `g` when `f₂.IsSemilinearBaseChange` holds).

## Main results

* `LinearMap.isSemilinearBaseChange_iff_isBaseChange`: equivalence with Mathlib's `IsBaseChange`
  when `σ = algebraMap R S`.
* `LinearMap.IsSemilinearBaseChange.of_lift_unique`: universal-property constructor.
* `RingHom.isSemilinearBaseChange_includeRight`: the canonical semilinear map `m ↦ 1 ⊗ m` into
  `TauCeti.TensorAlong σ M` exhibits a base change, with `@[simp]` identifications of its `equiv`,
  `lift`, and `map` with `LinearEquiv.refl`, `TensorAlong.lift`, and `TensorAlong.map`.
* `LinearMap.IsSemilinearBaseChange.hom_ext`, `map_id`, `map_comp`: uniqueness and functoriality.
* `LinearMap.IsSemilinearBaseChange.isCompl_span_image` and `isCompl_span_image_iff`:
  base change preserves complementary submodules and reflects them when faithfully flat.
* `LinearMap.isSemilinearBaseChange_of_bijective`: a bijective semilinear map over a surjective
  ring homomorphism exhibits a base change.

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
  have heq : (TauCeti.TensorAlong.lift f).comp
      (TauCeti.TensorAlong.algebraMapEquiv R S M).toLinearMap = fR.liftBaseChange S := by
    ext m
    simp [h]
  rw [isSemilinearBaseChange_iff,
    ← (TauCeti.TensorAlong.algebraMapEquiv R S M).bijective.of_comp_iff,
    ← LinearEquiv.coe_toLinearMap, ← LinearMap.coe_comp, heq,
    IsBaseChange.iff_liftBaseChange_bijective]

/-- A bijective semilinear map along a surjective ring homomorphism exhibits a base change. -/
theorem isSemilinearBaseChange_of_bijective [RingHomSurjective σ] (f : M →ₛₗ[σ] N)
    (hf : Function.Bijective f) : f.IsSemilinearBaseChange := by
  let _ : Algebra R S := σ.toAlgebra
  let _ : Module R N := Module.compHom N σ
  have _ : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  let fR : M →ₗ[R] N := f.toLinearMapOfCompHom fun _ _ ↦ rfl
  rw [isSemilinearBaseChange_iff_isBaseChange (S := S) (f := f) (fR := fR) fun _ ↦ by simp [fR]]
  apply IsBaseChange.of_surjective_algebraMap (RingHomSurjective.is_surjective (σ := σ))
  simpa only [fR, coe_toLinearMapOfCompHom] using hf

namespace IsSemilinearBaseChange

variable {f : M →ₛₗ[σ] N}

/-- The `S`-linear equivalence `S ⊗[R, σ] M ≃ₗ[S] N` given by a semilinear base change. -/
noncomputable def equiv (h : f.IsSemilinearBaseChange) : TauCeti.TensorAlong σ M ≃ₗ[S] N :=
  LinearEquiv.ofBijective (TauCeti.TensorAlong.lift f) h

/-- The underlying `S`-linear map of `IsSemilinearBaseChange.equiv` is
`TauCeti.TensorAlong.lift f`. -/
@[simp]
theorem equiv_toLinearMap (h : f.IsSemilinearBaseChange) :
    h.equiv.toLinearMap = TauCeti.TensorAlong.lift f :=
  (rfl)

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
  have _ : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  let fR : M →ₗ[R] N := f.toLinearMapOfCompHom fun _ _ ↦ rfl
  rw [isSemilinearBaseChange_iff_isBaseChange (S := S) (f := f) (fR := fR) fun _ ↦ by simp [fR]]
  exact IsBaseChange.of_lift_unique fR fun Q _ _ _ _ g ↦ by
    let gσ : M →ₛₗ[σ] Q :=
      g.toSemilinearMapOfCompHom (σ := σ) fun r q ↦ (IsScalarTower.algebraMap_smul S r q).symm
    obtain ⟨g', hg', huniq⟩ := hlift Q gσ
    exact ⟨g', LinearMap.ext fun m ↦ by simpa [fR, gσ] using LinearMap.congr_fun hg' m,
      fun h hh ↦ huniq h (LinearMap.ext fun m ↦ by simpa [fR, gσ] using LinearMap.congr_fun hh m)⟩

/-- The `S`-linear map out of the base change `N` of `M` induced by a `σ`-semilinear map out of
`M`. -/
noncomputable def lift (h : f.IsSemilinearBaseChange) (g : M →ₛₗ[σ] P) : N →ₗ[S] P :=
  (TauCeti.TensorAlong.lift g).comp h.equiv.symm.toLinearMap

/-- Unfolding of `IsSemilinearBaseChange.lift`. -/
theorem lift_def (h : f.IsSemilinearBaseChange) (g : M →ₛₗ[σ] P) :
    h.lift g = (TauCeti.TensorAlong.lift g).comp h.equiv.symm.toLinearMap :=
  (rfl)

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
  exact (LinearEquiv.eq_comp_toLinearMap_iff g₁ g₂).mp heq

section Map

variable {M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂]
  [Module R M₂] [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid N₁] [Module S N₁]
  [AddCommMonoid N₂] [Module S N₂] [AddCommMonoid N₃] [Module S N₃]
  {f₁ : M₁ →ₛₗ[σ] N₁} {f₂ : M₂ →ₛₗ[σ] N₂}

/-- The induced `S`-linear map `N₁ →ₗ[S] N₂` extending `f₂.comp g`, uniquely sending `f₁ m` to
`f₂ (g m)`. When `f₂.IsSemilinearBaseChange` holds, this represents the base change of `g` along
`σ`. -/
noncomputable def map (h : f₁.IsSemilinearBaseChange) (f₂ : M₂ →ₛₗ[σ] N₂) (g : M₁ →ₗ[R] M₂) :
    N₁ →ₗ[S] N₂ :=
  h.lift (f₂.comp g)

/-- Unfolding of `IsSemilinearBaseChange.map`. -/
theorem map_def (h : f₁.IsSemilinearBaseChange) (f₂ : M₂ →ₛₗ[σ] N₂) (g : M₁ →ₗ[R] M₂) :
    h.map f₂ g = h.lift (f₂.comp g) :=
  (rfl)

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

namespace LinearMap.IsSemilinearBaseChange

section Compl

variable {R S M N : Type*} [CommRing R] [CommRing S] {σ : R →+* S}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {f : M →ₛₗ[σ] N}

private theorem map_baseChange_eq_span_image (h : f.IsSemilinearBaseChange)
    (P : Submodule R M) :
    letI := σ.toAlgebra
    (P.baseChange S).map h.equiv.toLinearMap = Submodule.span S (f '' P) := by
  let _ := σ.toAlgebra
  rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe, Set.image_image]
  refine congrArg (Submodule.span S) (Set.image_congr fun m _ ↦ ?_)
  simpa only [TauCeti.TensorAlong.tmul_def, one_smul, LinearEquiv.coe_toLinearMap,
    TensorProduct.mk_apply] using h.equiv_tmul 1 m

/-- A semilinear base change preserves complementary submodules after taking spans of images. -/
theorem isCompl_span_image (h : f.IsSemilinearBaseChange) {P Q : Submodule R M}
    (hPQ : IsCompl P Q) :
    IsCompl (Submodule.span S (f '' P)) (Submodule.span S (f '' Q)) := by
  let _ := σ.toAlgebra
  rw [← h.map_baseChange_eq_span_image P, ← h.map_baseChange_eq_span_image Q]
  exact (Submodule.orderIsoMapComapOfBijective h.equiv.toLinearMap h.equiv.bijective).isCompl_iff.mp
    (hPQ.baseChange S)

/-- Faithfully flat semilinear base change reflects complementary pairs of submodules. -/
theorem isCompl_span_image_iff (h : f.IsSemilinearBaseChange) (hσ : σ.FaithfullyFlat)
    {P Q : Submodule R M} :
    IsCompl (Submodule.span S (f '' P)) (Submodule.span S (f '' Q)) ↔ IsCompl P Q := by
  let _ := σ.toAlgebra
  have : Module.FaithfullyFlat R S := hσ
  refine ⟨fun hPQ ↦ ?_, h.isCompl_span_image⟩
  rw [← h.map_baseChange_eq_span_image P, ← h.map_baseChange_eq_span_image Q] at hPQ
  have hbase : IsCompl (P.baseChange S) (Q.baseChange S) :=
    (Submodule.orderIsoMapComapOfBijective h.equiv.toLinearMap
      h.equiv.bijective).isCompl_iff.mpr hPQ
  refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · apply (Submodule.baseChange_le_iff (A := S)).mp
    simpa using (le_inf (Submodule.baseChange_mono S inf_le_left)
      (Submodule.baseChange_mono S inf_le_right)).trans
      (disjoint_iff_inf_le.mp hbase.disjoint)
  · apply (Submodule.baseChange_le_iff (A := S)).mp
    simpa only [Submodule.baseChange_top, Submodule.baseChange_sup] using
      codisjoint_iff_le_sup.mp hbase.codisjoint

end Compl
end LinearMap.IsSemilinearBaseChange

/-- The canonical semilinear map `m ↦ 1 ⊗ m` into `TauCeti.TensorAlong σ M` exhibits it as the
base change of `M` along `σ`. -/
theorem _root_.RingHom.isSemilinearBaseChange_includeRight {R S : Type*} [CommSemiring R]
    [CommSemiring S] (σ : R →+* S) (M : Type*) [AddCommMonoid M] [Module R M] :
    (TauCeti.TensorAlong.includeRight σ M).IsSemilinearBaseChange := by
  rw [LinearMap.isSemilinearBaseChange_iff, TauCeti.TensorAlong.lift_includeRight_eq_id]
  exact Function.bijective_id

@[simp]
theorem _root_.RingHom.equiv_isSemilinearBaseChange_includeRight {R S : Type*} [CommSemiring R]
    [CommSemiring S] (σ : R →+* S) (M : Type*) [AddCommMonoid M] [Module R M] :
    (σ.isSemilinearBaseChange_includeRight M).equiv =
      LinearEquiv.refl S (TauCeti.TensorAlong σ M) :=
  LinearEquiv.toLinearMap_injective <| TauCeti.TensorAlong.ext fun m ↦ by simp

@[simp]
theorem _root_.RingHom.lift_isSemilinearBaseChange_includeRight {R S : Type*} [CommSemiring R]
    [CommSemiring S] (σ : R →+* S) {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module S N] (g : M →ₛₗ[σ] N) :
    (σ.isSemilinearBaseChange_includeRight M).lift g = TauCeti.TensorAlong.lift g :=
  TauCeti.TensorAlong.ext fun m ↦ by
    rw [← TauCeti.TensorAlong.includeRight_apply, LinearMap.IsSemilinearBaseChange.lift_eq,
      TauCeti.TensorAlong.lift_includeRight]

@[simp]
theorem _root_.RingHom.map_isSemilinearBaseChange_includeRight {R S : Type*} [CommSemiring R]
    [CommSemiring S] (σ : R →+* S) {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] (g : M₁ →ₗ[R] M₂) :
    (σ.isSemilinearBaseChange_includeRight M₁).map (TauCeti.TensorAlong.includeRight σ M₂) g =
      TauCeti.TensorAlong.map σ g :=
  TauCeti.TensorAlong.ext fun m ↦ by
    rw [← TauCeti.TensorAlong.includeRight_apply, LinearMap.IsSemilinearBaseChange.map_eq]
    simp
