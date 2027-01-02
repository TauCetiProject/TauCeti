/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.AugmentedIwasawaAlgebra.Basic
import TauCeti.Order.CompactlyGenerated
import TauCeti.RepresentationTheory.AsModule

/-!
# Modules over the augmented Iwasawa algebra

Let `G` be a topological group and `A` a commutative semiring, and let `A⟨G⟩` be the augmented
Iwasawa algebra of `G` over `A` (`TauCeti.augmentedIwasawaAlgebra`). Every smooth representation
`ρ` of `G` on an `A`-module `V` carries a canonical `A⟨G⟩`-module structure extending the action of
`G` (`Representation.augmentedIwasawaAlgebraModule`).

This file develops the dictionary between smooth representations of `G` and `A⟨G⟩`-modules:

* Intertwining maps between smooth representations are identified `A`-linearly with `A⟨G⟩`-linear
  maps (`Representation.IntertwiningMap.equivLinearMapAugmentedIwasawaAlgebra`).
* Subrepresentations of a smooth representation correspond order-isomorphically to
  `A⟨G⟩`-submodules (`Representation.orderIsoAugmentedIwasawaAlgebraSubmodule`), and the
  `A⟨G⟩`-module carried by a subrepresentation is `A⟨G⟩`-linearly equivalent to the corresponding
  submodule (`Subrepresentation.equivAugmentedIwasawaAlgebraSubmodule`).
* Kernels of intertwining maps, spans, and finite generation over `A⟨G⟩` agree with their
  counterparts over `A[G]`.

## Main definitions

* `Representation.IntertwiningMap.toAugmentedIwasawaAlgebraLinearMap` and
  `Representation.IntertwiningMap.equivLinearMapAugmentedIwasawaAlgebra`: `A`-linear
  identification of intertwining maps between smooth representations with `A⟨G⟩`-linear maps.
* `Representation.orderIsoAugmentedIwasawaAlgebraSubmodule`: order isomorphism between
  subrepresentations of a smooth representation and `A⟨G⟩`-submodules.
* `Subrepresentation.equivAugmentedIwasawaAlgebraSubmodule`: `A⟨G⟩`-linear equivalence between the
  module carried by a subrepresentation and its corresponding `A⟨G⟩`-submodule.

## Main results

* `Representation.IntertwiningMap.ker_toAugmentedIwasawaAlgebraLinearMap`: the kernel of the
  `A⟨G⟩`-linear map attached to an intertwining map corresponds to its kernel subrepresentation.
* `Representation.mem_span_augmentedIwasawaAlgebra_iff`: `A⟨G⟩`-spans agree with `A[G]`-spans on
  smooth representations.
* `Representation.finite_augmentedIwasawaAlgebra_iff_finite_asModule`: finite generation over
  `A⟨G⟩` is equivalent to finite generation over `A[G]`.
* `Subrepresentation.fg_orderIsoAugmentedIwasawaAlgebraSubmodule_iff`: a subrepresentation is
  finitely generated over `A⟨G⟩` iff it is finitely generated over `A[G]`.

## References

* J. Shotton, *The category of finitely presented smooth mod `p` representations of `GL₂(F)`*,
  Documenta Mathematica 25 (2020), 143–157, Lemma 3.5.
* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale `p`-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.1.
-/

public section

open TauCeti TauCeti.augmentedIwasawaAlgebra
open scoped MonoidAlgebra

universe u v

section Semiring

variable {A : Type u} {G : Type v} [CommSemiring A] [Group G] [TopologicalSpace G] [ContinuousMul G]
  {V W : Type*} [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G V} {σ : Representation A G W}

namespace Representation

/-- An intertwining map between smooth representations is linear over the augmented Iwasawa
algebra `A⟨G⟩`. -/
def IntertwiningMap.toAugmentedIwasawaAlgebraLinearMap [IsSmooth ρ] [IsSmooth σ]
    (f : ρ.IntertwiningMap σ) :
    letI := ρ.augmentedIwasawaAlgebraModule
    letI := σ.augmentedIwasawaAlgebraModule
    V →ₗ[augmentedIwasawaAlgebra A G] W :=
  letI := ρ.augmentedIwasawaAlgebraModule
  letI := σ.augmentedIwasawaAlgebraModule
  { toFun := f
    map_add' := f.map_add
    map_smul' x v := by
      simpa only [augmentedIwasawaAlgebraModule_smul, RingHom.id_apply] using
        f.map_asAugmentedIwasawaAlgebraHom x v }

@[simp]
theorem IntertwiningMap.toAugmentedIwasawaAlgebraLinearMap_apply [IsSmooth ρ] [IsSmooth σ]
    (f : ρ.IntertwiningMap σ) (v : V) :
    f.toAugmentedIwasawaAlgebraLinearMap v = f v :=
  (rfl)

/-- An intertwining map between smooth representations is surjective if and only if the attached
`A⟨G⟩`-linear map is surjective. -/
theorem IntertwiningMap.toAugmentedIwasawaAlgebraLinearMap_surjective_iff
    [IsSmooth ρ] [IsSmooth σ] (f : ρ.IntertwiningMap σ) :
    Function.Surjective f.toAugmentedIwasawaAlgebraLinearMap ↔ Function.Surjective f :=
  Iff.rfl

/-- The `A⟨G⟩`-linear map attached to the identity intertwining map is the identity linear map. -/
@[simp]
theorem IntertwiningMap.toAugmentedIwasawaAlgebraLinearMap_id
    (ρ : Representation A G V) [IsSmooth ρ] :
    letI := ρ.augmentedIwasawaAlgebraModule
    (IntertwiningMap.id ρ).toAugmentedIwasawaAlgebraLinearMap = LinearMap.id := by
  let := ρ.augmentedIwasawaAlgebraModule
  exact LinearMap.ext fun _ ↦ rfl

/-- The `A⟨G⟩`-linear map attached to a composition of intertwining maps is the composition of the
attached `A⟨G⟩`-linear maps. -/
@[simp]
theorem IntertwiningMap.toAugmentedIwasawaAlgebraLinearMap_comp
    {U : Type*} [AddCommMonoid U] [Module A U] {τ : Representation A G U}
    [IsSmooth ρ] [IsSmooth σ] [IsSmooth τ]
    (g : σ.IntertwiningMap τ) (f : ρ.IntertwiningMap σ) :
    letI := ρ.augmentedIwasawaAlgebraModule
    letI := σ.augmentedIwasawaAlgebraModule
    letI := τ.augmentedIwasawaAlgebraModule
    (g.comp f).toAugmentedIwasawaAlgebraLinearMap =
      g.toAugmentedIwasawaAlgebraLinearMap.comp f.toAugmentedIwasawaAlgebraLinearMap := by
  let := ρ.augmentedIwasawaAlgebraModule
  let := σ.augmentedIwasawaAlgebraModule
  let := τ.augmentedIwasawaAlgebraModule
  exact LinearMap.ext fun _ ↦ rfl

/-- **Intertwining maps between smooth representations are `A⟨G⟩`-linear maps**, `A`-linearly. -/
noncomputable def IntertwiningMap.equivLinearMapAugmentedIwasawaAlgebra [IsSmooth ρ] [IsSmooth σ] :
    letI := ρ.augmentedIwasawaAlgebraModule
    letI := σ.augmentedIwasawaAlgebraModule
    haveI := σ.isScalarTower_augmentedIwasawaAlgebraModule
    ρ.IntertwiningMap σ ≃ₗ[A] (V →ₗ[augmentedIwasawaAlgebra A G] W) :=
  letI := ρ.augmentedIwasawaAlgebraModule
  letI := σ.augmentedIwasawaAlgebraModule
  haveI := ρ.isScalarTower_augmentedIwasawaAlgebraModule
  haveI := σ.isScalarTower_augmentedIwasawaAlgebraModule
  { toFun := IntertwiningMap.toAugmentedIwasawaAlgebraLinearMap
    invFun f :=
      { toLinearMap := f.restrictScalars A
        isIntertwining' g := LinearMap.ext fun v ↦ by
          simpa only [LinearMap.comp_apply, LinearMap.coe_restrictScalars,
            augmentedIwasawaAlgebraModule_smul, asAugmentedIwasawaAlgebraHom_of] using
            f.map_smul (of A G g) v }
    map_add' _ _ := LinearMap.ext fun _ ↦ rfl
    map_smul' _ _ := LinearMap.ext fun _ ↦ rfl
    left_inv _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
    right_inv _ := LinearMap.ext fun _ ↦ rfl }

@[simp]
theorem IntertwiningMap.equivLinearMapAugmentedIwasawaAlgebra_apply [IsSmooth ρ] [IsSmooth σ]
    (f : ρ.IntertwiningMap σ) :
    letI := ρ.augmentedIwasawaAlgebraModule
    letI := σ.augmentedIwasawaAlgebraModule
    haveI := σ.isScalarTower_augmentedIwasawaAlgebraModule
    IntertwiningMap.equivLinearMapAugmentedIwasawaAlgebra f =
      f.toAugmentedIwasawaAlgebraLinearMap :=
  (rfl)

@[simp]
theorem IntertwiningMap.equivLinearMapAugmentedIwasawaAlgebra_symm_apply
    [IsSmooth ρ] [IsSmooth σ]
    (f : letI := ρ.augmentedIwasawaAlgebraModule
         letI := σ.augmentedIwasawaAlgebraModule
         V →ₗ[augmentedIwasawaAlgebra A G] W) (v : V) :
    letI := ρ.augmentedIwasawaAlgebraModule
    letI := σ.augmentedIwasawaAlgebraModule
    haveI := σ.isScalarTower_augmentedIwasawaAlgebraModule
    IntertwiningMap.equivLinearMapAugmentedIwasawaAlgebra (ρ := ρ) (σ := σ).symm f v = f v :=
  (rfl)

namespace IntertwiningMap

/-- Applying `equivLinearMapAugmentedIwasawaAlgebra.symm` to the `A⟨G⟩`-linear map attached to
an intertwining map recovers the intertwining map. -/
@[simp]
theorem equivLinearMapAugmentedIwasawaAlgebra_symm_toAugmentedIwasawaAlgebraLinearMap
    [IsSmooth ρ] [IsSmooth σ] (f : ρ.IntertwiningMap σ) :
    letI := ρ.augmentedIwasawaAlgebraModule
    letI := σ.augmentedIwasawaAlgebraModule
    haveI := σ.isScalarTower_augmentedIwasawaAlgebraModule
    equivLinearMapAugmentedIwasawaAlgebra (ρ := ρ) (σ := σ).symm
      f.toAugmentedIwasawaAlgebraLinearMap = f := by
  let := ρ.augmentedIwasawaAlgebraModule
  let := σ.augmentedIwasawaAlgebraModule
  have := σ.isScalarTower_augmentedIwasawaAlgebraModule
  exact LinearEquiv.symm_apply_apply
    (equivLinearMapAugmentedIwasawaAlgebra (ρ := ρ) (σ := σ)) f

/-- Passing back to an `A⟨G⟩`-linear map from `equivLinearMapAugmentedIwasawaAlgebra.symm`
recovers the original `A⟨G⟩`-linear map. -/
@[simp]
theorem toAugmentedIwasawaAlgebraLinearMap_equivLinearMapAugmentedIwasawaAlgebra_symm
    [IsSmooth ρ] [IsSmooth σ]
    (f : letI := ρ.augmentedIwasawaAlgebraModule
         letI := σ.augmentedIwasawaAlgebraModule
         V →ₗ[augmentedIwasawaAlgebra A G] W) :
    letI := ρ.augmentedIwasawaAlgebraModule
    letI := σ.augmentedIwasawaAlgebraModule
    haveI := σ.isScalarTower_augmentedIwasawaAlgebraModule
    (equivLinearMapAugmentedIwasawaAlgebra (ρ := ρ) (σ := σ).symm
      f).toAugmentedIwasawaAlgebraLinearMap = f := by
  let := ρ.augmentedIwasawaAlgebraModule
  let := σ.augmentedIwasawaAlgebraModule
  have := σ.isScalarTower_augmentedIwasawaAlgebraModule
  exact LinearEquiv.apply_symm_apply
    (equivLinearMapAugmentedIwasawaAlgebra (ρ := ρ) (σ := σ)) f

end IntertwiningMap

/-- **Subrepresentations of a smooth representation correspond to `A⟨G⟩`-submodules.** -/
noncomputable def orderIsoAugmentedIwasawaAlgebraSubmodule
    (ρ : Representation A G V) [IsSmooth ρ] :
    letI := ρ.augmentedIwasawaAlgebraModule
    Subrepresentation ρ ≃o Submodule (augmentedIwasawaAlgebra A G) V :=
  letI := ρ.augmentedIwasawaAlgebraModule
  haveI := ρ.isScalarTower_augmentedIwasawaAlgebraModule
  { toFun S :=
      { carrier := S.toSubmodule
        add_mem' := S.toSubmodule.add_mem'
        zero_mem' := S.toSubmodule.zero_mem'
        smul_mem' x v hv := by
          have h := S.subtype.map_asAugmentedIwasawaAlgebraHom x ⟨v, hv⟩
          have h' : (S.toRepresentation.asAugmentedIwasawaAlgebraHom x ⟨v, hv⟩ : V) =
              ρ.asAugmentedIwasawaAlgebraHom x v := by
            simpa only [Subrepresentation.coe_subtype] using h
          rw [augmentedIwasawaAlgebraModule_smul, ← h']
          exact (S.toRepresentation.asAugmentedIwasawaAlgebraHom x ⟨v, hv⟩).property }
    invFun N :=
      { toSubmodule := N.restrictScalars A
        apply_mem_toSubmodule g v hv := by
          simpa only [Submodule.restrictScalars_mem, augmentedIwasawaAlgebraModule_smul,
            asAugmentedIwasawaAlgebraHom_of] using N.smul_mem (of A G g) hv }
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := Iff.rfl }

@[simp]
theorem mem_orderIsoAugmentedIwasawaAlgebraSubmodule_iff
    {ρ : Representation A G V} [IsSmooth ρ] {S : Subrepresentation ρ} {v : V} :
    v ∈ ρ.orderIsoAugmentedIwasawaAlgebraSubmodule S ↔ v ∈ S :=
  Iff.rfl

@[simp]
theorem mem_orderIsoAugmentedIwasawaAlgebraSubmodule_symm_iff
    {ρ : Representation A G V} [IsSmooth ρ]
    {N : letI := ρ.augmentedIwasawaAlgebraModule; Submodule (augmentedIwasawaAlgebra A G) V}
    {v : V} :
    v ∈ ρ.orderIsoAugmentedIwasawaAlgebraSubmodule.symm N ↔ v ∈ N :=
  Iff.rfl

end Representation

/-- **The `A⟨G⟩`-module carried by a subrepresentation is canonically its corresponding
`A⟨G⟩`-submodule.** -/
noncomputable def Subrepresentation.equivAugmentedIwasawaAlgebraSubmodule
    {ρ : Representation A G V} [Representation.IsSmooth ρ] (S : Subrepresentation ρ) :
    letI := S.toRepresentation.augmentedIwasawaAlgebraModule
    letI := ρ.augmentedIwasawaAlgebraModule
    S.toSubmodule ≃ₗ[augmentedIwasawaAlgebra A G]
      ρ.orderIsoAugmentedIwasawaAlgebraSubmodule S :=
  letI := S.toRepresentation.augmentedIwasawaAlgebraModule
  letI := ρ.augmentedIwasawaAlgebraModule
  { toFun := fun x ↦ ⟨x.val, x.property⟩
    invFun := fun x ↦ ⟨x.val, x.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun x v ↦ Subtype.ext <| by
      rw [S.toRepresentation.augmentedIwasawaAlgebraModule_smul, RingHom.id_apply,
        SetLike.val_smul, ρ.augmentedIwasawaAlgebraModule_smul]
      simpa only [Subrepresentation.coe_subtype] using
        S.subtype.map_asAugmentedIwasawaAlgebraHom x v }

/-- `equivAugmentedIwasawaAlgebraSubmodule` preserves the underlying element of `V`. -/
@[simp]
theorem Subrepresentation.coe_equivAugmentedIwasawaAlgebraSubmodule_apply
    {ρ : Representation A G V} [Representation.IsSmooth ρ] (S : Subrepresentation ρ)
    (x : S.toSubmodule) :
    (S.equivAugmentedIwasawaAlgebraSubmodule x : V) = (x : V) :=
  (rfl)

/-- The inverse of `equivAugmentedIwasawaAlgebraSubmodule` preserves the underlying element
of `V`. -/
@[simp]
theorem Subrepresentation.coe_equivAugmentedIwasawaAlgebraSubmodule_symm_apply
    {ρ : Representation A G V} [Representation.IsSmooth ρ] (S : Subrepresentation ρ)
    (x : ρ.orderIsoAugmentedIwasawaAlgebraSubmodule S) :
    (S.equivAugmentedIwasawaAlgebraSubmodule.symm x : V) = (x : V) :=
  (rfl)

/-- **Kernel compatibility.** The kernel of the `A⟨G⟩`-linear map attached to an intertwining map
is the `A⟨G⟩`-submodule corresponding to its kernel subrepresentation. -/
theorem Representation.IntertwiningMap.ker_toAugmentedIwasawaAlgebraLinearMap
    [IsSmooth ρ] [IsSmooth σ] (f : ρ.IntertwiningMap σ) :
    letI := ρ.augmentedIwasawaAlgebraModule
    letI := σ.augmentedIwasawaAlgebraModule
    LinearMap.ker f.toAugmentedIwasawaAlgebraLinearMap =
      ρ.orderIsoAugmentedIwasawaAlgebraSubmodule f.ker := by
  let := ρ.augmentedIwasawaAlgebraModule
  let := σ.augmentedIwasawaAlgebraModule
  ext v
  simp only [LinearMap.mem_ker, toAugmentedIwasawaAlgebraLinearMap_apply,
    mem_orderIsoAugmentedIwasawaAlgebraSubmodule_iff, Representation.IntertwiningMap.mem_ker]

/-- **Spans over `A⟨G⟩` and `A[G]` agree** on a smooth representation. -/
theorem Representation.mem_span_augmentedIwasawaAlgebra_iff (ρ : Representation A G V) [IsSmooth ρ]
    (S : Set V) (v : V) :
    letI := ρ.augmentedIwasawaAlgebraModule
    v ∈ Submodule.span (augmentedIwasawaAlgebra A G) S ↔
      ρ.asModuleEquiv.symm v ∈ Submodule.span A[G] (ρ.asModuleEquiv.symm '' S) := by
  let := ρ.augmentedIwasawaAlgebraModule
  let e := ρ.orderIsoAugmentedIwasawaAlgebraSubmodule.symm.trans
    Subrepresentation.subrepresentationSubmoduleOrderIso
  have hmem (M : Submodule (augmentedIwasawaAlgebra A G) V) (w : V) :
      ρ.asModuleEquiv.symm w ∈ e M ↔ w ∈ M := by
    dsimp only [e]
    rw [OrderIso.trans_apply, Subrepresentation.subrepresentationSubmoduleOrderIso_apply]
    rw [ρ.asModuleEquiv_symm_apply]
    exact (Subrepresentation.mem_asSubmodule_iff (v := w)).trans
      mem_orderIsoAugmentedIwasawaAlgebraSubmodule_symm_iff
  rw [Submodule.mem_span, Submodule.mem_span]
  refine (forall_congr' fun M ↦ ?_).trans e.surjective.forall.symm
  simp only [Set.subset_def, Set.forall_mem_image, SetLike.mem_coe, hmem]

/-- **Finite generation over `A⟨G⟩` and over `A[G]` coincide** for a smooth representation. -/
theorem Representation.finite_augmentedIwasawaAlgebra_iff_finite_asModule
    (ρ : Representation A G V) [IsSmooth ρ] :
    letI := ρ.augmentedIwasawaAlgebraModule
    Module.Finite (augmentedIwasawaAlgebra A G) V ↔ Module.Finite A[G] ρ.asModule := by
  let := ρ.augmentedIwasawaAlgebraModule
  let e := ρ.orderIsoAugmentedIwasawaAlgebraSubmodule.symm.trans
    Subrepresentation.subrepresentationSubmoduleOrderIso
  rw [Module.finite_def, Module.finite_def, Submodule.fg_iff_compact, Submodule.fg_iff_compact,
    ← e.map_top, e.isCompactElement_iff]

/-- A subrepresentation of a smooth representation is finitely generated as an `A⟨G⟩`-submodule
if and only if it is finitely generated over `A[G]`. -/
theorem Subrepresentation.fg_orderIsoAugmentedIwasawaAlgebraSubmodule_iff
    {ρ : Representation A G V} [Representation.IsSmooth ρ] (S : Subrepresentation ρ) :
    letI := ρ.augmentedIwasawaAlgebraModule
    (ρ.orderIsoAugmentedIwasawaAlgebraSubmodule S).FG ↔
      Module.Finite A[G] S.toRepresentation.asModule := by
  let := ρ.augmentedIwasawaAlgebraModule
  let := S.toRepresentation.augmentedIwasawaAlgebraModule
  rw [← Module.Finite.iff_fg]
  exact (Module.Finite.equiv_iff S.equivAugmentedIwasawaAlgebraSubmodule).symm.trans
    (Representation.finite_augmentedIwasawaAlgebra_iff_finite_asModule S.toRepresentation)

end Semiring
