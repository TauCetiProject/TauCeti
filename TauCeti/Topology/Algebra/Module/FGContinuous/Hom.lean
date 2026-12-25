/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.FGContinuous.Tensor
import Mathlib.Topology.Separation.Connected

/-!
# Linear maps between modules of FG-continuous functions

Let `R` be a topological ring, `Λ` an `R`-algebra and `S` a topological space. For a `Λ`-module `M`,
the FG-continuous functions `S → M` (`TauCeti.FGContinuous`) form a module over the ring of
FG-continuous functions `S → Λ`. Write `M_S` and `Λ_S` for these two. This file computes the linear
maps between such modules: if `R` is noetherian and profinite, such as `ℤ_ℓ`, and `M` is finitely
generated over `Λ`, then a `Λ_S`-linear map `M_S → N_S` is the same as an FG-continuous family of
`Λ`-linear maps `M → N`, and so

`Hom_{Λ_S}(M_S, N_S) = Hom_Λ(M, N) ⊗[R] C(S, R)`.

In the language of condensed mathematics, `S ↦ M_S` is the relatively discrete condensed module
`M ⊗[R_disc] R`, and the formula says that the condensed module of maps from it to `S ↦ N_S` is
again relatively discrete, if `M` is finitely generated over `Λ`. This is an analogue for modules,
in degree `0`, of Proposition IX.1.2 of Fargues and Scholze, which concerns maps from a compact
object of the category of lisse sheaves on `Bun_G`; here `M` need only be finitely generated, not
perfect.

## Main definitions

* `TauCeti.instModuleFGContinuousSubmodule`: the module structure of `M_S` over `Λ_S`.
* `TauCeti.fgContinuousHomToLinearMap`: an FG-continuous family of linear maps `M → N` acts on the
  FG-continuous functions.
* `TauCeti.fgContinuousHomEquiv`: for a finitely generated module `M`, over a noetherian profinite
  ring `R`, this gives all the `Λ_S`-linear maps `M_S → N_S`.
* `TauCeti.tensorHomEquivFGContinuous`: the resulting equivalence
  `(M →ₗ[Λ] N) ⊗[R] C(S, R) ≃ₗ[R] (M_S →ₗ[Λ_S] N_S)`.

## Main results

* `TauCeti.span_range_constFGContinuousLinearMap`: over a noetherian profinite ring, `M_S` is
  generated over `Λ_S` by the constant functions.
* `TauCeti.fgContinuousHomToLinearMap_id`, `TauCeti.fgContinuousHomToLinearMap_comp`: families act
  compatibly with identities and composition.
* `TauCeti.fgContinuousSubmoduleComap_fgContinuousHomToLinearMap`,
  `TauCeti.fgContinuousSubmoduleComap_tensorHomEquivFGContinuous`: the action and the tensor formula
  are natural in `S`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1 and
  Proposition IX.1.2.
-/

public section

open scoped TensorProduct

namespace TauCeti

/-! ### FG-continuous families of linear maps -/

namespace FGContinuous

variable {R S Λ M N : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [TopologicalSpace S] [Semiring Λ] [AddCommGroup N] [Module R N] [Module Λ N]

/-- Evaluation of an FG-continuous family of linear maps at an FG-continuous function. -/
@[fun_prop]
theorem linearMap_apply [AddCommGroup M] [Module R M] [Module Λ M] [SMul R Λ] [IsScalarTower R Λ M]
    [IsScalarTower R Λ N] [SMulCommClass Λ R N] {f : S → M →ₗ[Λ] N} {m : S → M}
    (hf : FGContinuous R f) (hm : FGContinuous R m) : FGContinuous R fun s ↦ f s (m s) := by
  simpa using hf.map₂ hm (LinearMap.restrictScalarsₗ R Λ M N R)

/-- Pointwise composition of FG-continuous families of linear maps. -/
@[fun_prop]
theorem linearMap_comp [SMul R Λ] [IsScalarTower R Λ N] [SMulCommClass Λ R N] [AddCommMonoid M]
    [Module Λ M] {P : Type*} [AddCommGroup P] [Module R P] [Module Λ P] [IsScalarTower R Λ P]
    [SMulCommClass Λ R P] {g : S → N →ₗ[Λ] P} {f : S → M →ₗ[Λ] N} (hg : FGContinuous R g)
    (hf : FGContinuous R f) : FGContinuous R fun s ↦ g s ∘ₗ f s :=
  hg.map₂ hf (LinearMap.mk₂ R (fun g f ↦ g ∘ₗ f) (fun _ _ _ ↦ LinearMap.add_comp ..)
    (fun _ _ _ ↦ LinearMap.smul_comp ..) (fun _ _ _ ↦ LinearMap.comp_add ..)
    fun _ _ _ ↦ LinearMap.comp_smul ..)

end FGContinuous

variable {R S Λ M N P : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [TopologicalSpace S] [Ring Λ] [Algebra R Λ]
  [AddCommGroup M] [Module R M] [Module Λ M] [IsScalarTower R Λ M]
  [AddCommGroup N] [Module R N] [Module Λ N] [IsScalarTower R Λ N]
  [AddCommGroup P] [Module R P] [Module Λ P] [IsScalarTower R Λ P]

/-! ### The module of FG-continuous functions over the ring of FG-continuous functions -/

/-- FG-continuous functions to `Λ` act pointwise on those to a `Λ`-module. -/
instance instSMulFGContinuousSubmodule :
    SMul (fgContinuousSubalgebra R S Λ) (fgContinuousSubmodule R S M) where
  smul a m := ⟨fun s ↦ (a : S → Λ) s • (m : S → M) s, mem_fgContinuousSubmodule.2
    ((mem_fgContinuousSubalgebra.1 a.property).smul (mem_fgContinuousSubmodule.1 m.property))⟩

@[simp]
theorem fgContinuousSubmodule_smul_apply (a : fgContinuousSubalgebra R S Λ)
    (m : fgContinuousSubmodule R S M) (s : S) :
    ((a • m : fgContinuousSubmodule R S M) : S → M) s = (a : S → Λ) s • (m : S → M) s := (rfl)

/-- The FG-continuous functions to a `Λ`-module form a module over the ring of those to `Λ`. -/
instance instModuleFGContinuousSubmodule :
    Module (fgContinuousSubalgebra R S Λ) (fgContinuousSubmodule R S M) :=
  Subtype.val_injective.module _ (fgContinuousSubmodule R S M).subtype.toAddMonoidHom
    fun _ _ ↦ rfl

instance : IsScalarTower R (fgContinuousSubalgebra R S Λ) (fgContinuousSubmodule R S M) where
  smul_assoc _ _ _ := by ext; simp

/-- Restriction along a continuous map `π : T → S` is semilinear with respect to the restriction
map `TauCeti.fgContinuousComap R Λ π` on the FG-continuous functions to `Λ`. -/
theorem fgContinuousSubmoduleComap_smul {T : Type*} [TopologicalSpace T] (π : C(T, S))
    (a : fgContinuousSubalgebra R S Λ) (m : fgContinuousSubmodule R S M) :
    fgContinuousSubmoduleComap R M π (a • m) =
      fgContinuousComap R Λ π a • fgContinuousSubmoduleComap R M π m := by
  ext; simp

/-- The constant functions form a semilinear map for the constant functions to `Λ`. -/
theorem constFGContinuousLinearMap_smul (a : Λ) (m : M) :
    constFGContinuousLinearMap R S M (a • m) =
      constFGContinuous R S Λ a • constFGContinuousLinearMap R S M m := by
  ext; simp

/-- Over a noetherian profinite ring `R`, the FG-continuous functions to a `Λ`-module are generated
by the constant functions, over the ring of FG-continuous functions to `Λ`. -/
theorem span_range_constFGContinuousLinearMap [CompactSpace R] [TotallyDisconnectedSpace R]
    [IsNoetherianRing R] :
    Submodule.span (fgContinuousSubalgebra R S Λ)
      (Set.range (constFGContinuousLinearMap R S M)) = ⊤ := by
  refine eq_top_iff.2 fun f _ ↦ ?_
  obtain ⟨n, m, c, h⟩ := fgContinuous_iff_exists_sum_smul.1 (mem_fgContinuousSubmodule.1 f.property)
  have : f = ∑ i, ofContinuousMapFGContinuous R S Λ (c i) •
      constFGContinuousLinearMap R S M (m i) := by
    ext s
    simp [h]
  exact this ▸ sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m i, rfl⟩)

/-! ### The action of a family of linear maps -/

variable (R S Λ M N) in
/-- An FG-continuous family of `Λ`-linear maps `M → N` acts on FG-continuous functions, by
`(f m) s = f s (m s)`. The action is linear over the FG-continuous functions to `Λ`. -/
def fgContinuousHomToLinearMap :
    fgContinuousSubmodule R S (M →ₗ[Λ] N) →ₗ[R]
      fgContinuousSubmodule R S M →ₗ[fgContinuousSubalgebra R S Λ] fgContinuousSubmodule R S N where
  toFun f :=
    { toFun m := ⟨fun s ↦ (f : S → M →ₗ[Λ] N) s ((m : S → M) s), mem_fgContinuousSubmodule.2
        ((mem_fgContinuousSubmodule.1 f.property).linearMap_apply
          (mem_fgContinuousSubmodule.1 m.property))⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem fgContinuousHomToLinearMap_apply_apply (f : fgContinuousSubmodule R S (M →ₗ[Λ] N))
    (m : fgContinuousSubmodule R S M) (s : S) :
    (fgContinuousHomToLinearMap R S Λ M N f m : S → N) s =
      (f : S → M →ₗ[Λ] N) s ((m : S → M) s) := (rfl)

/-- The constant family of identity maps acts as the identity. -/
@[simp]
theorem fgContinuousHomToLinearMap_id :
    fgContinuousHomToLinearMap R S Λ M M (constFGContinuousLinearMap R S _ .id) = .id := by
  ext; simp

/-- Pointwise composition of families gives composition of the actions. -/
theorem fgContinuousHomToLinearMap_comp (g : fgContinuousSubmodule R S (N →ₗ[Λ] P))
    (f : fgContinuousSubmodule R S (M →ₗ[Λ] N)) :
    fgContinuousHomToLinearMap R S Λ M P
        ⟨fun s ↦ (g : S → N →ₗ[Λ] P) s ∘ₗ (f : S → M →ₗ[Λ] N) s, mem_fgContinuousSubmodule.2
          ((mem_fgContinuousSubmodule.1 g.property).linearMap_comp
            (mem_fgContinuousSubmodule.1 f.property))⟩ =
      fgContinuousHomToLinearMap R S Λ N P g ∘ₗ fgContinuousHomToLinearMap R S Λ M N f := by
  ext; simp

/-- The action of a family of linear maps is natural in the space. -/
theorem fgContinuousSubmoduleComap_fgContinuousHomToLinearMap {T : Type*} [TopologicalSpace T]
    (π : C(T, S)) (f : fgContinuousSubmodule R S (M →ₗ[Λ] N)) (m : fgContinuousSubmodule R S M) :
    fgContinuousSubmoduleComap R N π (fgContinuousHomToLinearMap R S Λ M N f m) =
      fgContinuousHomToLinearMap R T Λ M N (fgContinuousSubmoduleComap R _ π f)
        (fgContinuousSubmoduleComap R M π m) := by
  ext; simp

/-- A family of linear maps is determined by its action, already on the constant functions. -/
theorem fgContinuousHomToLinearMap_injective :
    Function.Injective (fgContinuousHomToLinearMap R S Λ M N) := fun f g h ↦ by
  ext s m
  simpa using congrArg (fun F ↦ (F (constFGContinuousLinearMap R S M m) : S → N) s) h

/-! ### All linear maps come from families -/

variable [CompactSpace R] [TotallyDisconnectedSpace R] [IsNoetherianRing R] [Module.Finite Λ M]

/-- Over a noetherian profinite ring, for a finitely generated `Λ`-module `M`, every map that is
linear over the FG-continuous functions to `Λ` comes from an FG-continuous family. -/
theorem fgContinuousHomToLinearMap_surjective :
    Function.Surjective (fgContinuousHomToLinearMap R S Λ M N) := fun F ↦ by
  -- The family is given by the values of `F` at the constant functions.
  let f (s : S) : M →ₗ[Λ] N :=
    { toFun m := (F (constFGContinuousLinearMap R S M m) : S → N) s
      map_add' := by simp
      map_smul' := by simp [constFGContinuousLinearMap_smul] }
  have hf : FGContinuous R f := fgContinuous_linearMap_iff.2 fun m ↦
    mem_fgContinuousSubmodule.1 (F (constFGContinuousLinearMap R S M m)).property
  refine ⟨⟨f, mem_fgContinuousSubmodule.2 hf⟩,
    LinearMap.ext_on_range span_range_constFGContinuousLinearMap fun m ↦ ?_⟩
  ext s
  simp [f]

variable (R S Λ M N) in
/-- Over a noetherian profinite ring `R`, such as `ℤ_ℓ`, and for a finitely generated `Λ`-module
`M`, the FG-continuous families of `Λ`-linear maps `M → N` are the linear maps from the
FG-continuous functions to `M` to those to `N`, over the ring of FG-continuous functions to `Λ`. -/
noncomputable def fgContinuousHomEquiv :
    fgContinuousSubmodule R S (M →ₗ[Λ] N) ≃ₗ[R]
      (fgContinuousSubmodule R S M →ₗ[fgContinuousSubalgebra R S Λ] fgContinuousSubmodule R S N) :=
  .ofBijective (fgContinuousHomToLinearMap R S Λ M N)
    ⟨fgContinuousHomToLinearMap_injective, fgContinuousHomToLinearMap_surjective⟩

@[simp]
theorem coe_fgContinuousHomEquiv :
    ⇑(fgContinuousHomEquiv R S Λ M N) = fgContinuousHomToLinearMap R S Λ M N := (rfl)

@[simp]
theorem fgContinuousHomEquiv_symm_fgContinuousHomToLinearMap
    (f : fgContinuousSubmodule R S (M →ₗ[Λ] N)) :
    (fgContinuousHomEquiv R S Λ M N).symm (fgContinuousHomToLinearMap R S Λ M N f) = f := by
  rw [← coe_fgContinuousHomEquiv, LinearEquiv.symm_apply_apply]

/-- The family that corresponds to a linear map acts as this map. -/
@[simp]
theorem fgContinuousHomToLinearMap_fgContinuousHomEquiv_symm
    (F : fgContinuousSubmodule R S M →ₗ[fgContinuousSubalgebra R S Λ]
      fgContinuousSubmodule R S N) :
    fgContinuousHomToLinearMap R S Λ M N ((fgContinuousHomEquiv R S Λ M N).symm F) = F := by
  rw [← coe_fgContinuousHomEquiv, LinearEquiv.apply_symm_apply]

/-- The family that corresponds to `F` is given by the values of `F` at the constant functions. -/
@[simp]
theorem fgContinuousHomEquiv_symm_apply_apply
    (F : fgContinuousSubmodule R S M →ₗ[fgContinuousSubalgebra R S Λ] fgContinuousSubmodule R S N)
    (s : S) (m : M) :
    ((fgContinuousHomEquiv R S Λ M N).symm F : S → M →ₗ[Λ] N) s m =
      (F (constFGContinuousLinearMap R S M m) : S → N) s := by
  obtain ⟨f, rfl⟩ := (fgContinuousHomEquiv R S Λ M N).surjective F
  simp

variable (R S Λ M N) in
/-- Over a noetherian profinite ring `R`, such as `ℤ_ℓ`, and for a finitely generated `Λ`-module
`M`, the linear maps from the FG-continuous functions to `M` to those to `N`, over the ring of
FG-continuous functions to `Λ`, form the module `Hom_Λ(M, N) ⊗[R] C(S, R)`. -/
noncomputable def tensorHomEquivFGContinuous :
    (M →ₗ[Λ] N) ⊗[R] C(S, R) ≃ₗ[R]
      (fgContinuousSubmodule R S M →ₗ[fgContinuousSubalgebra R S Λ] fgContinuousSubmodule R S N) :=
  tensorEquivFGContinuous R S (M →ₗ[Λ] N) ≪≫ₗ fgContinuousHomEquiv R S Λ M N

/-- The equivalence sends a tensor to the action of the family that it defines. -/
theorem tensorHomEquivFGContinuous_apply (x : (M →ₗ[Λ] N) ⊗[R] C(S, R)) :
    tensorHomEquivFGContinuous R S Λ M N x =
      fgContinuousHomToLinearMap R S Λ M N (tensorToFGContinuous R S _ x) := by
  simp [tensorHomEquivFGContinuous]

/-- The linear map defined by a pure tensor. -/
@[simp]
theorem tensorHomEquivFGContinuous_tmul_apply_apply (φ : M →ₗ[Λ] N) (c : C(S, R))
    (m : fgContinuousSubmodule R S M) (s : S) :
    (tensorHomEquivFGContinuous R S Λ M N (φ ⊗ₜ c) m : S → N) s = c s • φ ((m : S → M) s) := by
  simp [tensorHomEquivFGContinuous_apply]

/-- The tensor that corresponds to the action of a family of linear maps is the one that defines
this family. -/
@[simp]
theorem tensorHomEquivFGContinuous_symm_fgContinuousHomToLinearMap
    (f : fgContinuousSubmodule R S (M →ₗ[Λ] N)) :
    (tensorHomEquivFGContinuous R S Λ M N).symm (fgContinuousHomToLinearMap R S Λ M N f) =
      (tensorEquivFGContinuous R S _).symm f := by
  simp [LinearEquiv.symm_apply_eq, tensorHomEquivFGContinuous_apply]

/-- The equivalence is natural in the space. -/
theorem fgContinuousSubmoduleComap_tensorHomEquivFGContinuous {T : Type*} [TopologicalSpace T]
    (π : C(T, S)) (x : (M →ₗ[Λ] N) ⊗[R] C(S, R)) (m : fgContinuousSubmodule R S M) :
    fgContinuousSubmoduleComap R N π (tensorHomEquivFGContinuous R S Λ M N x m) =
      tensorHomEquivFGContinuous R T Λ M N ((π.compRightAlgHom R R).toLinearMap.lTensor _ x)
        (fgContinuousSubmoduleComap R M π m) := by
  ext
  simp [tensorHomEquivFGContinuous_apply, tensorToFGContinuous_lTensor_apply]

end TauCeti
