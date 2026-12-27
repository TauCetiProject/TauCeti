/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.Algebra.Subalgebra.Span
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Base change of Picard groups

For a ring homomorphism `f : R →+* S`, Mathlib's `CommRing.Pic.mapRingHom f` sends the class of an
invertible `R`-module `M` to the class of `S ⊗[R] M`. This file identifies the base change through
a spanning semilinear map, and packages the base change along a ring isomorphism as an isomorphism
of Picard groups.

## Main declarations

* `CommRing.Pic.mapRingHom_mk_eq_mk`: if an `f`-semilinear map `M → N` to an invertible module
  spans it, then `N` represents the base change of `M` along `f` in the Picard group.
* `CommRing.Pic.mapRingEquiv`: the isomorphism of Picard groups induced by a ring isomorphism.
* `CommRing.Pic.mapRingHom_quotientMk_ker_bijective_iff`: base change along a surjective ring
  homomorphism `f` is bijective on Picard groups exactly when reduction modulo `ker f` is.
* `CommRing.Pic.mapRingHom_bijective_of_comp_eq_comp`: in a commutative square
  `g ∘ f = v ∘ u` of semirings, if base change along `u` and `v` is bijective and base change along
  `g` is injective on Picard groups, then base change along `f` is bijective on Picard groups.
* `Subalgebra.exists_baseChange_eq_smul_of_subsingleton_pic`: invertible ideals become
  principal after base change to a subalgebra with trivial Picard group.
-/

public section

noncomputable section

open Module TensorProduct

namespace CommRing.Pic

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {f : R →+* S}
  {M N : Type*} [AddCommMonoid M] [Module R M] [Module.Invertible R M]
  [AddCommMonoid N] [Module S N] [Module.Invertible S N]

/-- Let `f : R →+* S`, let `M` be an invertible `R`-module and `N` an invertible `S`-module. If an
`f`-semilinear map `g : M → N` has image spanning `N` over `S`, then `N` represents the base
change of `M` along `f` in the Picard group of `S`. -/
theorem mapRingHom_mk_eq_mk (g : M →ₛₗ[f] N) (hg : Submodule.span S (Set.range g) = ⊤) :
    mapRingHom f (Pic.mk R M) = Pic.mk S N := by
  algebraize [f]
  let := Module.restrictScalars R S N
  have := IsScalarTower.restrictScalars R S N
  let l : M →ₗ[R] N :=
    { toFun := g, map_add' := g.map_add
      map_smul' r x := by
        rw [g.map_smulₛₗ, RingHom.id_apply, ← algebraMap_smul S r (g x),
          RingHom.algebraMap_toAlgebra] }
  have hl : Function.Surjective (l.liftBaseChange S) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hg, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ x, by simp [l]⟩
  rw [← RingHom.algebraMap_toAlgebra f, mapRingHom_algebraMap, mapAlgebra_apply, mk_eq_mk_iff]
  exact ⟨AlgebraTensorModule.congr (.refl S S) (mk.linearEquiv R M) ≪≫ₗ
    .ofBijective _ (Module.Invertible.bijective_of_surjective hl)⟩

/-- A ring isomorphism `e : R ≃+* S` induces an isomorphism of Picard groups, sending the class of
an invertible module `M` to the class of `S ⊗[R] M`. -/
def mapRingEquiv (e : R ≃+* S) : Pic R ≃* Pic S :=
  MonoidHom.toMulEquiv (mapRingHom e) (mapRingHom e.symm)
    (by rw [mapRingHom_comp_mapRingHom, RingEquiv.symm_comp, mapRingHom_id])
    (by rw [mapRingHom_comp_mapRingHom, RingEquiv.comp_symm, mapRingHom_id])

@[simp]
theorem mapRingEquiv_apply (e : R ≃+* S) (L : Pic R) : mapRingEquiv e L = mapRingHom e L :=
  (rfl)

/-- As a function, `mapRingEquiv e` is base change along the ring homomorphism underlying `e`. -/
@[simp]
theorem coe_mapRingEquiv (e : R ≃+* S) : ⇑(mapRingEquiv e) = mapRingHom e :=
  funext (mapRingEquiv_apply e)

@[simp]
theorem mapRingEquiv_symm (e : R ≃+* S) : (mapRingEquiv e).symm = mapRingEquiv e.symm :=
  (rfl)

/-- Let `g ∘ f = v ∘ u` be a commutative square of semirings. If base change along `u` and `v` is
bijective and base change along `g` is injective on Picard groups, then base change along `f` is
bijective on Picard groups. -/
theorem mapRingHom_bijective_of_comp_eq_comp {A B C D : Type*} [CommSemiring A] [CommSemiring B]
    [CommSemiring C] [CommSemiring D] {f : A →+* B} {g : B →+* D} {u : A →+* C} {v : C →+* D}
    (h : g.comp f = v.comp u) (hg : Function.Injective (mapRingHom g))
    (hu : Function.Bijective (mapRingHom u)) (hv : Function.Bijective (mapRingHom v)) :
    Function.Bijective (mapRingHom f) := by
  refine Function.Bijective.of_comp_left (f := mapRingHom g) ?_ hg
  rw [← MonoidHom.coe_comp, mapRingHom_comp_mapRingHom, h, ← mapRingHom_comp_mapRingHom,
    MonoidHom.coe_comp]
  exact hv.comp hu

/-- Base change along a surjective ring homomorphism `f` is bijective on Picard groups if and only
if reduction modulo the kernel of `f` is. -/
theorem mapRingHom_quotientMk_ker_bijective_iff {R S : Type*} [CommRing R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Surjective f) :
    Function.Bijective (mapRingHom (Ideal.Quotient.mk (RingHom.ker f))) ↔
      Function.Bijective (mapRingHom f) := by
  rw [← RingHom.quotientKerEquivOfSurjective_symm_comp hf, ← mapRingHom_comp_mapRingHom,
    MonoidHom.coe_comp, RingEquiv.toRingHom_eq_coe, ← coe_mapRingEquiv]
  exact (mapRingEquiv _).bijective.of_comp_iff' _

end CommRing.Pic

open scoped Pointwise
open Submodule

/-- If the base change of a subalgebra has trivial Picard group, every invertible submodule
over the original subalgebra becomes principal after base change, with a generator invertible
in the ambient algebra. In particular this applies to the completions of an order, which are
semilocal even when the completed algebra splits. -/
theorem Subalgebra.exists_baseChange_eq_smul_of_subsingleton_pic
    {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (Λ : Subalgebra R A)
    (S : Type*) [CommSemiring S] [Algebra R S] [Subsingleton (CommRing.Pic (Λ.baseChange S))]
    (I : (Submodule Λ A)ˣ) :
    ∃ u : (S ⊗[R] A)ˣ, (I.val.restrictScalars R).baseChange S =
      u • (Λ.baseChange S).toSubmodule := by
  -- The completed submodule is stable under the completed subalgebra.
  let P (J : Submodule Λ A) : Submodule (Λ.baseChange S) (S ⊗[R] A) :=
    { ((J.restrictScalars R).baseChange S).toAddSubmonoid with
      smul_mem' := by
        intro a x hx
        rw [Subalgebra.smul_def, smul_eq_mul]
        have h := mul_mem_mul ((Subalgebra.mem_toSubmodule _).mpr a.property)
          (hx : x ∈ (J.restrictScalars R).baseChange S)
        rwa [Subalgebra.toSubmodule_baseChange, ← baseChange_mul,
          ← Subalgebra.restrictScalars_one, ← Submodule.restrictScalars_mul, one_mul] at h }
  have hP (J : Submodule Λ A) :
      (P J).restrictScalars S = (J.restrictScalars R).baseChange S :=
    -- `P` keeps the additive submonoid of the base change and only adds the scalar action.
    Submodule.ext fun x ↦ Submodule.restrictScalars_mem S (P J) x
  have hmul : P I.val * P I.inv = 1 := by
    apply Submodule.restrictScalars_injective S
    rw [Submodule.restrictScalars_mul, hP, hP, ← baseChange_mul, ← Submodule.restrictScalars_mul,
      I.val_inv, Subalgebra.restrictScalars_one, Subalgebra.restrictScalars_one,
      Subalgebra.toSubmodule_baseChange]
  let J := Units.mkOfMulEqOne _ _ hmul
  have hJ : J ∈ (unitsToPic (Λ.baseChange S) (S ⊗[R] A)).ker :=
    MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
  rw [ker_unitsToPic] at hJ
  obtain ⟨u, hu⟩ := hJ
  have he : span (Λ.baseChange S) {(u : S ⊗[R] A)} = P I.val := by
    simpa [J, Units.coe_map, Units.val_mkOfMulEqOne, spanSingleton_apply] using
      congrArg Units.val hu
  refine ⟨u, ?_⟩
  rw [← hP, ← he, Subalgebra.restrictScalars_span_singleton, Units.smul_def]
