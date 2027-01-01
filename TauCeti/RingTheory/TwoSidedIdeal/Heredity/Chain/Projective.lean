/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Basic
public import TauCeti.RingTheory.Jacobson.Semilocal
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.RingTheory.Ideal.Maps

/-!
# Heredity steps and the layers of modules

Let `I ≤ J` be two-sided ideals of a ring `A`. The layer of an `A`-module `M` is the submodule
`J (M ⧸ I M)` of `M ⧸ I M`. For a heredity step this layer is projective over `A ⧸ I` whenever `M`
is projective. Conversely, for an idempotent ideal `J` over a semilocal ring the step can be
tested on the layer of the regular module and the product `J (rad A) J` in `A`.

These statements express the conditions on the ideal `J ⧸ I` of `A ⧸ I` without leaving the
category of `A`-modules.
-/

public section

open scoped Pointwise

namespace TwoSidedIdeal

variable {A : Type*} [Ring A] {I J : TwoSidedIdeal A}

/-- In a heredity step from `I` to `J` the product `J (rad A) J` lies in `I`. -/
theorem IsHeredityStep.mul_jacobson_mul_le (h : IsHeredityStep I J) :
    J.asIdeal * Ring.jacobson A * J.asIdeal ≤ I.asIdeal := by
  have hf : Function.Surjective (Ideal.Quotient.mk I.asIdeal) := Ideal.Quotient.mk_surjective
  have hr := h.isLeftHeredity_map_mk.radical
  rw [Quotient.asIdeal_map_mk] at hr
  rw [← Ideal.mk_ker (I := I.asIdeal), ← Ideal.map_eq_bot_iff_le_ker,
    Ideal.map_mul_of_surjective hf, Ideal.map_mul_of_surjective hf, ← le_bot_iff]
  exact (Ideal.mul_mono_left (Ideal.mul_mono_right
    (Ideal.map_le_iff_le_comap.mpr (Ring.le_comap_jacobson _)))).trans_eq hr

section Layer

variable (I J) {M : Type*} [AddCommGroup M] [Module A M]

/-- Multiplication of a class in `M ⧸ I M` by the elements of the ideal `J ⧸ I`. -/
private def layerOfMem (m : M) :
    J.asIdeal.map (Ideal.Quotient.mk I.asIdeal) →ₗ[A]
      (J.asIdeal • (⊤ : Submodule A (M ⧸ I.asIdeal • (⊤ : Submodule A M))) : Submodule A _) :=
  LinearMap.codRestrict _ (((LinearMap.toSpanSingleton (A ⧸ I.asIdeal)
    (M ⧸ I.asIdeal • (⊤ : Submodule A M)) (Submodule.Quotient.mk m)).restrictScalars A).comp
      ((Submodule.subtype _).restrictScalars A)) fun x ↦ by
    obtain ⟨a, ha, hx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp
      x.property
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
      LinearMap.toSpanSingleton_apply, ← hx, TauCeti.quotient_mk_smul_of_isScalarTower]
    exact Submodule.smul_mem_smul (N := (⊤ : Submodule A (M ⧸ I.asIdeal • (⊤ : Submodule A M))))
      ha Submodule.mem_top

private theorem coe_layerOfMem (m : M) (x : J.asIdeal.map (Ideal.Quotient.mk I.asIdeal)) :
    (layerOfMem I J m x : M ⧸ I.asIdeal • (⊤ : Submodule A M)) =
      (x : A ⧸ I.asIdeal) • Submodule.Quotient.mk m := rfl

private theorem smul_top_le_ker (φ : M →ₗ[A] A) :
    I.asIdeal • (⊤ : Submodule A M) ≤ Submodule.comap φ I.asIdeal :=
  Submodule.smul_le.mpr fun a ha m _ ↦ by
    rw [Submodule.mem_comap, map_smul]
    exact Ideal.mul_mem_right _ _ ha

/-- The map from the layer of `M` to the ideal `J ⧸ I` induced by a functional on `M`. -/
private def layerToIdeal (φ : M →ₗ[A] A) :
    (J.asIdeal • (⊤ : Submodule A (M ⧸ I.asIdeal • (⊤ : Submodule A M))) : Submodule A _) →ₗ[A]
      J.asIdeal.map (Ideal.Quotient.mk I.asIdeal) :=
  LinearMap.codRestrict ((J.asIdeal.map (Ideal.Quotient.mk I.asIdeal)).restrictScalars A)
    ((Submodule.mapQ _ I.asIdeal φ (smul_top_le_ker I φ)).comp (Submodule.subtype _)) fun x ↦ by
    have h : J.asIdeal • (⊤ : Submodule A (M ⧸ I.asIdeal • (⊤ : Submodule A M))) ≤
        ((J.asIdeal.map (Ideal.Quotient.mk I.asIdeal)).restrictScalars A).comap
          (Submodule.mapQ _ I.asIdeal φ (smul_top_le_ker I φ)) := by
      refine Submodule.smul_le.mpr fun a ha y _ ↦ ?_
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [Submodule.mem_comap, ← Submodule.Quotient.mk_smul, Submodule.mapQ_apply, map_smul]
      exact Ideal.mem_map_of_mem (Ideal.Quotient.mk I.asIdeal) (Ideal.mul_mem_right (φ m) _ ha)
    exact h x.property

private theorem coe_layerToIdeal (φ : M →ₗ[A] A)
    (x : (J.asIdeal • (⊤ : Submodule A (M ⧸ I.asIdeal • (⊤ : Submodule A M))) :
      Submodule A _)) :
    (layerToIdeal I J φ x : A ⧸ I.asIdeal) =
      Submodule.mapQ _ I.asIdeal φ (smul_top_le_ker I φ) x := rfl

/-- A map from `M` to a free module induces a map from the layer of `M` to a sum of copies of the
ideal `J ⧸ I`, whose coordinates are those induced by the coordinates of the given map. -/
private theorem exists_layerToFinsupp {ι : Type*} (s : M →ₗ[A] ι →₀ A) :
    ∃ g : (J.asIdeal • (⊤ : Submodule A (M ⧸ I.asIdeal • (⊤ : Submodule A M))) :
        Submodule A _) →ₗ[A] ι →₀ J.asIdeal.map (Ideal.Quotient.mk I.asIdeal),
      ∀ x i, g x i = layerToIdeal I J ((FunLike.evalLinearMap A (ι →₀ A) i).comp s) x := by
  refine ⟨{ toFun := fun x ↦ Finsupp.ofSupportFinite
              (fun i ↦ layerToIdeal I J ((FunLike.evalLinearMap A (ι →₀ A) i).comp s) x) ?_
            map_add' := fun x y ↦ Finsupp.ext fun i ↦ (layerToIdeal I J _).map_add x y
            map_smul' := fun a x ↦ Finsupp.ext fun i ↦ (layerToIdeal I J _).map_smul a x },
    fun x i ↦ rfl⟩
  obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _
    (x : M ⧸ I.asIdeal • (⊤ : Submodule A M))
  refine (s p).support.finite_toSet.subset fun i hi ↦ ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  refine fun h ↦ hi (Subtype.ext ?_)
  rw [coe_layerToIdeal, ← hp, Submodule.mapQ_apply]
  exact congrArg Submodule.Quotient.mk h

variable {I J}
variable [Module (A ⧸ I.asIdeal)
    (J.asIdeal • (⊤ : Submodule A (M ⧸ I.asIdeal • (⊤ : Submodule A M))) : Submodule A _)]
  [IsScalarTower A (A ⧸ I.asIdeal)
    (J.asIdeal • (⊤ : Submodule A (M ⧸ I.asIdeal • (⊤ : Submodule A M))) : Submodule A _)]

/-- In a heredity step from `I` to `J` the layer `J (M ⧸ I M)` of a projective module `M` is
projective over `A ⧸ I`, for the structure induced by that of `A`. -/
theorem IsHeredityStep.projective_smul_top (h : IsHeredityStep I J) [Module.Projective A M] :
    Module.Projective (A ⧸ I.asIdeal)
      (J.asIdeal • (⊤ : Submodule A (M ⧸ I.asIdeal • (⊤ : Submodule A M))) : Submodule A _) := by
  have hJ : Module.Projective (A ⧸ I.asIdeal) (J.asIdeal.map (Ideal.Quotient.mk I.asIdeal)) := by
    have := h.isLeftHeredity_map_mk.projective
    have := Module.Projective.of_equiv' (asIdealLinearEquiv (J.map (Quotient.mk I)))
    rwa [Quotient.asIdeal_map_mk] at this
  -- A section of the free presentation makes the layer a retract of a sum of copies of `J ⧸ I`.
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := A) (P := M)).mp inferInstance
  obtain ⟨g, hg⟩ := exists_layerToFinsupp I J s
  refine Module.Projective.of_split (I.asIdeal.linearMapEquivLinearMapQuotient _ _ g)
    (I.asIdeal.linearMapEquivLinearMapQuotient _ _ (Finsupp.lsum ℕ (layerOfMem I J)))
    (LinearMap.ext fun x ↦ Subtype.ext ?_)
  rw [LinearMap.comp_apply, Ideal.linearMapEquivLinearMapQuotient_apply,
    Ideal.linearMapEquivLinearMapQuotient_apply]
  obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _
    (x : M ⧸ I.asIdeal • (⊤ : Submodule A M))
  have hx (m : M) : (g x m : A ⧸ I.asIdeal) = Submodule.Quotient.mk (s p m) := by
    rw [hg, coe_layerToIdeal, ← hp, Submodule.mapQ_apply]
    rfl
  have hsp : Submodule.Quotient.mk p =
      ∑ m ∈ (s p).support, (Submodule.Quotient.mk (s p m • m) :
        M ⧸ I.asIdeal • (⊤ : Submodule A M)) := by
    have h := LinearMap.congr_fun hs p
    rw [LinearMap.comp_apply, Finsupp.linearCombination_apply, LinearMap.id_apply] at h
    exact (congrArg (Submodule.mkQ _) h.symm).trans (map_sum _ _ _)
  have hsupp : (g x).support ⊆ (s p).support := fun m hm ↦ by
    rw [Finsupp.mem_support_iff] at hm ⊢
    exact fun h₀ ↦ hm (Subtype.ext ((hx m).trans (congrArg Submodule.Quotient.mk h₀)))
  rw [Finsupp.lsum_apply, Finsupp.sum_of_support_subset _ hsupp _ fun m _ ↦ map_zero _,
    Submodule.coe_sum, LinearMap.id_apply, ← hp, hsp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coe_layerOfMem, hx]
  rfl

/-- A test for heredity steps over a semilocal ring. Suppose that `J` is idempotent, that `M` is
isomorphic to the regular module and that its layer `J (M ⧸ I M)` is projective over `A ⧸ I`.
If moreover `I < J` and `J (rad A) J ≤ I`, then the pair is a heredity step. -/
theorem isHeredityStep_of_projective_smul_top [TauCeti.IsSemilocalRing A] (hlt : I < J)
    (hJ : J.asIdeal * J.asIdeal = J.asIdeal) (e : M ≃ₗ[A] A)
    [Module.Projective (A ⧸ I.asIdeal)
      (J.asIdeal • (⊤ : Submodule A (M ⧸ I.asIdeal • (⊤ : Submodule A M))) : Submodule A _)]
    (hr : J.asIdeal * Ring.jacobson A * J.asIdeal ≤ I.asIdeal) : IsHeredityStep I J := by
  let f := Ideal.Quotient.mk I.asIdeal
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have idem : J.asIdeal.map f * J.asIdeal.map f = J.asIdeal.map f := by
    rw [← Ideal.map_mul_of_surjective hf, hJ]
  have proj : Module.Projective (A ⧸ I.asIdeal) (J.asIdeal.map f) := by
    refine Module.Projective.of_split
      (I.asIdeal.linearMapEquivLinearMapQuotient _ _ (layerOfMem I J (e.symm 1)))
      (I.asIdeal.linearMapEquivLinearMapQuotient _ _ (layerToIdeal I J e.toLinearMap))
      (LinearMap.ext fun x ↦ Subtype.ext ?_)
    rw [LinearMap.comp_apply, Ideal.linearMapEquivLinearMapQuotient_apply,
      Ideal.linearMapEquivLinearMapQuotient_apply, coe_layerToIdeal, coe_layerOfMem]
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x : A ⧸ I.asIdeal)
    rw [LinearMap.id_apply, ← ha]
    refine (Submodule.mapQ_apply _ _ _ (a • e.symm 1)).trans ?_
    simp
  have rad : J.asIdeal.map f * Ring.jacobson (A ⧸ I.asIdeal) * J.asIdeal.map f = ⊥ := by
    rw [← f.map_jacobson_of_surjective hf, ← Ideal.map_mul_of_surjective hf,
      ← Ideal.map_mul_of_surjective hf, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hr
  -- The ring `A ⧸ I` is definitionally the quotient by the underlying left ideal.
  have hmap : (J.map (Quotient.mk I)).asIdeal = J.asIdeal.map f := Quotient.asIdeal_map_mk I J
  have proj' : Module.Projective (A ⧸ I) (J.map (Quotient.mk I)).asIdeal := hmap ▸ proj
  exact isHeredityStep_iff.mpr ⟨hlt, hmap ▸ idem,
    Module.Projective.of_equiv' (asIdealLinearEquiv (J.map (Quotient.mk I))).symm, hmap ▸ rad⟩

end Layer

end TwoSidedIdeal
