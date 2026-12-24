/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.Level
import Mathlib.Algebra.BigOperators.Finprod
import TauCeti.RepresentationTheory.Intertwining

/-!
# Testing a spherical Hecke character

The spherical Hecke algebra at `K` acts through a prescribed character if the fixed space
is nonzero and every operator acts on the entire fixed space as the prescribed scalar.
When the double cosets are finite unions of left cosets, it suffices to test the indicators
of double cosets. For the right action by kernels this test uses inversion of the argument
of the Hecke function.
-/

public section

open TauCeti Subgroup.HeckeFunctionAlgebra

universe u

variable {G : Type u} [Group G] {K : Subgroup G}

section Semiring

variable {A V W : Type*} [CommSemiring A] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W]

/-- Linear maps on Hecke functions agree if they agree on double coset indicators. -/
theorem Subgroup.HeckeFunctionAlgebra.linearMap_ext [FiniteStabilizerOrbits G (G ⧸ K)]
    {p q : K.HeckeFunctionAlgebra A →ₗ[A] V}
    (h : ∀ g : G, p (indicatorDoubleCoset K A g) = q (indicatorDoubleCoset K A g)) :
    p = q := by
  ext f
  have hfin : Function.HasFiniteSupport fun d : DoubleCoset.Quotient (K : Set G) K ↦
      f d.out • indicatorDoubleCoset K A d.out :=
    (Subgroup.isHeckeFunction_iff_finite_doubleCoset.1 f.isHeckeFunction).2.subset
      fun _ hd hz ↦ hd (by simp [hz])
  rw [eq_finsum_smul_indicatorDoubleCoset f, map_finsum p hfin, map_finsum q hfin]
  exact finsum_congr fun d ↦ by rw [map_smul, map_smul, h]

namespace Representation

variable (π : Representation A G V) (K) (χ : K.HeckeFunctionAlgebra A →ₐ[A] A)

/-- The fixed space at `K` is nonzero and the Hecke algebra acts on it through `χ`. -/
structure HasSphericalHeckeCharacter : Prop where
  /-- There are nonzero fixed vectors. -/
  nontrivial : Nontrivial (weightSpace (π.comp K.subtype) 1)
  /-- Every fixed vector transforms by the character. -/
  heckeAction_apply : ∀ (f : K.HeckeFunctionAlgebra A) (v : ↥(weightSpace (π.comp K.subtype) 1)),
    π.heckeAction K f v = χ f • v

theorem hasSphericalHeckeCharacter_iff :
    π.HasSphericalHeckeCharacter K χ ↔
      Nontrivial (weightSpace (π.comp K.subtype) 1) ∧
        ∀ (f : K.HeckeFunctionAlgebra A) (v : V), v ∈ weightSpace (π.comp K.subtype) 1 →
          π.heckeOp K f v = χ f • v := by
  refine ⟨fun h ↦ ⟨h.nontrivial, fun f v hv ↦ ?_⟩, fun h ↦ ⟨h.1, fun f v ↦ ?_⟩⟩
  · simpa only [coe_heckeAction_apply, Submodule.coe_smul_of_tower] using
      congrArg Subtype.val (h.heckeAction_apply f ⟨v, hv⟩)
  · exact Subtype.ext ((π.coe_heckeAction_apply K f v).trans (h.2 f v v.property))

variable {π K χ} {σ : Representation A G W}

/-- Uniqueness holds whenever the action of the coefficients on the fixed space is faithful. -/
theorem HasSphericalHeckeCharacter.unique
    [FaithfulSMul A ↥(weightSpace (π.comp K.subtype) 1)]
    (h : π.HasSphericalHeckeCharacter K χ) {ψ : K.HeckeFunctionAlgebra A →ₐ[A] A}
    (h' : π.HasSphericalHeckeCharacter K ψ) : χ = ψ :=
  AlgHom.ext fun f ↦ eq_of_smul_eq_smul fun v : ↥(weightSpace (π.comp K.subtype) 1) ↦
    (h.heckeAction_apply f v).symm.trans (h'.heckeAction_apply f v)

/-- Transport the character through an equivalence of representations. -/
theorem HasSphericalHeckeCharacter.map (h : π.HasSphericalHeckeCharacter K χ)
    (e : π.Equiv σ) : σ.HasSphericalHeckeCharacter K χ := by
  rw [hasSphericalHeckeCharacter_iff] at h ⊢
  have he (v : V) : e v ∈ weightSpace (σ.comp K.subtype) 1 ↔
      v ∈ weightSpace (π.comp K.subtype) 1 := by
    simpa only [Equiv.res_apply] using
      (e.res K.subtype).apply_mem_weightSpace_iff (v := v) (c := 1)
  rw [Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff] at h ⊢
  obtain ⟨⟨v, hv, hv'⟩, hc⟩ := h
  refine ⟨⟨e v, (he _).mpr hv, (map_ne_zero_iff e (EquivLike.injective e)).mpr hv'⟩, ?_⟩
  intro f w hw
  obtain ⟨x, rfl⟩ := EquivLike.surjective e w
  have heq := heckeOperator_apply_map (ρ := π) (ρ' := σ)
    f.isHeckeFunction.finite_support e.toLinearEquiv.toLinearMap
    (fun g _ ↦ IntertwiningMap.isIntertwining π σ e.toIntertwiningMap g) x
  rw [π.heckeOperator_apply_eq_heckeOp f.isHeckeFunction.finite_support,
    σ.heckeOperator_apply_eq_heckeOp f.isHeckeFunction.finite_support,
    hc f x ((he x).mp hw), map_smul] at heq
  exact heq.symm

theorem Equiv.hasSphericalHeckeCharacter_iff (e : π.Equiv σ) :
    π.HasSphericalHeckeCharacter K χ ↔ σ.HasSphericalHeckeCharacter K χ :=
  ⟨fun h ↦ h.map e, fun h ↦ h.map e.symm⟩

variable (π K χ) [FiniteStabilizerOrbits G (G ⧸ K)]

/-- Testing all double coset operators suffices to determine the action on the fixed space. -/
theorem hasSphericalHeckeCharacter_iff_doubleCosetOperator :
    π.HasSphericalHeckeCharacter K χ ↔
      Nontrivial (weightSpace (π.comp K.subtype) 1) ∧
        ∀ (g : G) (v : V), v ∈ weightSpace (π.comp K.subtype) 1 →
          π.doubleCosetOperator K g v = χ (indicatorDoubleCoset K A g) • v := by
  have he (g : G) (v : ↥(weightSpace (π.comp K.subtype) 1)) :
      (π.heckeAction K (indicatorDoubleCoset K A g) v : V) = π.doubleCosetOperator K g v := by
    rw [coe_heckeAction_apply, ← π.heckeOperator_apply_eq_heckeOp
      (indicatorDoubleCoset K A g).isHeckeFunction.finite_support, coe_indicatorDoubleCoset,
      doubleCosetOperator_def]
  refine ⟨fun h ↦ ⟨h.nontrivial, fun g v hv ↦ ?_⟩, fun h ↦ ⟨h.1, fun f v ↦ ?_⟩⟩
  · rw [← he g ⟨v, hv⟩, h.heckeAction_apply]
    rfl
  · have H : (LinearMap.applyₗ v) ∘ₗ (π.heckeAction K).toLinearMap =
        χ.toLinearMap.smulRight v :=
      linearMap_ext fun g ↦ Subtype.ext ((he g v).trans (h.2 g v v.property))
    exact LinearMap.congr_fun H f

end Representation

end Semiring

namespace Representation

variable {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
  (π : Representation A G V) (K) (χ : K.HeckeFunctionAlgebra A →ₐ[A] A)
  [FiniteStabilizerOrbits G (G ⧸ K)]

/-- For the right action of the level Hecke algebra, the kernel is attached to
`x ↦ f x⁻¹` when the scalar is `χ f`. -/
theorem hasSphericalHeckeCharacter_iff_level :
    π.HasSphericalHeckeCharacter K χ ↔
      Nontrivial (invariants (π.comp K.subtype)) ∧
        ∀ (f : K.HeckeFunctionAlgebra A) (v : invariants (π.comp K.subtype)),
          (HeckeAlgebraLevel.rightAction π
            (MulOpposite.op (toLevelAlgEquiv K A (compInv K A f))) v : V) = χ f • (v : V) := by
  simp only [hasSphericalHeckeCharacter_iff, weightSpace_one,
    coe_rightAction_toLevelAlgEquiv_compInv]
  exact and_congr_right fun _ ↦ ⟨fun h f v ↦ h f _ v.property, fun h f v hv ↦ h f ⟨v, hv⟩⟩

end Representation
