/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Commensurated
public import TauCeti.RepresentationTheory.HeckeAlgebra.Level
import TauCeti.RepresentationTheory.Intertwining

/-!
# Testing a character of the spherical Hecke algebra

The spherical Hecke algebra at `K` acts through a prescribed character if the fixed space
is nonzero and every operator acts on the entire fixed space as the prescribed scalar.
When every double coset is a finite union of left cosets,
`Representation.hasSphericalCharacter_iff_doubleCosetOperator` reduces the test to the
double coset operators. `Representation.hasSphericalCharacter_iff_of_isCosetSystem` tests
only a family of representatives covering all double cosets, using a finite system of
left cosets for each. For the level algebra, the kernel of `x ↦ f x⁻¹` must act on the
right as the scalar `χ f` for every Hecke function `f`
(`Representation.hasSphericalCharacter_iff_rightAction`). A character passes from `σ` to `π` along
a family of intertwining maps `π → σ` that separates the vectors of `π`, if `π` has nonzero fixed
vectors (`Representation.HasSphericalCharacter.of_forall_intertwiningMap`).
-/

public section

open TauCeti Subgroup.HeckeFunctionAlgebra

universe u

variable {G : Type u} [Group G] {K : Subgroup G}

section Semiring

variable {A V W : Type*} [CommSemiring A] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W]

namespace Representation

variable (π : Representation A G V) (K) (χ : K.HeckeFunctionAlgebra A →ₐ[A] A)

/-- The fixed space at `K` is nonzero and the Hecke algebra acts on it through `χ`. -/
structure HasSphericalCharacter : Prop where
  /-- There are nonzero fixed vectors. -/
  nontrivial : Nontrivial (weightSpace (π.comp K.subtype) 1)
  /-- Every fixed vector transforms by the character. -/
  heckeAction_apply : ∀ (f : K.HeckeFunctionAlgebra A) (v : ↥(weightSpace (π.comp K.subtype) 1)),
    π.heckeAction K f v = χ f • v

/-- The condition in terms of the operators `π.heckeOp K f` on fixed vectors in `V`. -/
theorem hasSphericalCharacter_iff :
    π.HasSphericalCharacter K χ ↔
      Nontrivial (weightSpace (π.comp K.subtype) 1) ∧
        ∀ (f : K.HeckeFunctionAlgebra A) (v : V), v ∈ weightSpace (π.comp K.subtype) 1 →
          π.heckeOp K f v = χ f • v := by
  refine ⟨fun h ↦ ⟨h.nontrivial, fun f v hv ↦ ?_⟩, fun h ↦ ⟨h.1, fun f v ↦ ?_⟩⟩
  · simpa only [coe_heckeAction_apply, Submodule.coe_smul_of_tower] using
      congrArg Subtype.val (h.heckeAction_apply f ⟨v, hv⟩)
  · apply Subtype.ext
    rw [coe_heckeAction_apply, Submodule.coe_smul]
    exact h.2 f v v.property

variable {π K χ} {σ : Representation A G W}

/-- Uniqueness holds whenever the action of the coefficients on the fixed space is faithful. -/
theorem HasSphericalCharacter.unique
    [FaithfulSMul A ↥(weightSpace (π.comp K.subtype) 1)]
    (h : π.HasSphericalCharacter K χ) {ψ : K.HeckeFunctionAlgebra A →ₐ[A] A}
    (h' : π.HasSphericalCharacter K ψ) : χ = ψ :=
  AlgHom.ext fun f ↦ eq_of_smul_eq_smul fun v : ↥(weightSpace (π.comp K.subtype) 1) ↦
    (h.heckeAction_apply f v).symm.trans (h'.heckeAction_apply f v)

/-- **Spherical characters pull back along jointly injective families of intertwining maps.** If the
Hecke algebra acts through `χ` on the fixed vectors of `σ`, and the intertwining maps `Φ i : π → σ`
separate the vectors of `π`, then it acts through `χ` on the fixed vectors of `π`, provided that
there are nonzero ones. For a single map this is the case of a subrepresentation. -/
theorem HasSphericalCharacter.of_forall_intertwiningMap {ι : Sort*}
    (h : σ.HasSphericalCharacter K χ) (Φ : ι → π.IntertwiningMap σ)
    (hΦ : ∀ v w, (∀ i, Φ i v = Φ i w) → v = w)
    (hπ : Nontrivial (weightSpace (π.comp K.subtype) 1)) : π.HasSphericalCharacter K χ := by
  rw [hasSphericalCharacter_iff] at h ⊢
  refine ⟨hπ, fun f v hv ↦ hΦ _ _ fun i ↦ ?_⟩
  have hv' : Φ i v ∈ weightSpace (σ.comp K.subtype) 1 := by
    rw [mem_weightSpace_comp_subgroup_subtype_one_iff] at hv ⊢
    exact fun k hk ↦ (Φ i).stabilizer_le v (hv k hk)
  have heq := heckeOperator_apply_map (ρ := π) (ρ' := σ) f.isHeckeFunction.finite_support
    (Φ i).toLinearMap (fun g _ ↦ (Φ i).isIntertwining _ _ g) v
  rwa [π.heckeOperator_apply_eq_heckeOp f.isHeckeFunction.finite_support,
    σ.heckeOperator_apply_eq_heckeOp f.isHeckeFunction.finite_support,
    IntertwiningMap.toLinearMap_apply, IntertwiningMap.toLinearMap_apply, h.2 f _ hv',
    ← map_smul] at heq

/-- Transport the character through an equivalence of representations. -/
theorem HasSphericalCharacter.map (h : π.HasSphericalCharacter K χ)
    (e : π.Equiv σ) : σ.HasSphericalCharacter K χ := by
  rw [hasSphericalCharacter_iff] at h ⊢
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
    f.isHeckeFunction.finite_support e.toIntertwiningMap.toLinearMap
    (fun g _ ↦ IntertwiningMap.isIntertwining π σ e.toIntertwiningMap g) x
  rw [π.heckeOperator_apply_eq_heckeOp f.isHeckeFunction.finite_support,
    σ.heckeOperator_apply_eq_heckeOp f.isHeckeFunction.finite_support,
    hc f x ((he x).mp hw), map_smul] at heq
  simp only [IntertwiningMap.toLinearMap_apply, Equiv.coe_toIntertwiningMap] at heq
  exact heq.symm

/-- Isomorphic representations have the same characters of the spherical Hecke algebra. -/
theorem Equiv.hasSphericalCharacter_iff (e : π.Equiv σ) :
    π.HasSphericalCharacter K χ ↔ σ.HasSphericalCharacter K χ :=
  ⟨fun h ↦ h.map e, fun h ↦ h.map e.symm⟩

variable (π K χ)

section

variable [FiniteStabilizerOrbits G (G ⧸ K)]

/-- The character is `χ` iff the fixed space is nonzero and each double coset operator
`[K g K]` acts there by the scalar `χ (indicatorDoubleCoset K A g)`. -/
theorem hasSphericalCharacter_iff_doubleCosetOperator :
    π.HasSphericalCharacter K χ ↔
      Nontrivial (weightSpace (π.comp K.subtype) 1) ∧
        ∀ (g : G) (v : V), v ∈ weightSpace (π.comp K.subtype) 1 →
          π.doubleCosetOperator K g v = χ (indicatorDoubleCoset K A g) • v := by
  have he (g : G) (v : ↥(weightSpace (π.comp K.subtype) 1)) :
      (π.heckeAction K (indicatorDoubleCoset K A g) v : V) = π.doubleCosetOperator K g v := by
    rw [coe_heckeAction_apply, heckeOp_indicatorDoubleCoset]
  refine ⟨fun h ↦ ⟨h.nontrivial, fun g v hv ↦ ?_⟩, fun h ↦ ⟨h.1, fun f v ↦ ?_⟩⟩
  · rw [← he g ⟨v, hv⟩, h.heckeAction_apply, Submodule.coe_smul]
  · have H : (LinearMap.applyₗ v) ∘ₗ (π.heckeAction K).toLinearMap =
        χ.toLinearMap.smulRight v :=
      linearMap_ext fun g ↦ Subtype.ext (by
        simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply,
          LinearMap.smulRight_apply, Submodule.coe_smul]
        exact (he g v).trans (h.2 g v v.property))
    simpa using LinearMap.congr_fun H f

end

/-- A representation has character `χ` on the spherical Hecke algebra iff the fixed space
is nonzero and, for each `j`, the sum over the given representatives of `K (γ j) K / K`
acts by `χ` evaluated at the indicator of `K (γ j) K`. One system per double coset suffices. -/
theorem hasSphericalCharacter_iff_of_isCosetSystem
    {J : Type*} (γ : J → G) (hγ : ∀ g, ∃ j, g ∈ DoubleCoset.doubleCoset (γ j) K K)
    {ι : J → Type*} [∀ j, Fintype (ι j)] {r : ∀ j, ι j → G}
    (hr : ∀ j, K.IsCosetSystem K (γ j) (r j)) :
    letI := IsHeckeTriple.top_of_isCosetSystem γ hγ hr
    π.HasSphericalCharacter K χ ↔
      Nontrivial (weightSpace (π.comp K.subtype) 1) ∧
        ∀ (j : J) (v : V), v ∈ weightSpace (π.comp K.subtype) 1 →
          ∑ i, π (r j i) v = χ (indicatorDoubleCoset K A (γ j)) • v := by
  have := IsHeckeTriple.top_of_isCosetSystem γ hγ hr
  rw [hasSphericalCharacter_iff_doubleCosetOperator]
  refine and_congr_right fun _ ↦ ⟨fun h j v hv ↦ ?_, fun h g v hv ↦ ?_⟩
  · simpa only [doubleCosetOperator_apply_eq_finsum_of_isCosetSystem (hr j) hv,
      finsum_eq_sum_of_fintype] using h (γ j) v hv
  · obtain ⟨j, hj⟩ := hγ g
    have hi : indicatorDoubleCoset K A g = indicatorDoubleCoset K A (γ j) := by
      apply DFunLike.coe_injective
      rw [coe_indicatorDoubleCoset, coe_indicatorDoubleCoset, DoubleCoset.doubleCoset_eq_of_mem hj]
    have hg := (Subgroup.isCosetSystem_congr_of_mem hj).mpr (hr j)
    rw [doubleCosetOperator_apply_eq_finsum_of_isCosetSystem hg hv, finsum_eq_sum_of_fintype, hi]
    exact h j v hv

end Representation

end Semiring

namespace Representation

variable {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
  (π : Representation A G V) (K) (χ : K.HeckeFunctionAlgebra A →ₐ[A] A)
  [FiniteStabilizerOrbits G (G ⧸ K)]

/-- The character is `χ` iff the fixed space is nonzero and, for every Hecke function
`f`, the kernel of `x ↦ f x⁻¹` acts on the right on that space by the scalar `χ f`. -/
theorem hasSphericalCharacter_iff_rightAction :
    π.HasSphericalCharacter K χ ↔
      Nontrivial (invariants (π.comp K.subtype)) ∧
        ∀ (f : K.HeckeFunctionAlgebra A) (v : invariants (π.comp K.subtype)),
          (HeckeAlgebraLevel.rightAction π
            (MulOpposite.op (toLevelAlgEquiv K A (compInv K A f))) v : V) = χ f • (v : V) := by
  simp only [hasSphericalCharacter_iff, weightSpace_one,
    coe_rightAction_toLevelAlgEquiv_compInv]
  exact and_congr_right fun _ ↦ ⟨fun h f v ↦ h f _ v.property, fun h f v hv ↦ h f ⟨v, hv⟩⟩

end Representation
