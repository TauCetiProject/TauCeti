/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Commensurated
public import TauCeti.RepresentationTheory.HeckeAlgebra.Level
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.RepresentationTheory.HeckeOperator.Pullback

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
vectors (`Representation.HasSphericalCharacter.of_forall_intertwiningMap`). In particular it passes
to every subrepresentation with nonzero fixed vectors
(`Representation.HasSphericalCharacter.of_injective`).
An isomorphism of groups transports spherical characters
(`Representation.hasSphericalCharacter_comp_mulEquiv_iff`).
The character determines the matrix coefficients of the fixed vectors up to the index of a double
coset (`Representation.HasSphericalCharacter.relIndex_smul_map_apply`).

On a torsion-free module over a commutative ring without zero divisors, for instance a vector space,
the algebra acts through a unique character exactly when the fixed space is nonzero and every
element acts on it by a scalar (`Representation.existsUnique_hasSphericalCharacter_iff`).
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

open scoped Pointwise in
/-- **Matrix coefficients of spherical vectors.** Let the Hecke algebra act on the `K`-fixed vectors
of `π` through `χ`, let `v` be `K`-fixed and let `l` be a `K`-invariant linear map. Then
`[K : K ∩ g K g⁻¹] • l (π g v) = χ (1_{K g K}) • l v`, over any coefficients. -/
theorem HasSphericalCharacter.relIndex_smul_map_apply (h : π.HasSphericalCharacter K χ) {v : V}
    (hv : v ∈ weightSpace (π.comp K.subtype) 1) (l : V →ₗ[A] W)
    (hl : ∀ k ∈ K, ∀ w, l (π k w) = l w) (g : G) [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] :
    (ConjAct.toConjAct g • K).relIndex K • l (π g v) = χ (indicatorDoubleCoset K A g) • l v := by
  rw [← map_smul l, ← ((π.hasSphericalCharacter_iff K χ).1 h).2 _ v hv,
    heckeOp_indicatorDoubleCoset]
  simpa using (π.map_doubleCosetOperator_apply l.toAddMonoidHom (fun k hk ↦ by simp [hl k hk])
    hv).symm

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
there are nonzero ones. For a single map this is
`Representation.HasSphericalCharacter.of_injective`. -/
theorem HasSphericalCharacter.of_forall_intertwiningMap {ι : Sort*}
    (h : σ.HasSphericalCharacter K χ) (Φ : ι → π.IntertwiningMap σ)
    (hΦ : ∀ v w, (∀ i, Φ i v = Φ i w) → v = w)
    (hπ : Nontrivial (weightSpace (π.comp K.subtype) 1)) : π.HasSphericalCharacter K χ := by
  rw [hasSphericalCharacter_iff] at h ⊢
  refine ⟨hπ, fun f v hv ↦ hΦ _ _ fun i ↦ ?_⟩
  rw [(Φ i).apply_heckeOp, map_smul]
  refine h.2 f _ (mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun g hg ↦ ?_)
  rw [← (Φ i).isIntertwining, mem_weightSpace_comp_subgroup_subtype_one_iff.1 hv g hg]

/-- **The character passes to every subrepresentation with nonzero `K`-fixed vectors**, and more
generally to a representation with an injective intertwining map to `π`. -/
theorem HasSphericalCharacter.of_injective (h : π.HasSphericalCharacter K χ)
    (hσ : Nontrivial (weightSpace (σ.comp K.subtype) 1)) (T : IntertwiningMap σ π)
    (hT : Function.Injective T) : σ.HasSphericalCharacter K χ :=
  h.of_forall_intertwiningMap (fun _ : Unit ↦ T) (fun _ _ hvw ↦ hT (hvw ())) hσ

/-- Transport the character through an equivalence of representations. -/
theorem HasSphericalCharacter.map (h : π.HasSphericalCharacter K χ)
    (e : π.Equiv σ) : σ.HasSphericalCharacter K χ := by
  refine h.of_injective ?_ e.symm.toIntertwiningMap (EquivLike.injective e.symm)
  have := h.nontrivial
  rw [Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff] at this ⊢
  obtain ⟨v, hv, hv'⟩ := this
  exact ⟨e v, by simpa using (e.res K.subtype).apply_mem_weightSpace_iff.2 hv,
    (map_ne_zero_iff e (EquivLike.injective e)).2 hv'⟩

/-- Isomorphic representations have the same characters of the spherical Hecke algebra. -/
theorem Equiv.hasSphericalCharacter_iff (e : π.Equiv σ) :
    π.HasSphericalCharacter K χ ↔ σ.HasSphericalCharacter K χ :=
  ⟨fun h ↦ h.map e, fun h ↦ h.map e.symm⟩

/-- **Spherical characters under an isomorphism of groups.** For `e : G' ≃* G`, the Hecke algebra of
`(G', e⁻¹(K))` acts on the fixed vectors of `π ∘ e` through `χ` exactly when the Hecke algebra of
`(G, K)` acts on those of `π` through the corresponding character. -/
theorem hasSphericalCharacter_comp_mulEquiv_iff {G' : Type*} [Group G'] (e : G' ≃* G)
    {χ : (K.comap (e : G' →* G)).HeckeFunctionAlgebra A →ₐ[A] A} :
    HasSphericalCharacter (K.comap (e : G' →* G)) (π.comp (e : G' →* G)) χ ↔
      π.HasSphericalCharacter K (χ.comp (comapEquiv e).toAlgHom) := by
  have hw : weightSpace ((π.comp (e : G' →* G)).comp (K.comap (e : G' →* G)).subtype) 1 =
      weightSpace (π.comp K.subtype) 1 := by
    ext v
    simp only [mem_weightSpace_comp_subgroup_subtype_one_iff]
    exact e.forall_congr (by simp)
  rw [hasSphericalCharacter_iff, hasSphericalCharacter_iff, hw]
  refine and_congr_right fun _ ↦ (EquivLike.surjective (comapEquiv e)).forall.trans <|
    forall_congr' fun f ↦ forall₂_congr fun v hv ↦ ?_
  have h : heckeOperator (π.comp (e : G' →* G)) (K.comap (e : G' →* G)) (f ∘ e) v =
      π.heckeOperator K f v := heckeOperator_comp_apply (e : G' →* G)
    (QuotientGroup.mk_surjective.comp e.surjective) (fun g _ ↦ f.isHeckeFunction.mul_right g) hv
  rw [heckeOperator_apply_eq_heckeOp _ (f.isHeckeFunction.comp_mulEquiv e).finite_support,
    heckeOperator_apply_eq_heckeOp _ f.isHeckeFunction.finite_support] at h
  rw [coe_comapEquiv, ← h]
  simp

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
    have hg := (Subgroup.isCosetSystem_congr_of_mem hj).mpr (hr j)
    rw [doubleCosetOperator_apply_eq_finsum_of_isCosetSystem hg hv, finsum_eq_sum_of_fintype,
      indicatorDoubleCoset_eq_of_mem hj]
    exact h j v hv

end Representation

end Semiring

section TorsionFree

variable {k V : Type*} [CommRing k] [IsCancelMulZero k] [AddCommGroup V] [Module k V]
  [Module.IsTorsionFree k V]

namespace Representation

variable {π : Representation k G V}

/-- Let `V` be a torsion-free module over a commutative ring without zero divisors, for instance a
vector space. The Hecke algebra acts on the `K`-fixed vectors of `V` through a unique character
exactly when there is a nonzero `K`-fixed vector and every element of the Hecke algebra acts on them
by a scalar. -/
theorem existsUnique_hasSphericalCharacter_iff :
    (∃! χ, π.HasSphericalCharacter K χ) ↔ Nontrivial (weightSpace (π.comp K.subtype) 1) ∧
      ∀ T : K.HeckeFunctionAlgebra k, ∃ c : k, ∀ v ∈ weightSpace (π.comp K.subtype) 1,
        π.heckeOp K T v = c • v := by
  refine ⟨fun ⟨χ, hχ, _⟩ ↦ ⟨hχ.nontrivial, fun T ↦
    ⟨χ T, ((π.hasSphericalCharacter_iff K χ).1 hχ).2 T⟩⟩, fun ⟨_, h⟩ ↦ ?_⟩
  choose c hc using h
  obtain ⟨v, hv⟩ := exists_ne (0 : weightSpace (π.comp K.subtype) 1)
  have : FaithfulSMul k (weightSpace (π.comp K.subtype) 1) :=
    ⟨fun h ↦ smul_left_injective k hv (h v)⟩
  refine existsUnique_of_exists_of_unique
    ⟨(π.heckeAction K).eigenvalueHomOfJointEigenvector c v hv fun T ↦
      Module.End.mem_eigenspace_iff.2 (Subtype.ext (by simpa using hc T v v.property)), ?_⟩
    fun _ _ h h' ↦ h.unique h'
  exact (π.hasSphericalCharacter_iff K _).2 ⟨‹_›, fun T w hw ↦ by simpa using hc T w hw⟩

end Representation

end TorsionFree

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
