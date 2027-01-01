/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Character
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.RepresentationTheory.HeckeOperator.Pullback
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants

/-!
# The dual of a character of the spherical Hecke algebra

Let `K` be a subgroup of a group `G` for which every double coset is a finite union of left cosets.
The involution `f ↦ f^ι`, `f^ι x = f x⁻¹`, of the algebra of Hecke functions of `(G, K)` reverses
products, so every character `χ` of the algebra has a *dual character* `f ↦ χ (f^ι)`.

Suppose moreover that `G` has an automorphism `τ` with `τ g⁻¹ ∈ K g K` for all `g`, as in Gelfand's
trick. For `GL_n` over a nonarchimedean local field this holds for the inverse transpose. Then `K`
acts on a representation `π` through `χ` exactly if it acts through the dual character

* on `g ↦ π (τ g)`, and
* on every representation `σ` in duality with `π`, for an invariant pairing that is nondegenerate on
  the vectors fixed by `K`.

The second statement applies to the smooth dual of a smooth representation. It is proved for the
restriction along a homomorphism `ι : H → G` of the smooth dual of a representation of `G`, where
the image in `G` of the subgroup `K` of `H` is compact but need not be open. In the application `G`
is the group of points over the finite adeles and `H` the group of points at one place. A functional
that is smooth for `G` is then smooth for `H`, but not conversely, so this is not the smooth dual of
the restriction.

## Main definitions

* `Subgroup.HeckeFunctionAlgebra.dualCharacter`: the dual character `f ↦ χ (f^ι)`.

## Main results

* `Representation.hasSphericalCharacter_comp_mulEquiv_dualCharacter_iff`: the character of
  `g ↦ π (τ g)`.
* `Representation.hasSphericalCharacter_dualCharacter_iff_of_pairing`: the characters of two
  representations in duality.
* `Representation.hasSphericalCharacter_smoothDual_comp_iff`: the character of the smooth dual.

## References

* D. Bump, *Automorphic Forms and Representations*, §§4.2 and 4.6.
* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §§2.8–2.10.
-/

public section

open TauCeti Module Subgroup.HeckeFunctionAlgebra

namespace Subgroup.HeckeFunctionAlgebra

variable {G : Type*} [Group G] {K : Subgroup G} {A : Type*} [CommSemiring A]
  [FiniteStabilizerOrbits G (G ⧸ K)]

/-- **The dual character** `f ↦ χ (f^ι)`, `f^ι x = f x⁻¹`, of a character `χ` of the algebra of
Hecke functions. -/
noncomputable def dualCharacter (χ : K.HeckeFunctionAlgebra A →ₐ[A] A) :
    K.HeckeFunctionAlgebra A →ₐ[A] A :=
  .ofLinearMap (χ.toLinearMap ∘ₗ (compInv K A).toLinearMap) (by simp) (by simp [mul_comm])

@[simp]
theorem dualCharacter_apply (χ : K.HeckeFunctionAlgebra A →ₐ[A] A)
    (f : K.HeckeFunctionAlgebra A) : dualCharacter χ f = χ (compInv K A f) :=
  (rfl)

/-- Every character is the dual of its dual character. -/
@[simp]
theorem dualCharacter_dualCharacter (χ : K.HeckeFunctionAlgebra A →ₐ[A] A) :
    dualCharacter (dualCharacter χ) = χ := by
  ext f
  simp

end Subgroup.HeckeFunctionAlgebra

namespace Representation

section Twist

variable {G : Type*} [Group G] {K : Subgroup G} {A V : Type*} [CommSemiring A]
  [FiniteStabilizerOrbits G (G ⧸ K)] [AddCommMonoid V] [Module A V] {π : Representation A G V}
  {χ : K.HeckeFunctionAlgebra A →ₐ[A] A}

/-- **The spherical character of a twist.** If `τ` is an automorphism of `G` with `τ g⁻¹ ∈ K g K`
for all `g`, then the Hecke algebra acts on `g ↦ π (τ g)` through the dual of the character through
which it acts on `π`. -/
theorem hasSphericalCharacter_comp_mulEquiv_dualCharacter_iff (τ : G ≃* G)
    (hτ : ∀ g, ∃ a ∈ K, ∃ b ∈ K, τ g⁻¹ = a * g * b) :
    HasSphericalCharacter K (π.comp (τ : G →* G)) (dualCharacter χ) ↔
      π.HasSphericalCharacter K χ := by
  have hK : K.comap (τ : G →* G) = K :=
    Subgroup.ext (K.map_mem_iff_of_inv_mem_doubleCoset hτ)
  -- The two representations have the same fixed vectors.
  have hfix : weightSpace ((π.comp (τ : G →* G)).comp K.subtype) 1 =
      weightSpace (π.comp K.subtype) 1 := by
    ext v
    simp only [mem_weightSpace_comp_subgroup_subtype_one_iff]
    refine ⟨fun hv g hg ↦ ?_, fun hv g hg ↦ hv _ (hK.ge hg)⟩
    simpa using hv (τ.symm g) (hK.le (by simpa using hg))
  -- On them `f` acts for `π ∘ τ` as `f^ι` does for `π`, because `f = f^ι ∘ τ`.
  have key (f : K.HeckeFunctionAlgebra A) {v : V} (hv : v ∈ weightSpace (π.comp K.subtype) 1) :
      heckeOp (π.comp (τ : G →* G)) K f v = π.heckeOp K (compInv K A f) v := by
    have hf : ⇑f = compInv K A f ∘ (τ : G →* G) := by
      ext g
      simpa using (f.isHeckeFunction.apply_map_inv_of_doubleCoset τ hτ g).symm
    have h := heckeOperator_comp_apply (ρ := π) (K := K) (f := compInv K A f) (τ : G →* G)
      (QuotientGroup.mk_surjective.comp τ.surjective)
      (fun g k hk ↦ (compInv K A f).isHeckeFunction.mul_right g hk) hv
    rwa [hK, ← hf, heckeOperator_apply_eq_heckeOp _ f.isHeckeFunction.finite_support,
      heckeOperator_apply_eq_heckeOp _ (compInv K A f).isHeckeFunction.finite_support] at h
  rw [hasSphericalCharacter_iff, hasSphericalCharacter_iff, hfix,
    (compInv K A).surjective.forall]
  refine and_congr_right fun _ ↦ forall_congr' fun f ↦ forall₂_congr fun v hv ↦ ?_
  rw [key _ hv, dualCharacter_apply, compInv_compInv]

end Twist

section Pairing

variable {G : Type*} [Group G] {K : Subgroup G} {A V W Z : Type*} [CommRing A]
  [FiniteStabilizerOrbits G (G ⧸ K)] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  [AddCommGroup Z] [Module A Z] {π : Representation A G V} {σ : Representation A G W}
  {χ : K.HeckeFunctionAlgebra A →ₐ[A] A}

/-- One direction of `Representation.hasSphericalCharacter_dualCharacter_iff_of_pairing`. -/
private theorem HasSphericalCharacter.of_pairing (h : π.HasSphericalCharacter K χ) (τ : G ≃* G)
    (hτ : ∀ g, ∃ a ∈ K, ∃ b ∈ K, τ g⁻¹ = a * g * b) (B : V →ₗ[A] W →ₗ[A] Z)
    (hB : ∀ g v w, B (π g v) (σ g w) = B v w)
    (hl : ∀ v ∈ weightSpace (π.comp K.subtype) 1,
      (∀ w ∈ weightSpace (σ.comp K.subtype) 1, B v w = 0) → v = 0)
    (hr : ∀ w ∈ weightSpace (σ.comp K.subtype) 1,
      (∀ v ∈ weightSpace (π.comp K.subtype) 1, B v w = 0) → w = 0) :
    σ.HasSphericalCharacter K (dualCharacter χ) := by
  rw [hasSphericalCharacter_iff] at h ⊢
  refine ⟨?_, fun f w hw ↦ sub_eq_zero.1 <| hr _ ?_ fun v hv ↦ ?_⟩
  · by_contra hσ
    rw [Submodule.nontrivial_iff_ne_bot, not_not] at hσ
    exact Submodule.nontrivial_iff_ne_bot.1 h.1 <| (Submodule.eq_bot_iff _).2 fun v hv ↦
      hl v hv fun w hw ↦ by
        rw [hσ, Submodule.mem_bot] at hw
        rw [hw, map_zero]
  · refine sub_mem ?_ (Submodule.smul_mem _ _ hw)
    rw [mem_weightSpace_comp_subgroup_subtype_one_iff] at hw ⊢
    exact fun k hk ↦ σ.heckeOp_mem_fixed f.isHeckeFunction hw hk
  · have hadj := (compInv K A f).isHeckeFunction.heckeOp_adjoint τ hτ (σ := .id A) B
      (mem_weightSpace_comp_subgroup_subtype_one_iff.1 hv)
      (mem_weightSpace_comp_subgroup_subtype_one_iff.1 hw) hB
    simp only [h.2 _ v hv, compInv_apply, inv_inv, RingHom.id_apply, map_smul,
      LinearMap.smul_apply] at hadj
    rw [map_sub, map_smul, dualCharacter_apply, hadj, sub_self]

/-- **The spherical characters of two representations in duality.** Let `B` be an invariant pairing
of `π` and `σ` that is nondegenerate on the vectors fixed by `K`, and let `τ` be an automorphism of
`G` with `τ g⁻¹ ∈ K g K` for all `g`. Then the Hecke algebra acts on `σ` through the dual of the
character through which it acts on `π`. -/
theorem hasSphericalCharacter_dualCharacter_iff_of_pairing (τ : G ≃* G)
    (hτ : ∀ g, ∃ a ∈ K, ∃ b ∈ K, τ g⁻¹ = a * g * b) (B : V →ₗ[A] W →ₗ[A] Z)
    (hB : ∀ g v w, B (π g v) (σ g w) = B v w)
    (hl : ∀ v ∈ weightSpace (π.comp K.subtype) 1,
      (∀ w ∈ weightSpace (σ.comp K.subtype) 1, B v w = 0) → v = 0)
    (hr : ∀ w ∈ weightSpace (σ.comp K.subtype) 1,
      (∀ v ∈ weightSpace (π.comp K.subtype) 1, B v w = 0) → w = 0) :
    σ.HasSphericalCharacter K (dualCharacter χ) ↔ π.HasSphericalCharacter K χ :=
  ⟨fun h ↦ dualCharacter_dualCharacter χ ▸
    h.of_pairing τ hτ B.flip (fun g w v ↦ hB g v w) hr hl, fun h ↦ h.of_pairing τ hτ B hB hl hr⟩

end Pairing

section SmoothDual

variable {A G H V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [Group H] [AddCommGroup V] [Module A V] [Module.Projective A V] {ρ : Representation A G V}
  [IsSmooth ρ] {ι : H →* G} {K : Subgroup H} [FiniteStabilizerOrbits H (H ⧸ K)]
  {χ : K.HeckeFunctionAlgebra A →ₐ[A] A}

/-- **The spherical character of the smooth dual.** Let `ρ` be a smooth representation of `G`,
let `ι : H → G` be a homomorphism, and let `K` be a subgroup of `H` with compact image in `G`. If
`τ` is an automorphism of `H` with `τ g⁻¹ ∈ K g K` for all `g`, then the Hecke algebra of `(H, K)`
acts on the restriction along `ι` of the smooth dual of `ρ` through the dual of the character
through which it acts on the restriction of `ρ`. The pro-order of `ι(K)`, and that of one compact
open subgroup of `G`, must be invertible in the coefficient ring. -/
theorem hasSphericalCharacter_smoothDual_comp_iff (hK : IsCompact (K.map ι : Set G))
    (hKA : HasUnitProOrder A (K.map ι)) {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    (hUA : HasUnitProOrder A U) (τ : H ≃* H) (hτ : ∀ g, ∃ a ∈ K, ∃ b ∈ K, τ g⁻¹ = a * g * b) :
    HasSphericalCharacter (V := ρ.dual.smoothVectors.toSubmodule) K (ρ.smoothDual.comp ι)
      (dualCharacter χ) ↔ HasSphericalCharacter K (ρ.comp ι) χ := by
  have : CompactSpace (K.map ι) := isCompact_iff_compactSpace.1 hK
  have : IsSmooth (ρ.comp (K.map ι).subtype) := .comp continuous_subtypeVal
  have : IsSmooth (V := ρ.dual.smoothVectors.toSubmodule)
    (ρ.smoothDual.comp (K.map ι).subtype) := .comp continuous_subtypeVal
  let σ : Representation A (K.map ι) ρ.dual.smoothVectors.toSubmodule :=
    ρ.smoothDual.comp (K.map ι).subtype
  let B : V →ₗ[A] ρ.dual.smoothVectors.toSubmodule →ₗ[A] A :=
    ρ.dual.smoothVectors.toSubmodule.subtype.flip
  have hB (v : V) (l : ρ.dual.smoothVectors.toSubmodule) : B v l = l.val v := by simp [B]
  refine hasSphericalCharacter_dualCharacter_iff_of_pairing
    (W := ρ.dual.smoothVectors.toSubmodule) (σ := ρ.smoothDual.comp ι) τ hτ B
    (fun g v l ↦ ?_) (fun v hv h0 ↦ ?_) (fun l hl h0 ↦ ?_)
  · rw [hB, hB, MonoidHom.comp_apply, MonoidHom.comp_apply, smoothDual_apply_coe,
      ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  · -- Averaging a smooth functional over `ι(K)` does not change its value at a fixed vector.
    rw [mem_weightSpace_comp_subgroup_subtype_one_iff] at hv
    by_contra hv0
    obtain ⟨l, hl⟩ := ρ.exists_smoothDual_apply_ne_zero hU hUA hv0
    refine hl ((map_smoothAverage_of_forall_apply_eq (V := ρ.dual.smoothVectors.toSubmodule) σ hKA
      (B v) (v := l) ?_).symm.trans <| h0 _ <|
        mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun k hk ↦
          smoothAverage_apply_mem_invariants (V := ρ.dual.smoothVectors.toSubmodule) σ hKA l
            ⟨ι k, Subgroup.mem_map_of_mem ι hk⟩)
    rintro ⟨_, k, hk, rfl⟩
    rw [hB, hB, MonoidHom.comp_apply, smoothDual_apply_coe, Subgroup.subtype_apply, ← map_inv]
    exact congrArg l.val (hv _ (inv_mem hk))
  · -- A functional fixed by `ι(K)` does not change when its argument is averaged over `ι(K)`.
    rw [mem_weightSpace_comp_subgroup_subtype_one_iff] at hl
    refine Subtype.ext <| LinearMap.ext fun v ↦ ?_
    rw [← map_smoothAverage_of_forall_apply_eq (ρ.comp (K.map ι).subtype) hKA l.val (v := v) (by
      rintro ⟨_, k, hk, rfl⟩
      exact mem_stabilizer_smoothDual_iff.1 (mem_stabilizer.2 (hl k hk)) v)]
    exact h0 _ <| mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun k hk ↦
      smoothAverage_apply_mem_invariants (ρ.comp (K.map ι).subtype) hKA v
        ⟨ι k, Subgroup.mem_map_of_mem ι hk⟩

end SmoothDual

end Representation
