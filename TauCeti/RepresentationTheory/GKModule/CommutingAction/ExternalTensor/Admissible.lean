/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction.ExternalTensor.Irreducible
public import TauCeti.RepresentationTheory.Smooth.Admissible
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RepresentationTheory.GKModule.Tensor.Trivial

/-!
# Admissibility of the factors of a joint action

Fixing a nonzero vector at a finite level embeds the archimedean module
in the joint module at that level. Conversely, fixing an irreducible
compact type at infinity embeds each space of finite level vectors
in the corresponding multiplicity space.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.GKModule

variable {k L K D V : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Monoid K]
  {Ad : Representation k K L} [Representation.IsLieAction Ad]
  [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
  {M : GKModule Ad V} {U : Type*} [AddCommGroup U] [Module k U]
  [Group D] {σ : Representation k D U}

local notation "T" => TrivialLieModule k L U

variable (M σ) in
/-- A vector fixed by a finite level gives a `K`-intertwiner into the joint
module at that level by tensoring on the right with that vector. -/
def tensorFixed (J : Subgroup D) :
    Representation.invariants (σ.comp J.subtype) →ₗ[k]
      M.ρ.IntertwiningMap ((M.tensor (GKModule.trivial Ad U)).submodule
        ((M.externalTensor σ).invariants J)).ρ :=
  let f (u : Representation.invariants (σ.comp J.subtype)) :=
    ((Hom.tmulRight M ((TrivialLieModule.equiv k L U).symm u.val)).codRestrict
      ((M.externalTensor σ).invariants J) fun v ↦ by
        rw [Hom.tmulRight_apply, CommutingAction.mem_invariants]
        intro g
        have hg : σ g.val u.val = u.val := u.property g
        rw [externalTensor_ρ_apply_tmul, LinearEquiv.apply_symm_apply, hg]).toIntertwiningMap
  have hf (u : Representation.invariants (σ.comp J.subtype)) (v : V) :
      (f u v).val = v ⊗ₜ[k] (TrivialLieModule.equiv k L U).symm u.val := by
    simp only [f, Hom.coe_toIntertwiningMap, Hom.codRestrict_apply_coe, Hom.tmulRight_apply]
  { toFun := f
    map_add' u u' := by
      refine DFunLike.ext _ _ fun v ↦ ?_
      rw [Representation.IntertwiningMap.coe_add, Pi.add_apply]
      apply Subtype.ext
      change (f (u + u') v).val = (f u v).val + (f u' v).val
      rw [hf, hf, hf, Submodule.coe_add, map_add, TensorProduct.tmul_add]
    map_smul' c u := by
      refine DFunLike.ext _ _ fun v ↦ ?_
      rw [RingHom.id_apply, Representation.IntertwiningMap.smul_apply]
      apply Subtype.ext
      change (f (c • u) v).val = c • (f u v).val
      rw [hf, hf, Submodule.coe_smul, map_smul]
      exact map_smul (TensorProduct.mk k V T v) c _ }

@[simp]
theorem tensorFixed_apply_apply_coe {J : Subgroup D}
    (u : Representation.invariants (σ.comp J.subtype)) (v : V) :
    (M.tensorFixed σ J u v).val = v ⊗ₜ[k] (TrivialLieModule.equiv k L U).symm u.val := by
  simp [tensorFixed]

/-- Fixing a nonzero invariant vector makes the pure-tensor map injective. -/
theorem tensorFixed_injective {J : Subgroup D}
    {u : Representation.invariants (σ.comp J.subtype)} (hu : u ≠ 0) :
    Function.Injective (M.tensorFixed σ J u) := by
  have h := (TrivialLieModule.equiv k L U).symm.map_ne_zero_iff.mpr
    (show u.val ≠ 0 from fun e ↦ hu (Subtype.ext e))
  intro x y he
  apply Hom.tmulRight_injective M h
  rw [Hom.tmulRight_apply, Hom.tmulRight_apply]
  exact (tensorFixed_apply_apply_coe (M := M) (σ := σ) u x).symm.trans
    ((congrArg Subtype.val he).trans (tensorFixed_apply_apply_coe (M := M) (σ := σ) u y))

variable [TopologicalSpace D]

/-- Smoothness can be read on the second factor if the first factor is nonzero. -/
theorem isSmooth_right_of_externalTensor [Nontrivial V] [(M.externalTensor σ).ρ.IsSmooth] :
    σ.IsSmooth := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f : σ.IntertwiningMap (M.externalTensor σ).ρ :=
    { toLinearMap := (show U →ₗ[k] V ⊗[k] T from TensorProduct.mk k V T v)
      isIntertwining' g := LinearMap.ext fun u ↦ (externalTensor_ρ_apply_tmul M σ g v u).symm }
  apply Representation.IsSmooth.of_injective f
  apply (injective_iff_map_eq_zero f.toLinearMap).2
  intro u hu
  exact by_contra fun hn ↦ tmul_ne_zero (N := T) hv hn hu

/-- Joint admissibility implies admissibility of the second factor as a smooth
representation, provided the first factor is nonzero. -/
theorem CommutingAction.IsAdmissible.of_externalTensor_right [Nontrivial V]
    (ha : (M.externalTensor σ).IsAdmissible) : σ.IsAdmissible := by
  have := ha.isSmooth
  refine Representation.isAdmissible_iff.mpr
    ⟨isSmooth_right_of_externalTensor (M := M), fun J hJ ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨P, _, hP⟩ :=
    Representation.exists_isIrreducible_subrepresentation_of_isGFinite (M.isGFinite v) hv
  have := hP.nontrivial
  have := (ha.hasFiniteMultiplicities_invariants J hJ).finiteDimensional P.toRepresentation
  let R := ((M.tensor (GKModule.trivial Ad U)).submodule
    ((M.externalTensor σ).invariants J.toSubgroup)).ρ
  let F := ((Representation.IntertwiningMap.llcomp P.toRepresentation M.ρ R).flip
    P.subtype).comp (M.tensorFixed σ J.toSubgroup)
  apply Module.Finite.of_injective F
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨x, hx⟩ := exists_ne (0 : P.toSubmodule)
  have hxu : M.tensorFixed σ J.toSubgroup u (P.subtype x) = 0 :=
    DFunLike.congr_fun hu x
  by_contra hn
  apply hx
  have hzero := tensorFixed_injective hn (hxu.trans (map_zero _).symm)
  exact P.subtype_injective (hzero.trans (map_zero _).symm)

/-- For an irreducible admissible external tensor product, the first factor
is a Harish-Chandra module if every open subgroup of the second group
contains a compact open subgroup. -/
theorem CommutingAction.IsIrreducible.isHarishChandraModule_of_externalTensor
    (hi : (M.externalTensor σ).IsIrreducible) (ha : (M.externalTensor σ).IsAdmissible)
    (hD : IsCoinitial {J : OpenSubgroup D | IsCompact (J : Set D)}) : M.IsHarishChandraModule := by
  have hl := hi.of_externalTensor_left
  have := hl.nontrivial
  have := hi.of_externalTensor_right.nontrivial
  have := ha.isSmooth
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  have hs := isSmooth_right_of_externalTensor (M := M) (σ := σ)
  obtain ⟨J, hJ, hJu⟩ := hD ⟨σ.stabilizer u, hs.isOpen_stabilizer u⟩
  let w : Representation.invariants (σ.comp J.toSubgroup.subtype) :=
    ⟨u, Representation.mem_invariants_comp_subtype_iff.mpr hJu⟩
  have hw : w ≠ 0 := fun e ↦ hu (congrArg Subtype.val e)
  exact hl.isHarishChandraModule_iff.mpr ((ha.hasFiniteMultiplicities_invariants J hJ).of_injective
    (M.tensorFixed σ J.toSubgroup w) (tensorFixed_injective hw))

end TauCeti.GKModule
