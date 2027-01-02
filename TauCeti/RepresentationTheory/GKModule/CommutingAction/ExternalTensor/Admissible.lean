/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction.ExternalTensor.Irreducible
public import TauCeti.RepresentationTheory.Smooth.Admissible
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.RepresentationTheory.GKModule.Tensor.Trivial
import TauCeti.RepresentationTheory.Isotypic.Decomposition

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

/-- Smoothness descends along tensoring on the left with the trivial representation on a
nonzero free module. Projecting onto one basis coordinate recovers the original vector. -/
theorem Representation.IsSmooth.of_trivial_tprod {k D V U : Type*} [CommSemiring k] [Group D]
    [TopologicalSpace D] [AddCommMonoid V] [Module k V] [Module.Free k V] [Nontrivial V]
    [AddCommMonoid U] [Module k U] {σ : Representation k D U}
    [((Representation.trivial k D V).tprod σ).IsSmooth] : σ.IsSmooth := by
  let b := Module.Free.chooseBasis k V
  obtain ⟨i⟩ := b.index_nonempty
  apply Representation.IsSmooth.of_injective (σ.tmulIntertwiningMap V (b i))
  intro u u' h
  rw [Representation.tmulIntertwiningMap_apply_apply,
    Representation.tmulIntertwiningMap_apply_apply] at h
  simpa only [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, b.repr_self,
    Finsupp.single_eq_same, one_smul] using
      congrArg (fun x ↦ TensorProduct.equivFinsuppOfBasisLeft b (N := U) x i) h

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
        have hg : σ g.val u.val = u.val := by
          simpa using (Representation.mem_invariants _ _).mp u.property g
        rw [externalTensor_ρ_apply_tmul, LinearEquiv.apply_symm_apply, hg]).toIntertwiningMap
  have hf (u : Representation.invariants (σ.comp J.subtype)) (v : V) :
      (f u v).val = v ⊗ₜ[k] (TrivialLieModule.equiv k L U).symm u.val := by
    simp only [f, Hom.coe_toIntertwiningMap, Hom.codRestrict_apply_coe, Hom.tmulRight_apply]
  { toFun := f
    map_add' u u' := by
      refine DFunLike.ext _ _ fun v ↦ ?_
      rw [Representation.IntertwiningMap.coe_add, Pi.add_apply]
      apply Subtype.ext
      rw [LieSubmodule.coe_add]
      simp only [hf, Submodule.coe_add, map_add, TensorProduct.tmul_add]
    map_smul' c u := by
      refine DFunLike.ext _ _ fun v ↦ ?_
      rw [RingHom.id_apply, Representation.IntertwiningMap.smul_apply]
      apply Subtype.ext
      rw [LieSubmodule.coe_smul]
      simp only [hf, Submodule.coe_smul, map_smul, TensorProduct.tmul_smul] }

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
  have hs := ‹(M.externalTensor σ).ρ.IsSmooth›
  rw [externalTensor_ρ] at hs
  exact (σ.transportEquiv (TrivialLieModule.equiv k L U).symm).isSmooth_iff.mpr
    (Representation.IsSmooth.of_trivial_tprod (V := V))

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
  have hxu : M.tensorFixed σ J.toSubgroup u (P.subtype x) = 0 := by
    simpa only [F, LinearMap.comp_apply, LinearMap.flip_apply,
      ← Representation.IntertwiningMap.comp_def, Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.coe_zero, Pi.zero_apply] using DFunLike.congr_fun hu x
  by_contra hn
  apply hx
  have hzero := tensorFixed_injective hn (hxu.trans (map_zero _).symm)
  exact P.subtype_injective (hzero.trans (map_zero _).symm)

/-- A nonzero finite-place factor detects finite multiplicities on the first factor
when compact open subgroups are coinitial among open subgroups. -/
theorem CommutingAction.IsAdmissible.hasFiniteMultiplicities_of_externalTensor_left
    [Nontrivial U] (ha : (M.externalTensor σ).IsAdmissible)
    (hD : IsCoinitial {J : OpenSubgroup D | IsCompact (J : Set D)}) :
    M.ρ.HasFiniteMultiplicities := by
  rcases subsingleton_or_nontrivial V with h | h
  · exact M.ρ.hasFiniteMultiplicities_of_finiteDimensional
  have := ha.isSmooth
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  have hs := isSmooth_right_of_externalTensor (M := M) (σ := σ)
  obtain ⟨J, hJ, hJu⟩ := hD ⟨σ.stabilizer u, hs.isOpen_stabilizer u⟩
  let w : Representation.invariants (σ.comp J.toSubgroup.subtype) :=
    ⟨u, Representation.mem_invariants_comp_subtype_iff.mpr hJu⟩
  have hw : w ≠ 0 := fun e ↦ hu (congrArg Subtype.val e)
  exact (ha.hasFiniteMultiplicities_invariants J hJ).of_injective
    (M.tensorFixed σ J.toSubgroup w) (tensorFixed_injective hw)

/-- For an irreducible admissible external tensor product, the first factor
is a Harish-Chandra module if every open subgroup of the second group
contains a compact open subgroup. -/
theorem CommutingAction.IsIrreducible.isHarishChandraModule_of_externalTensor
    (hi : (M.externalTensor σ).IsIrreducible) (ha : (M.externalTensor σ).IsAdmissible)
    (hD : IsCoinitial {J : OpenSubgroup D | IsCompact (J : Set D)}) : M.IsHarishChandraModule := by
  have := hi.of_externalTensor_right.nontrivial
  exact hi.of_externalTensor_left.isHarishChandraModule_iff.mpr
    (ha.hasFiniteMultiplicities_of_externalTensor_left hD)

end TauCeti.GKModule
