/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Reductive
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.WeightSpace

/-!
# Fixed vectors at hyperspecial level

For the points of an affine group over a field `k` with a local ring `O` mapping to `k`,
a representation has a hyperspecial fixed vector if the integral points of some reductive
model over `O` fix a nonzero vector. Over a nonarchimedean local field the subgroup can be
taken as a compact open subgroup, so its fixed space carries the level Hecke action.

This is the representation condition in the definition of an unramified pair. The splitting
and quasi-split conditions on the group are separate. For a linear character over a field,
the condition says that some hyperspecial subgroup is contained in its kernel.
-/

public section

open TauCeti TauCeti.IntegralModel ValuativeRel

namespace Representation

universe u

variable (O : Type u) {k : Type u} [CommRing O] [IsLocalRing O] [Field k] [Algebra O k]
  {H : FiniteTypeCommHopfAlgCat.{u, u} k}

section Semiring

variable {A V W : Type*} [Semiring A] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W] (π : Representation A (WithConv (H →ₐ[k] k)) V)

/-- Some hyperspecial subgroup over `O` fixes a nonzero vector of `π`. -/
def HasHyperspecialFixedVector : Prop :=
  ∃ P, IsHyperspecialSubgroup O P ∧ ∃ v : V, v ≠ 0 ∧ P ≤ π.stabilizer v

theorem hasHyperspecialFixedVector_iff :
    π.HasHyperspecialFixedVector O ↔
      ∃ P, IsHyperspecialSubgroup O P ∧ ∃ v : V, v ≠ 0 ∧ P ≤ π.stabilizer v :=
  Iff.rfl

/-- One may test the integral points of reductive models directly. -/
theorem hasHyperspecialFixedVector_iff_exists_model :
    π.HasHyperspecialFixedVector O ↔
      ∃ 𝒢 : SmoothModel O k H, 𝒢.IsReductive ∧ ∃ v : V, v ≠ 0 ∧
        ∀ g ∈ 𝒢.integralPoints, π g v = v := by
  constructor
  · rintro ⟨P, hP, v, hv, h⟩
    obtain ⟨𝒢, h𝒢, rfl⟩ := (isHyperspecialSubgroup_iff O P).mp hP
    exact ⟨𝒢, h𝒢, v, hv, fun _ hg ↦ mem_stabilizer.1 (h hg)⟩
  · rintro ⟨𝒢, h𝒢, v, hv, h⟩
    exact ⟨_, h𝒢.isHyperspecialSubgroup, v, hv, fun _ hg ↦ mem_stabilizer.2 (h _ hg)⟩

variable {O π} {σ : Representation A (WithConv (H →ₐ[k] k)) W}

/-- An injective intertwiner preserves the existence of a hyperspecial fixed vector. -/
theorem HasHyperspecialFixedVector.map (h : π.HasHyperspecialFixedVector O)
    (f : π.IntertwiningMap σ) (hf : Function.Injective f) :
    σ.HasHyperspecialFixedVector O := by
  obtain ⟨P, hP, v, hv, h⟩ := h
  exact ⟨P, hP, f v, (map_ne_zero_iff f hf).mpr hv,
    h.trans (f.stabilizer_le v)⟩

variable (O) in
/-- The condition is invariant under equivalence of representations. -/
theorem Equiv.hasHyperspecialFixedVector_iff (e : π.Equiv σ) :
    π.HasHyperspecialFixedVector O ↔ σ.HasHyperspecialFixedVector O :=
  ⟨fun h ↦ h.map e.toIntertwiningMap (EquivLike.injective e),
    fun h ↦ h.map e.symm.toIntertwiningMap (EquivLike.injective e.symm)⟩

end Semiring

variable {A V : Type*} [CommSemiring A] [AddCommMonoid V] [Module A V]
  (π : Representation A (WithConv (H →ₐ[k] k)) V)

/-- The fixed space on which the Hecke algebra acts must be nontrivial. -/
theorem hasHyperspecialFixedVector_iff_nontrivial :
    π.HasHyperspecialFixedVector O ↔
      ∃ P, IsHyperspecialSubgroup O P ∧ Nontrivial (weightSpace (π.comp P.subtype) 1) := by
  apply exists_congr
  intro P
  refine and_congr_right fun _ ↦ ?_
  rw [Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
  refine exists_congr fun v ↦ ?_
  rw [and_comm, mem_weightSpace_comp_subgroup_subtype_one_iff]
  exact and_congr_left' ⟨fun h _ hg ↦ mem_stabilizer.1 (h hg),
    fun h _ hg ↦ mem_stabilizer.2 (h _ hg)⟩

/-- For a linear character with cancellation, a nonzero fixed vector forces the entire
hyperspecial subgroup to act trivially. -/
theorem hasHyperspecialFixedVector_ofLinearCharacter_iff [IsCancelMulZero A] [Nontrivial A]
    (χ : WithConv (H →ₐ[k] k) →* Aˣ) :
    (ofLinearCharacter χ).HasHyperspecialFixedVector O ↔
      ∃ P, IsHyperspecialSubgroup O P ∧ P ≤ χ.ker := by
  constructor
  · rintro ⟨P, hP, v, hv, h⟩
    refine ⟨P, hP, fun g hg ↦ MonoidHom.mem_ker.mpr (Units.ext ?_)⟩
    apply mul_right_cancel₀ hv
    simpa using mem_stabilizer.1 (h hg)
  · rintro ⟨P, hP, h⟩
    exact ⟨P, hP, 1, one_ne_zero, h.trans (ker_le_stabilizer_ofLinearCharacter χ _)⟩

open scoped TauCeti.PointTopology in
/-- At a nonarchimedean local field the level can be exhibited as a compact open subgroup. -/
theorem hasHyperspecialFixedVector_iff_exists_compactOpenSubgroup [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    π.HasHyperspecialFixedVector 𝒪[k] ↔
      ∃ P : CompactOpenSubgroup (WithConv (H →ₐ[k] k)), IsHyperspecialSubgroup 𝒪[k] P.toSubgroup ∧
        Nontrivial (weightSpace (π.comp P.toSubgroup.subtype) 1) := by
  rw [hasHyperspecialFixedVector_iff_nontrivial]
  constructor
  · rintro ⟨P, hP, h⟩
    obtain ⟨𝒢, h𝒢, rfl⟩ := (isHyperspecialSubgroup_iff 𝒪[k] P).mp hP
    exact ⟨𝒢.integralPointsCompactOpenSubgroup, by simpa using h𝒢.isHyperspecialSubgroup,
      by simpa using h⟩
  · rintro ⟨P, hP, h⟩
    exact ⟨_, hP, h⟩

end Representation
