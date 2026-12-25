/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.RingTheory.KoszulComplex.Presentation

/-!
# First Koszul homology on representatives

The vectors killed by a linear functional represent classes in the first homology
of its Koszul complex. A vector represents zero exactly when it belongs to
`koszulRelations`. This allows calculations on the original module, without
replacing the homology object by a separately defined model.
-/

public section

noncomputable section

open HomologicalComplex

namespace TauCeti.koszulComplex

universe v

variable {R : Type*} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M] (φ : Module.Dual R M)

private theorem cycle_one (x : LinearMap.ker φ) :
    (koszulComplex φ).d 1 0 ((exteriorPower.oneEquiv R M).symm x.val) = 0 := by
  rw [koszulComplex_d_apply, koszulDifferential_zero_oneEquiv_symm,
    LinearMap.mem_ker.mp x.property, zero_smul]
  rfl

/-- Send a vector killed by `φ` to its class in first Koszul homology. -/
def classOne : LinearMap.ker φ →ₗ[R] (koszulComplex φ).homology 1 :=
  (koszulComplex φ).moduleCatHomologyClass (m := 0) (by simp)
    ((exteriorPower.oneEquiv R M).symm.toLinearMap ∘ₗ (LinearMap.ker φ).subtype) (cycle_one φ)

/-- Every first homology class has a representative in the kernel of the functional. -/
theorem classOne_surjective : Function.Surjective (classOne φ) := by
  rw [classOne]
  apply moduleCatHomologyClass_surjective
  intro y hy
  have hm : exteriorPower.oneEquiv R M y ∈ LinearMap.ker φ := by
    have h : koszulDifferential φ 0 y = 0 := (koszulComplex_d_apply φ 0 y).symm.trans hy
    exact LinearMap.mem_ker.mpr ((zeroEquiv_koszulDifferential_zero φ y).symm.trans
      (by rw [h, map_zero]))
  exact ⟨⟨_, hm⟩, (exteriorPower.oneEquiv R M).symm_apply_apply y⟩

/-- Boundaries in degree one are exactly the Koszul relations in `M`. -/
theorem classOne_eq_zero_iff (x : LinearMap.ker φ) :
    classOne φ x = 0 ↔ x.val ∈ koszulRelations φ := by
  refine ((koszulComplex φ).moduleCatHomologyClass_eq_zero_iff (n := 1) (m := 0) (by simp)
    ((exteriorPower.oneEquiv R M).symm.toLinearMap ∘ₗ (LinearMap.ker φ).subtype)
    (cycle_one φ) (ChainComplex.prev ℕ 1) x).trans ?_
  rw [koszulRelations_def, LinearMap.mem_range]
  refine exists_congr fun y ↦ ?_
  change (koszulComplex φ).d (1 + 1) 1 y = (exteriorPower.oneEquiv R M).symm x.val ↔
    exteriorPower.oneEquiv R M (koszulDifferential φ 1 y) = x.val
  rw [koszulComplex_d_apply φ 1 y]
  exact (exteriorPower.oneEquiv R M).eq_symm_apply

/-- Exactness in degree one means that the usual pairwise Koszul relations generate
every relation on the functional. -/
theorem exactAt_one_iff :
    (koszulComplex φ).ExactAt 1 ↔ LinearMap.ker φ = koszulRelations φ := by
  rw [exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
  constructor
  · intro h
    exact le_antisymm (fun x hx ↦ (classOne_eq_zero_iff φ ⟨x, hx⟩).mp (h.elim _ _))
      (koszulRelations_le_ker φ)
  · intro h
    have hz (z : (koszulComplex φ).homology 1) : z = 0 := by
      obtain ⟨x, rfl⟩ := classOne_surjective φ z
      exact (classOne_eq_zero_iff φ x).mpr (h ▸ x.property)
    exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

section Map

variable {φ} {P : Type v} [AddCommGroup P] [Module R P] {ψ : Module.Dual R P}

/-- A compatible change of generators acts on first homology by applying the given
linear map to a vector representative. -/
theorem homologyMap_classOne (f : M →ₗ[R] P) (h : ψ ∘ₗ f = φ) (x : LinearMap.ker φ) :
    homologyMap (koszulComplex.map f h) 1 (classOne φ x) =
      classOne ψ ⟨f x.val, by
        rw [LinearMap.mem_ker, ← LinearMap.comp_apply, h]
        exact x.property⟩ := by
  have hk : ∀ y ∈ LinearMap.ker φ, f y ∈ LinearMap.ker ψ := by
    intro y hy
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, h]
    exact hy
  refine homologyMap_moduleCatHomologyClass (n := 1) (m := 0) (by simp)
    ((exteriorPower.oneEquiv R M).symm.toLinearMap ∘ₗ (LinearMap.ker φ).subtype)
    (cycle_one φ) (koszulComplex.map f h)
    ((exteriorPower.oneEquiv R P).symm.toLinearMap ∘ₗ (LinearMap.ker ψ).subtype)
    (cycle_one ψ) (f.restrict hk) ?_ x
  intro y
  rw [map_f]
  change exteriorPower.map 1 f ((exteriorPower.oneEquiv R M).symm y.val) =
    (exteriorPower.oneEquiv R P).symm (f y.val)
  rw [LinearEquiv.eq_symm_apply]
  exact (LinearMap.congr_fun (exteriorPower.oneEquiv_naturality f) _).trans
    (congrArg f ((exteriorPower.oneEquiv R M).apply_symm_apply y.val))

end Map

section Presentation

variable {N : Type*} [AddCommGroup N] [Module R N] (p : LinearMap.ker φ →ₗ[R] N)
  (hp : Function.Surjective p) (h : ∀ x, p x = 0 ↔ x.val ∈ koszulRelations φ)

/-- Identify first homology by a surjection out of the kernel of `φ` which kills
precisely the Koszul relations. -/
def homologyOneEquivOfSurjective : (koszulComplex φ).homology 1 ≃ₗ[R] N :=
  ((classOne φ).quotKerEquivOfSurjective (classOne_surjective φ)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker, classOne_eq_zero_iff, h]) ≪≫ₗ
    p.quotKerEquivOfSurjective hp

@[simp] theorem homologyOneEquivOfSurjective_classOne (x : LinearMap.ker φ) :
    homologyOneEquivOfSurjective φ p hp h (classOne φ x) = p x := by
  rw [homologyOneEquivOfSurjective, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end Presentation

end TauCeti.koszulComplex
