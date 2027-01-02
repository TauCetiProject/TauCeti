/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Nonarchimedean.EnergyFiltration
public import Mathlib.Topology.Algebra.LinearMapCompletion
import TauCeti.Topology.Algebra.Group.DenseRange
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology
import TauCeti.Topology.Algebra.Nonarchimedean.SubmodulesBasis
import TauCeti.Topology.Algebra.Nonarchimedean.Completion.Basic
import TauCeti.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.UniformFilterBasis

/-!
# Energy completion of filtered modules

A decreasing family of submodules indexed by real energy cutoffs defines an additive
uniformity on a module over a possibly noncommutative ring. Its separated completion
`Antitone.EnergyCompletion` carries a filtration by the closures of the images of these
submodules. The original filtration need not be separated or exhaustive.

* `Antitone.toEnergyCompletion_mem_completedFiltration_iff` and
  `Antitone.exists_sub_toEnergyCompletion_mem` give reflection of energy bounds and
  approximation modulo every cutoff.
* `Antitone.eq_zero_iff_forall_mem_completedFiltration` and
  `Antitone.toEnergyCompletion_eq_zero_iff` characterize zero in the completion and the
  kernel of the canonical map.
* `Antitone.isEnergyFiltration_completedFiltration` gives an energy filtration on the
  completion when the original family is exhaustive.
* `LinearMap.energyLift` extends a semilinear map with uniform cutoff control to a complete
  Hausdorff target. `LinearMap.energyMap` extends maps between filtered modules, preserving
  cutoff bounds and composition.
-/

public section

noncomputable section

open Filter Set Topology UniformSpace

open TauCeti

namespace Antitone

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

section Uniformity

variable {F : ℝ → Submodule R M} (hF : Antitone F)

-- Mathlib's SubmodulesBasis requires commutative scalars. Restricting to ℤ preserves the
-- underlying sets of the cutoffs, so the same basis defines the additive uniformity.
/-- The additive uniformity in which two elements are close when their difference has
high energy. -/
@[instance_reducible]
def energyUniformSpace : UniformSpace M :=
  ((Submodule.restrictScalars_monotone ℤ R M).comp_antitone hF).directed_ge.submodulesBasis
    |>.toModuleFilterBasis.toAddGroupFilterBasis.uniformSpace

instance : @IsUniformAddGroup M (energyUniformSpace hF) _ :=
  ((Submodule.restrictScalars_monotone ℤ R M).comp_antitone hF).directed_ge.submodulesBasis
    |>.toModuleFilterBasis.toAddGroupFilterBasis.isUniformAddGroup

/-- Energy cutoffs give a neighbourhood basis at zero on the original module. -/
theorem hasBasis_nhds_zero_energyUniformSpace :
    let _ := energyUniformSpace hF
    (𝓝 (0 : M)).HasBasis (fun _ : ℝ ↦ True)
      fun c ↦ (F c : Set _) := by
  have h := ((Submodule.restrictScalars_monotone ℤ R M).comp_antitone hF).directed_ge
  simpa only [Function.comp_apply, Submodule.coe_restrictScalars] using
    h.submodulesBasis.hasBasis_nhds_zero

instance : @UniformContinuousConstSMul R M (energyUniformSpace hF) _ := by
  let _ := energyUniformSpace hF
  have := IsLinearTopology.mk_of_hasBasis R (hasBasis_nhds_zero_energyUniformSpace hF)
  have := IsLinearTopology.continuousConstSMul R M
  exact uniformContinuousConstSMul_of_continuousConstSMul R M

/-- The separated completion of a module for the uniformity of a decreasing filtration. -/
abbrev EnergyCompletion := @Completion M (energyUniformSpace hF)

/-- The canonical linear map from a module into its energy completion. -/
def toEnergyCompletion : M →ₗ[R] EnergyCompletion hF :=
  let _ := energyUniformSpace hF
  Completion.toComplL.toLinearMap

/-- The canonical linear map acts by Mathlib's completion coercion for the energy uniformity. -/
theorem toEnergyCompletion_apply (w : M) :
    let _ := energyUniformSpace hF
    toEnergyCompletion hF w = (w : Completion M) := by
  let _ := energyUniformSpace hF
  rw [toEnergyCompletion, ContinuousLinearMap.coe_coe, Completion.coe_toComplL]

/-- The energy uniformity is induced by the canonical map to the completion. -/
theorem isUniformInducing_toEnergyCompletion :
    let _ := energyUniformSpace hF
    IsUniformInducing (toEnergyCompletion hF) := by
  let _ := energyUniformSpace hF
  rw [funext (toEnergyCompletion_apply hF)]
  exact Completion.isUniformInducing_coe _

/-- The canonical map has dense image in the energy completion. -/
theorem denseRange_toEnergyCompletion : DenseRange (toEnergyCompletion hF) := by
  let _ := energyUniformSpace hF
  rw [funext (toEnergyCompletion_apply hF)]
  exact Completion.denseRange_coe

/-- The submodule of energy at least `c` in the completion, defined as the closure of the
image of `F c`. -/
def completedFiltration (c : ℝ) : Submodule R (EnergyCompletion hF) :=
  ((F c).map (toEnergyCompletion hF)).topologicalClosure

/-- Each completed cutoff is closed, even for a nonexhaustive filtration. -/
theorem isClosed_completedFiltration (c : ℝ) :
    IsClosed (completedFiltration hF c : Set (EnergyCompletion hF)) :=
  Submodule.isClosed_topologicalClosure _

/-- Membership at cutoff `c` means belonging to the closure of the image of `F c`. -/
theorem mem_completedFiltration_iff {c : ℝ} {x : EnergyCompletion hF} :
    x ∈ completedFiltration hF c ↔
      x ∈ closure (toEnergyCompletion hF '' (F c : Set _)) := by
  rw [← SetLike.mem_coe, completedFiltration, Submodule.topologicalClosure_coe,
    Submodule.map_coe]

/-- Completion preserves and reflects every energy bound on the original module. -/
@[simp]
theorem toEnergyCompletion_mem_completedFiltration_iff {c : ℝ} {w : M} :
    toEnergyCompletion hF w ∈ completedFiltration hF c ↔ w ∈ F c := by
  let _ := energyUniformSpace hF
  have hopen := (F c).toAddSubgroup.isOpen_of_mem_nhds
    ((hasBasis_nhds_zero_energyUniformSpace hF).mem_of_mem (i := c) trivial)
  rw [mem_completedFiltration_iff, funext (toEnergyCompletion_apply hF), ← mem_preimage]
  exact Set.ext_iff.mp (Completion.preimage_closure_image_coe
    (G := (F c).toAddSubgroup) hopen) w

/-- The same energy cutoffs form a basis on the completion. -/
theorem hasBasis_nhds_zero_completedFiltration :
    (𝓝 (0 : EnergyCompletion hF)).HasBasis (fun _ : ℝ ↦ True)
      fun c ↦ (completedFiltration hF c : Set _) := by
  let _ := energyUniformSpace hF
  have hi : IsDenseInducing (toEnergyCompletion hF) :=
    ⟨(isUniformInducing_toEnergyCompletion hF).isInducing, denseRange_toEnergyCompletion hF⟩
  have h := (hasBasis_nhds_zero_energyUniformSpace hF).hasBasis_of_isDenseInducing hi
  rw [map_zero] at h
  simpa only [completedFiltration, Submodule.topologicalClosure_coe, Submodule.map_coe] using h

/-- The completed cutoffs meet only in zero, even without exhaustiveness. -/
theorem eq_zero_iff_forall_mem_completedFiltration {x : EnergyCompletion hF} :
    x = 0 ↔ ∀ c, x ∈ completedFiltration hF c := by
  simpa only [mem_iInter, forall_const, SetLike.mem_coe, mem_singleton_iff] using
    (Set.ext_iff.mp (biInter_basis_nhds (hasBasis_nhds_zero_completedFiltration hF)) x).symm

/-- The canonical map kills exactly the elements lying in every original cutoff. -/
@[simp]
theorem toEnergyCompletion_eq_zero_iff {w : M} :
    toEnergyCompletion hF w = 0 ↔ ∀ c, w ∈ F c := by
  simp only [eq_zero_iff_forall_mem_completedFiltration hF,
    toEnergyCompletion_mem_completedFiltration_iff]

/-- Every completed element agrees with an original element modulo each cutoff. -/
theorem exists_sub_toEnergyCompletion_mem (x : EnergyCompletion hF) (c : ℝ) :
    ∃ w, x - toEnergyCompletion hF w ∈ completedFiltration hF c := by
  have ho := (completedFiltration hF c).toAddSubgroup.isOpen_of_mem_nhds
    ((hasBasis_nhds_zero_completedFiltration hF).mem_of_mem (i := c) trivial)
  obtain ⟨w, u, hu, rfl⟩ := (denseRange_toEnergyCompletion hF).exists_add_eq ho x
  exact ⟨w, by simpa only [add_sub_cancel_left, Submodule.mem_toAddSubgroup] using hu⟩

end Uniformity

variable {F : ℝ → Submodule R M} (hF : Antitone F)

/-- The completed energy filtration is decreasing. -/
theorem completedFiltration_antitone : Antitone (completedFiltration hF) :=
  fun _ _ h ↦ Submodule.topologicalClosure_mono (Submodule.map_mono (hF h))

/-- If the filtration is exhaustive, the completed filtration is decreasing, exhaustive
and a neighbourhood basis at zero. -/
theorem isEnergyFiltration_completedFiltration (hex : ∀ x, ∃ c, x ∈ F c) :
    IsEnergyFiltration fun c ↦ (completedFiltration hF c).toAddSubgroup where
  antitone _ _ h := hF.completedFiltration_antitone h
  hasBasis_nhds_zero := hasBasis_nhds_zero_completedFiltration hF
  exists_mem x := by
    obtain ⟨w, hw⟩ := exists_sub_toEnergyCompletion_mem hF x 0
    obtain ⟨c, hc⟩ := hex w
    have h := (toEnergyCompletion_mem_completedFiltration_iff hF).2 hc
    refine ⟨min 0 c, ?_⟩
    rw [Submodule.mem_toAddSubgroup]
    simpa only [sub_add_cancel] using
      add_mem (hF.completedFiltration_antitone (min_le_left 0 c) hw)
        (hF.completedFiltration_antitone (min_le_right 0 c) h)

end Antitone

open Antitone

namespace TauCeti

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {F : ℝ → Submodule R M} {hF : Antitone F}

/-- Continuous semilinear maps from the completion to a Hausdorff target agree if they agree
on the image of the original module. -/
theorem energyCompletion_ext {S N : Type*} [Semiring S] {σ : R →+* S}
    [AddCommMonoid N] [Module S N]
    [TopologicalSpace N] [T2Space N]
    {f g : EnergyCompletion hF →SL[σ] N}
    (h : ∀ w, f (toEnergyCompletion hF w) = g (toEnergyCompletion hF w)) : f = g := by
  let _ := energyUniformSpace hF
  exact ContinuousLinearMap.ext_completion fun w ↦ by
    simpa only [toEnergyCompletion_apply] using h w

end TauCeti

namespace LinearMap

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {F : ℝ → Submodule R M}

section Lift

variable {S : Type*} [Semiring S] {σ : R →+* S}
variable {N : Type*} [AddCommGroup N] [Module S N]
  [UniformSpace N] [IsUniformAddGroup N] [UniformContinuousConstSMul S N]
  [CompleteSpace N] [T0Space N]
  (f : M →ₛₗ[σ] N)
  (hF : Antitone F)
  (hf : ∀ U ∈ 𝓝 (0 : N), ∃ c, ∀ w ∈ F c, f w ∈ U)

/-- Extend a semilinear map with uniform cutoff control to a complete Hausdorff target. -/
def energyLift : EnergyCompletion hF →SL[σ] N :=
  let _ := energyUniformSpace hF
  ContinuousLinearMap.fromCompletion (⟨f, continuous_of_continuousAt_zero f <| by
    rw [ContinuousAt, map_zero]
    exact (hasBasis_nhds_zero_energyUniformSpace hF).tendsto_left_iff.2 fun U hU ↦ by
      obtain ⟨c, hc⟩ := hf U hU
      exact ⟨c, trivial, hc⟩⟩ : M →SL[σ] N)

@[simp]
theorem energyLift_toEnergyCompletion (w : M) :
    energyLift f hF hf (toEnergyCompletion hF w) = f w := by
  let _ := energyUniformSpace hF
  rw [energyLift, toEnergyCompletion_apply, ContinuousLinearMap.fromCompletion_apply_coe,
    ContinuousLinearMap.coe_mk']

/-- A bound into a closed set on the original module holds throughout the completed cutoff. -/
theorem energyLift_mem {c : ℝ} {s : Set N} (hS : IsClosed s)
    (h : ∀ w ∈ F c, f w ∈ s)
    {x : EnergyCompletion hF} (hx : x ∈ completedFiltration hF c) :
    energyLift f hF hf x ∈ s := by
  rw [mem_completedFiltration_iff] at hx
  refine closure_minimal ?_ (hS.preimage (energyLift f hF hf).continuous) hx
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_preimage, energyLift_toEnergyCompletion]
  exact h w hw

end Lift

section Map

variable {S : Type*} [Ring S] {σ : R →+* S}
  {N : Type*} [AddCommGroup N] [Module S N] {G : ℝ → Submodule S N}
  (f : M →ₛₗ[σ] N)
  (hF : Antitone F) (hG : Antitone G)
  (hf : ∀ d, ∃ c, ∀ w ∈ F c, f w ∈ G d)

/-- Extend a uniformly energy-continuous map between filtered modules. -/
def energyMap : EnergyCompletion hF →SL[σ] EnergyCompletion hG :=
  energyLift ((toEnergyCompletion hG).comp f) hF fun U hU ↦ by
    obtain ⟨d, -, hd⟩ := (hasBasis_nhds_zero_completedFiltration hG).mem_iff.1 hU
    obtain ⟨c, hc⟩ := hf d
    exact ⟨c, fun w hw ↦ hd ((toEnergyCompletion_mem_completedFiltration_iff hG).2 (hc w hw))⟩

@[simp]
theorem energyMap_toEnergyCompletion (w : M) :
    energyMap f hF hG hf (toEnergyCompletion hF w) = toEnergyCompletion hG (f w) := by
  simp [energyMap]

/-- The extension preserves every input/output cutoff bound, including energy shifts. -/
theorem energyMap_mem {c d : ℝ}
    (h : ∀ w ∈ F c, f w ∈ G d)
    {x : EnergyCompletion hF} (hx : x ∈ completedFiltration hF c) :
    energyMap f hF hG hf x ∈ completedFiltration hG d := by
  rw [← SetLike.mem_coe, energyMap]
  refine energyLift_mem _ _ _ (isClosed_completedFiltration hG d) (fun w hw ↦ ?_) hx
  exact (toEnergyCompletion_mem_completedFiltration_iff hG).2 (h w hw)

/-- Extending the identity gives the identity on the completion. -/
@[simp]
theorem energyMap_id :
    energyMap LinearMap.id hF hF (fun d ↦ ⟨d, fun _ hw ↦ hw⟩) =
      ContinuousLinearMap.id R (EnergyCompletion hF) := by
  apply energyCompletion_ext
  intro w
  simp

variable {T P : Type*} [Ring T] [AddCommGroup P] [Module T P] {H : ℝ → Submodule T P}
  {τ : S →+* T} {ρ : R →+* T} [RingHomCompTriple σ τ ρ]

/-- Completion commutes with composition, independently of the cutoff bounds used. -/
theorem energyMap_comp (g : N →ₛₗ[τ] P)
    (hH : Antitone H) (hg : ∀ d, ∃ c, ∀ w ∈ G c, g w ∈ H d) :
    (energyMap g hG hH hg).comp (energyMap f hF hG hf) = energyMap (g.comp f) hF hH (fun d ↦ by
      obtain ⟨b, hb⟩ := hg d
      obtain ⟨c, hc⟩ := hf b
      exact ⟨c, fun w hw ↦ hb _ (hc w hw)⟩) := by
  apply energyCompletion_ext
  intro w
  simp

end Map

end LinearMap
