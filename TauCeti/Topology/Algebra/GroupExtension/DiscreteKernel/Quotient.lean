/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.GroupTheory.QuotientGroup.Map
import TauCeti.GroupTheory.GroupExtension.Of.Surjective
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.GroupExtension.DiscreteKernel

/-!
# Continuous sections of quotients with a discrete kernel

Let `f : E → Γ` be a homomorphism from a topological group and `M` a normal subgroup of `E` in the
kernel of `f`, such that the kernel of the induced homomorphism `E ⧸ M → Γ` is discrete. This file
constructs continuous sections of `E ⧸ M → Γ` and lifts continuous maps along `E ⧸ M' → E ⧸ M` for
`M' ≤ M`. By `QuotientGroup.discreteTopology_ker_lift` the kernel is discrete if `M` is open in the
kernel of `f`.

## Main results

* `QuotientGroup.exists_continuous_rightInverse_lift`: a continuous section of `E ⧸ M → Γ`.
* `QuotientGroup.exists_continuous_mapOfLE_eq`: a lift of a continuous map from `E ⧸ M` to `E ⧸ M'`.
* `QuotientGroup.exists_forall_continuous_rightInverse_lift`: compatible continuous sections for a
  decreasing sequence of subgroups.
-/

public section

open Topology TauCeti.QuotientGroup

namespace QuotientGroup

variable {E Γ : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group Γ]

/-- If the kernel of `E ⧸ M → Γ` is discrete and `E → Γ` is open and surjective, then `E ⧸ M → Γ`
has a continuous section. -/
theorem exists_continuous_rightInverse_lift [TopologicalSpace Γ] [NonarchimedeanGroup Γ]
    {f : E →* Γ} (hf : IsOpenMap f) (hfs : Function.Surjective f) {M : Subgroup E} [M.Normal]
    (hM : M ≤ f.ker) [DiscreteTopology (lift M f hM).ker] :
    ∃ t : Γ → E ⧸ M, Continuous t ∧ ∀ γ, lift M f hM (t γ) = γ := by
  obtain ⟨σ, hσ, -⟩ := TauCeti.GroupExtension.exists_continuous_section_of_isOpenMap
    (S := GroupExtension.ofSurjective (lift_surjective_of_surjective M f hfs hM))
    (by rw [GroupExtension.ofSurjective_inl]; exact IsEmbedding.subtypeVal)
    (by
      rw [GroupExtension.ofSurjective_rightHom]
      exact isOpenQuotientMap_mk.isOpenMap_iff.2 (by
        simpa only [Function.comp_def, lift_mk] using hf))
  refine ⟨σ, hσ, fun γ ↦ ?_⟩
  simpa only [GroupExtension.ofSurjective_rightHom] using σ.rightHom_section γ

/-- Let `M' ≤ M` and let the kernel of `E ⧸ M → Γ` be discrete. A continuous map to `E ⧸ M` lifts
to `E ⧸ M'` if its composite with `E ⧸ M → Γ` does. -/
theorem exists_continuous_mapOfLE_eq {X : Type*} [TopologicalSpace X] {f : E →* Γ}
    {M M' : Subgroup E} [M.Normal] [M'.Normal] (hM : M ≤ f.ker) (hle : M' ≤ M)
    [DiscreteTopology (lift M f hM).ker] {t : X → E ⧸ M} (ht : Continuous t)
    {u : X → E ⧸ M'} (hu : Continuous u)
    (h : ∀ x, lift M' f (hle.trans hM) (u x) = lift M f hM (t x)) :
    ∃ t' : X → E ⧸ M', Continuous t' ∧ ∀ x, mapOfLE hle (t' x) = t x := by
  have hs := mapOfLE_surjective hle
  let k (x : X) : (lift M f hM).ker := ⟨mapOfLE hle (u x) * (t x)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, lift_mapOfLE, h, mul_inv_cancel]⟩
  have hk : Continuous k := (((continuous_mapOfLE hle).comp hu).mul ht.inv).subtype_mk _
  refine ⟨fun x ↦ (Function.surjInv hs (k x))⁻¹ * u x, ((continuous_of_discreteTopology
    (f := fun z : (lift M f hM).ker ↦ Function.surjInv hs z)).comp hk).inv.mul hu, fun x ↦ ?_⟩
  simp only [map_mul, map_inv, Function.surjInv_eq hs, k, mul_inv_rev, inv_inv,
    inv_mul_cancel_right]

/-- Let `M i` be a decreasing sequence of normal subgroups of `E` in the kernel of `f : E → Γ` such
that the kernels of `E ⧸ M i → Γ` are discrete. If `f` is open and surjective, the maps
`E ⧸ M i → Γ` have compatible continuous sections. -/
theorem exists_forall_continuous_rightInverse_lift [TopologicalSpace Γ] [NonarchimedeanGroup Γ]
    {f : E →* Γ} (hf : IsOpenMap f) (hfs : Function.Surjective f) {M : ℕ → Subgroup E}
    [∀ i, (M i).Normal] (hM : ∀ i, M i ≤ f.ker) (hmono : ∀ i, M (i + 1) ≤ M i)
    [∀ i, DiscreteTopology (lift (M i) f (hM i)).ker] :
    ∃ t : ∀ i, Γ → E ⧸ M i, (∀ i, Continuous (t i)) ∧
      (∀ i γ, lift (M i) f (hM i) (t i γ) = γ) ∧
      ∀ i γ, mapOfLE (hmono i) (t (i + 1) γ) = t i γ := by
  let T (i : ℕ) := {t : Γ → E ⧸ M i // Continuous t ∧ ∀ γ, lift (M i) f (hM i) (t γ) = γ}
  have hT (i : ℕ) := exists_continuous_rightInverse_lift hf hfs (hM i)
  have hstep (i : ℕ) (t : T i) : ∃ t' : T (i + 1), ∀ γ, mapOfLE (hmono i) (t'.val γ) = t.val γ := by
    obtain ⟨u, hu, hur⟩ := hT (i + 1)
    obtain ⟨t', ht', h⟩ := exists_continuous_mapOfLE_eq (hM i) (hmono i) t.property.1 hu fun γ ↦ by
      rw [hur, t.property.2]
    exact ⟨⟨t', ht', fun γ ↦ by rw [← lift_mapOfLE (hmono i) f (hM i), h, t.property.2]⟩, h⟩
  choose next hnext using hstep
  let t (i : ℕ) : T i := Nat.rec ⟨_, (hT 0).choose_spec⟩ next i
  exact ⟨fun i ↦ (t i).val, fun i ↦ (t i).property.1, fun i ↦ (t i).property.2,
    fun i ↦ hnext i (t i)⟩

end QuotientGroup
