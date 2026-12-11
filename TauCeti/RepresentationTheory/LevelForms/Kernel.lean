/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.RepresentationTheory.LevelForms.Basic
import Mathlib.LinearAlgebra.BilinearMap
import TauCeti.Algebra.Group.Subgroup.Prod

/-!
# Kernel lifts of level forms

A linear-map-valued kernel on two groups is contravariant in the source level action and
covariant in the target level action. Applying it to a source form therefore gives a
class-invariant integrand. With finitely many source classes and rational scalars on the
codomain, its weighted class sum is a target form, linear in both the kernel and the source
form. At a finer source level the same operator is computed by dividing the finer class sum
by the relative index.

The class-sum formula follows `New.Data.homX` in `New/UpperBound/Objects/Columns.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src), as adapted in
TauCetiProject/TauCeti#49972 by sqrt-of-2. This module treats
only the construction from an equivariant kernel, not the analytic construction of theta kernels.
-/

public noncomputable section

open MulOpposite TauCeti

namespace Representation

variable {k G H M : Type*} [CommSemiring k] [Group G] [Group H]
  [AddCommMonoid M] [Module k M] {J : Subgroup G} {L : Subgroup H}

section Kernels

variable {N : Type*} [AddCommMonoid N] [Module k N]

/-- Kernels from level forms for `(Γ, J, ρ)` to those for `(Δ, L, σ)`. These are level forms
on `G × H` with coefficients in linear maps, on which the source level acts by inverse
precomposition and the target level by postcomposition. -/
def levelFormsKernels (ρ : Representation k Jᵐᵒᵖ M) (σ : Representation k Lᵐᵒᵖ N)
    (Γ : Subgroup G) (Δ : Subgroup H) : Submodule k (G × H → M →ₗ[k] N) :=
  let r := (J.prodEquiv L).toMonoidHom
  (linHom (ρ.comp ((MonoidHom.fst J L).comp r).op)
    (σ.comp ((MonoidHom.snd J L).comp r).op)).levelForms (Γ.prod Δ)

/-- The product level acts by inverse precomposition and postcomposition on the factors. -/
private theorem linHom_prod_apply {ρ : Representation k Jᵐᵒᵖ M} {σ : Representation k Lᵐᵒᵖ N}
    (p : J.prod L) (A : M →ₗ[k] N) :
    linHom (ρ.comp ((MonoidHom.fst J L).comp (J.prodEquiv L).toMonoidHom).op)
        (σ.comp ((MonoidHom.snd J L).comp (J.prodEquiv L).toMonoidHom).op) (op p) A =
      (σ (op ⟨p.val.2, (Subgroup.mem_prod.mp p.property).2⟩)).comp
        (A.comp (ρ (op ⟨p.val.1, (Subgroup.mem_prod.mp p.property).1⟩)⁻¹)) := by
  simp only [linHom_apply, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.op_apply_apply,
    MulEquiv.coe_toMonoidHom, MonoidHom.coe_fst, MonoidHom.coe_snd, unop_op, map_inv,
    Subgroup.prodEquiv_apply_fst, Subgroup.prodEquiv_apply_snd]

/-- A kernel is unchanged by the left arithmetic actions and intertwines the right level
actions contravariantly in the source and covariantly in the target. -/
@[simp]
theorem mem_levelFormsKernels_iff {ρ : Representation k Jᵐᵒᵖ M} {σ : Representation k Lᵐᵒᵖ N}
    {Γ : Subgroup G} {Δ : Subgroup H} {K : G × H → M →ₗ[k] N} :
    K ∈ ρ.levelFormsKernels σ Γ Δ ↔
      (∀ γ ∈ Γ, ∀ δ ∈ Δ, ∀ g h, K (γ * g, δ * h) = K (g, h)) ∧
      (∀ (u : J) (v : L) g h,
        K (g * u, h * v) = (σ (op v)).comp ((K (g, h)).comp (ρ (op u⁻¹)))) := by
  rw [levelFormsKernels, mem_levelForms_iff]
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨fun γ hγ δ hδ g h ↦ ?_, fun u v g h ↦ ?_⟩
    · simpa only [Prod.mk_mul_mk] using
        hl (γ, δ) (Subgroup.mem_prod.mpr ⟨hγ, hδ⟩) (g, h)
    simpa only [linHom_prod_apply, Prod.mk_mul_mk, Subtype.coe_eta, op_inv] using
      hr ⟨(u, v), Subgroup.mem_prod.mpr ⟨u.property, v.property⟩⟩ (g, h)
  · rintro ⟨hl, hr⟩
    refine ⟨fun p hp ⟨g, h⟩ ↦ ?_, fun p ⟨g, h⟩ ↦ ?_⟩
    · obtain ⟨hp₁, hp₂⟩ := Subgroup.mem_prod.mp hp
      simpa only [Prod.mul_def] using hl p.1 hp₁ p.2 hp₂ g h
    simpa only [Prod.mul_def, linHom_prod_apply, op_inv] using
      hr ⟨p.val.1, (Subgroup.mem_prod.mp p.property).1⟩
        ⟨p.val.2, (Subgroup.mem_prod.mp p.property).2⟩ g h

variable {Γ : Subgroup G} {Δ : Subgroup H}
  {ρ : Representation k Jᵐᵒᵖ M} {σ : Representation k Lᵐᵒᵖ N}

private theorem kernel_integrand_invariant (K : ρ.levelFormsKernels σ Γ Δ)
    (f : ρ.levelForms Γ) (h : H) :
    (∀ γ ∈ Γ, ∀ g, K.val (γ * g, h) (f.val (γ * g)) = K.val (g, h) (f.val g)) ∧
    (∀ u ∈ J, ∀ g, K.val (g * u, h) (f.val (g * u)) = K.val (g, h) (f.val g)) := by
  obtain ⟨hleft, hright⟩ := mem_levelFormsKernels_iff.mp K.property
  refine ⟨fun γ hγ g ↦ ?_, fun u hu g ↦ ?_⟩
  · have hK : K.val (γ * g, h) = K.val (g, h) := by
      simpa only [one_mul] using hleft γ hγ 1 Δ.one_mem g h
    rw [hK, levelForms_apply_mul_left f hγ g]
  · let j : J := ⟨u, hu⟩
    have hf : f.val (g * u) = ρ (op j) (f.val g) := levelForms_apply_mul_right f j g
    simpa only [j, Subgroup.coe_one, mul_one, op_one, map_one,
      LinearMap.comp_apply, hf, apply_op_apply_op, mul_inv_cancel, one_apply_eq_self] using
      LinearMap.congr_fun (hright j 1 g h) (f.val (g * u))

end Kernels

section Lift

variable {W : Type*} [AddCommGroup W] [Module k W] [Module ℚ W]
  {Γ : Subgroup G} {Δ : Subgroup H}
  {ρ : Representation k Jᵐᵒᵖ M} {σ : Representation k Lᵐᵒᵖ W}

private def kernelLiftValue [Finite (DoubleCoset.Quotient (Γ : Set G) J)]
    (K : ρ.levelFormsKernels σ Γ Δ) (f : ρ.levelForms Γ) :
    σ.levelForms Δ := by
  refine ⟨fun h ↦ doubleCosetClassSum Γ J (fun g ↦ K.val (g, h) (f.val g)), ?_⟩
  obtain ⟨hleft, hright⟩ := mem_levelFormsKernels_iff.mp K.property
  refine mem_levelForms_iff.mpr ⟨fun δ hδ h ↦ ?_, fun v h ↦ ?_⟩
  · refine congrArg _ (funext fun g ↦ ?_)
    simpa only [one_mul] using LinearMap.congr_fun (hleft 1 Γ.one_mem δ hδ g h) (f.val g)
  · refine Eq.trans ?_ (map_doubleCosetClassSum (σ (op v)).toAddMonoidHom _).symm
    refine congrArg _ (funext fun g ↦ ?_)
    simpa only [Subgroup.coe_one, mul_one, inv_one, op_one, map_one, LinearMap.comp_apply,
      Function.comp_apply, LinearMap.toAddMonoidHom_coe, one_apply_eq_self] using
      LinearMap.congr_fun (hright 1 v g h) (f.val g)

private theorem kernelLiftValue_apply [Finite (DoubleCoset.Quotient (Γ : Set G) J)]
    (K : ρ.levelFormsKernels σ Γ Δ) (f : ρ.levelForms Γ) (h : H) :
    (kernelLiftValue K f).val h = doubleCosetClassSum Γ J (fun g ↦ K.val (g, h) (f.val g)) :=
  -- By definition: the underlying function of `kernelLiftValue` is this class sum.
  (rfl)

/-- Integrate the evaluation of an equivariant kernel against a source form by the
stabilizer-weighted class sum, normalized at the source level `J`. The resulting target
form depends linearly on the kernel and on the source form. As in `doubleCosetClassSum`,
classes with infinite stabilizers have weight zero. -/
def levelFormsKernelLift (ρ : Representation k Jᵐᵒᵖ M) (σ : Representation k Lᵐᵒᵖ W)
    (Γ : Subgroup G) (Δ : Subgroup H) [Finite (DoubleCoset.Quotient (Γ : Set G) J)] :
    ρ.levelFormsKernels σ Γ Δ →ₗ[k] ρ.levelForms Γ →ₗ[k] σ.levelForms Δ := by
  refine LinearMap.mk₂ k kernelLiftValue (fun K K' f ↦ ?_) (fun r K f ↦ ?_)
    (fun K f f' ↦ ?_) (fun r K f ↦ ?_)
  all_goals
    refine Subtype.ext (funext fun h ↦ ?_)
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
      kernelLiftValue_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  all_goals first
    | exact doubleCosetClassSum_add _ _
    | exact (map_doubleCosetClassSum (Γ := Γ) (K := J) (DistribSMul.toAddMonoidHom W _) _).symm

variable [Finite (DoubleCoset.Quotient (Γ : Set G) J)]

/-- Evaluate the lifted form by taking the source class sum of the pointwise kernel evaluations. -/
@[simp] theorem levelFormsKernelLift_apply (K : ρ.levelFormsKernels σ Γ Δ)
    (f : ρ.levelForms Γ) (h : H) :
    ((ρ.levelFormsKernelLift σ Γ Δ K f : σ.levelForms Δ) : H → W) h =
      doubleCosetClassSum Γ J (fun g ↦ K.val (g, h) (f.val g)) :=
  -- `LinearMap.mk₂` applies `kernelLiftValue`, whose value is this class sum.
  (rfl)

/-- Any source double coset representatives may be used for the stabilizer-weighted sum. -/
theorem levelFormsKernelLift_apply_eq_finsum (K : ρ.levelFormsKernels σ Γ Δ)
    (f : ρ.levelForms Γ) (h : H) (c : DoubleCoset.Quotient (Γ : Set G) J → G)
    (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q) :
    ((ρ.levelFormsKernelLift σ Γ Δ K f : σ.levelForms Δ) : H → W) h =
      ∑ᶠ q, (Nat.card (mackeySubgroup (c q) J Γ) : ℚ)⁻¹ • K.val (c q, h) (f.val (c q)) := by
  rw [levelFormsKernelLift_apply]
  obtain ⟨hl, hr⟩ := kernel_integrand_invariant K f h
  exact doubleCosetClassSum_eq_finsum hl hr c hc

/-- When evaluating a kernel lift at a finer source level, divide its class sum by the relative
index. In particular, integration is unchanged when a smaller common fixing level is used. -/
theorem levelFormsKernelLift_apply_eq_inv_relIndex_smul (K : ρ.levelFormsKernels σ Γ Δ)
    (f : ρ.levelForms Γ) (h : H) {J' : Subgroup G} (hJ : J' ≤ J) [J'.IsFiniteRelIndex J] :
    ((ρ.levelFormsKernelLift σ Γ Δ K f : σ.levelForms Δ) : H → W) h =
      (J'.relIndex J : ℚ)⁻¹ • doubleCosetClassSum Γ J' (fun g ↦ K.val (g, h) (f.val g)) := by
  rw [levelFormsKernelLift_apply]
  obtain ⟨hl, hr⟩ := kernel_integrand_invariant K f h
  rw [doubleCosetClassSum_eq_relIndex_smul_of_le hl hr hJ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Subgroup.relIndex_ne_zero), one_smul]

end Lift

end Representation
