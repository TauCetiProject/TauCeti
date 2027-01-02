/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.Completed.Basic
import TauCeti.LinearAlgebra.Span.Eventual
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Continuous cocycles and the completed relative homology `H₁(Γ, H; M)`

Let `Γ` be a compact topological group, `H` a subgroup, `I` an ideal of a commutative ring `R`, `M`
a finitely generated `R`-module with an `R`-linear action of `Γ`, and `T` an `I`-adically complete
`R`-module; `M` and `T` carry their `I`-adic topologies. This file proves the universal property of
the completed relative homology `TauCeti.CompletedRelativeBarH1 I H M`: its continuous `R`-linear
maps to `T` are the **continuous relative cocycles**, the continuous maps `α : Γ × M → T` which are
`R`-linear in `M`, vanish on `H × M` and satisfy

`α (g g', m) = α (g, g' m) + α (g', m)`.

The bijection sends `φ` to `(g, m) ↦ φ ([g] ⊗ m)`
(`TauCeti.CompletedRelativeBarH1.homEquivContinuousCocycles`). For a profinite group `Γ`, `R = ℤ_p`
and `I = (p)` the modules `T` include all finitely generated `ℤ_p`-modules, by
`IsAdicComplete.of_finite`, and the statement is the input for the universal continuous extension of
`M` by a finitely generated `ℤ_p`-module with trivial action.

The point is that a cocycle is automatically continuous for the inverse limit. Modulo `Iⁿ T` the
elements `u` of `Γ` for which `α (u, ·)` vanishes form a subgroup, which is open because `M` is
finitely generated, and so contains an open normal subgroup `U` because `Γ` is compact; then `α`
modulo `Iⁿ T` factors through the level `H₁(Γ ⧸ U, HU ⧸ U; (M ⧸ Iⁿ M)_U)`. In particular the action
of `Γ` on `M` need not be assumed continuous.

## Main definitions

* `TauCeti.continuousRelativeCocycles H M T`: the module of continuous relative cocycles.
* `TauCeti.CompletedRelativeBarH1.homEquivContinuousCocycles`: the universal property.

## Main results

* `TauCeti.RelativeBarH1.exists_openNormalSubgroup_comp_mk_eq_zero`: a linear map `φ` out of
  `H₁(Γ, H; M)` for which `φ ([g] ⊗ m)` vanishes for `g` near `1` kills the classes `[u] ⊗ m` for
  `u` in some open normal subgroup.
* `TauCeti.CompletedRelativeBarH1.exists_continuousLinearMap_apply_of_eq`: a linear map `φ` from
  `H₁(Γ, H; M)` to an `I`-adically complete module extends to a continuous linear map out of the
  completed homology if, modulo each `Iⁿ`, it kills the classes `[u] ⊗ m` for `u` in some open
  normal subgroup. No compactness is needed here.
* `TauCeti.CompletedRelativeBarH1.exists_continuousLinearMap_apply_of_eq_of_continuousAt`:
  a linear map `φ` out of `H₁(Γ, H; M)` for which `g ↦ φ ([g] ⊗ m)` is continuous at `1` for every
  `m` extends to a continuous linear map out of the completed homology, if `T` is `I`-adically
  complete with its `I`-adic topology.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §7.4.
-/

public noncomputable section

open Topology

universe u v w

namespace TauCeti

open RelativeBarH1

variable {R : Type u} {Γ : Type v} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  {I : Ideal R} {H : Subgroup Γ} {M : Rep.{w} R Γ}
  {T : Type*} [AddCommGroup T] [Module R T]

/-- Let `Γ` be a compact group and `M` finitely generated. If a linear map `φ` out of
`H₁(Γ, H; M)` satisfies, for every `m`, `φ ([g] ⊗ m) = 0` for all `g` in a neighbourhood of `1`,
then there is an open normal subgroup `U` with `φ ([u] ⊗ m) = 0` for all `u ∈ U` and all `m`. -/
theorem RelativeBarH1.exists_openNormalSubgroup_comp_mk_eq_zero [SeparatelyContinuousMul Γ]
    [CompactSpace Γ] [Module.Finite R M.V] (φ : RelativeBarH1 H M →ₗ[R] T)
    (hφ : ∀ m, ∀ᶠ g in 𝓝 (1 : Γ), φ (RelativeBarH1.mk H M g m) = 0) :
    ∃ U : OpenNormalSubgroup Γ, ∀ u ∈ U.toSubgroup, φ ∘ₗ RelativeBarH1.mk H M u = 0 := by
  let K : Subgroup Γ :=
    { carrier := {u | φ ∘ₗ RelativeBarH1.mk H M u = 0}
      one_mem' := by simp
      mul_mem' := fun {u v} (hu : _ = 0) (hv : _ = 0) ↦ LinearMap.ext fun m ↦ by
        rw [comp_mk_mul_apply, hu, hv, LinearMap.zero_apply, LinearMap.zero_apply, add_zero]
      inv_mem' := fun {u} (hu : _ = 0) ↦ LinearMap.ext fun m ↦ by
        have key := comp_mk_mul_apply φ u⁻¹ u (M.ρ u⁻¹ m)
        rw [hu, inv_mul_cancel, mk_one, LinearMap.comp_zero, LinearMap.zero_apply, add_zero,
          Representation.self_inv_apply] at key
        exact key.symm }
  have h : ∀ᶠ g in 𝓝 (1 : Γ), φ ∘ₗ RelativeBarH1.mk H M g = 0 :=
    Module.Finite.eventually_linearMap_eq fun m ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hφ m
  have hK : (K : Set Γ) ∈ 𝓝 1 := by
    filter_upwards [h] with g hg using hg
  let K' : OpenSubgroup Γ := ⟨K, K.isOpen_of_mem_nhds hK⟩
  have := K'.finiteIndex_toSubgroup
  obtain ⟨U, hU, -⟩ := K'.exists_openNormalSubgroup_le
  exact ⟨U, fun u hu ↦ hU hu⟩

/-! ### Continuous relative cocycles -/

section Cocycles

variable [TopologicalSpace M.V] [TopologicalSpace T] [ContinuousAdd T] [ContinuousConstSMul R T]

variable (H M T) in
/-- **The continuous relative cocycles** of the pair `(Γ, H)` with coefficients in `M` and values
in `T`: the jointly continuous maps `α : Γ × M → T`, linear in `M`, which satisfy
`α (g g', m) = α (g, g' m) + α (g', m)` and vanish on `H × M`. -/
def continuousRelativeCocycles : Submodule R (Γ → M.V →ₗ[R] T) where
  carrier := {α | (∀ g g' m, α (g * g') m = α g (M.ρ g' m) + α g' m) ∧ (∀ h ∈ H, α h = 0) ∧
    Continuous fun p : Γ × M.V ↦ α p.1 p.2}
  zero_mem' := ⟨by simp, by simp, continuous_const⟩
  add_mem' {α β} hα hβ := ⟨fun g g' m ↦ by
      simp only [Pi.add_apply, LinearMap.add_apply, hα.1, hβ.1]
      abel,
    fun h hh ↦ by simp [hα.2.1 h hh, hβ.2.1 h hh], hα.2.2.add hβ.2.2⟩
  smul_mem' r α hα := ⟨fun g g' m ↦ by simp [hα.1],
    fun h hh ↦ by simp [hα.2.1 h hh], hα.2.2.const_smul r⟩

lemma mem_continuousRelativeCocycles_iff {α : Γ → M.V →ₗ[R] T} :
    α ∈ continuousRelativeCocycles H M T ↔
      (∀ g g' m, α (g * g') m = α g (M.ρ g' m) + α g' m) ∧ (∀ h ∈ H, α h = 0) ∧
        Continuous fun p : Γ × M.V ↦ α p.1 p.2 :=
  Iff.rfl

end Cocycles

namespace CompletedRelativeBarH1

variable [TopologicalSpace T]

section Lift

variable (φ : RelativeBarH1 H M →ₗ[R] T)

variable (I) in
/-- If a linear map `φ` out of `H₁(Γ, H; M)` kills the classes of an open normal subgroup `U`
modulo `Iⁿ T`, its reduction modulo `Iⁿ T` factors through the completed homology, by way of the
level at `U` and `n`. -/
private def liftMod (n : ℕ) (U : OpenNormalSubgroup Γ)
    (hU : ∀ u ∈ U.toSubgroup,
      ((I ^ n • (⊤ : Submodule R T)).mkQ ∘ₗ φ) ∘ₗ RelativeBarH1.mk H M u = 0) :
    CompletedRelativeBarH1 I H M →ₗ[R] T ⧸ I ^ n • (⊤ : Submodule R T) :=
  liftLevel ((I ^ n • (⊤ : Submodule R T)).mkQ ∘ₗ φ) hU
    (by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
      exact Submodule.smul_top_le_comap_smul_top (I ^ n) φ) ∘ₗ
    proj I H M U n

omit [TopologicalSpace T] in
/-- The value of `liftMod` at `x` is read off any element of `H₁(Γ, H; M)` with the same
projection to the level. -/
private lemma liftMod_eq {n : ℕ} {U : OpenNormalSubgroup Γ}
    (hU : ∀ u ∈ U.toSubgroup,
      ((I ^ n • (⊤ : Submodule R T)).mkQ ∘ₗ φ) ∘ₗ RelativeBarH1.mk H M u = 0)
    {x : CompletedRelativeBarH1 I H M} {y : RelativeBarH1 H M}
    (h : proj I H M U n (of I H M y) = proj I H M U n x) :
    liftMod I φ n U hU x = Submodule.Quotient.mk (φ y) := by
  rw [liftMod, LinearMap.comp_apply, ← h, proj_of, liftLevel_toLevel, LinearMap.comp_apply,
    Submodule.mkQ_apply]

variable [IsAdicComplete I T]

/-- **Extension to the completed homology**: let `T` be an `I`-adically complete module with its
`I`-adic topology, and `φ` a linear map from `H₁(Γ, H; M)` to `T`. Suppose that for every `n` there
is an open normal subgroup `U` with `φ ([u] ⊗ m) ∈ Iⁿ T` for all `u ∈ U` and all `m`. Then `φ`
extends to a continuous linear map out of the completed relative homology. The extension is unique
(`continuousLinearMap_ext`). -/
theorem exists_continuousLinearMap_apply_of_eq
    (hT : ‹TopologicalSpace T› = I.adicModuleTopology T)
    (hφ : ∀ n : ℕ, ∃ U : OpenNormalSubgroup Γ, ∀ u ∈ U.toSubgroup, ∀ m,
      φ (RelativeBarH1.mk H M u m) ∈ (I ^ n • ⊤ : Submodule R T)) :
    ∃ f : CompletedRelativeBarH1 I H M →L[R] T, ∀ x, f (of I H M x) = φ x := by
  have hbasis : (𝓝 (0 : T)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (I ^ n • (⊤ : Submodule R T) : Submodule R T) := by
    rw [hT]
    exact I.hasBasis_nhds_zero_adicModule
  have : IsTopologicalAddGroup T := by
    let := I.adicTopology
    rw [hT]
    infer_instance
  -- Modulo `Iⁿ T`, the map `φ` factors through a level.
  have h (n : ℕ) : ∃ U : OpenNormalSubgroup Γ, ∀ u ∈ U.toSubgroup,
      ((I ^ n • (⊤ : Submodule R T)).mkQ ∘ₗ φ) ∘ₗ RelativeBarH1.mk H M u = 0 :=
    (hφ n).imp fun U hU u hu ↦ LinearMap.ext fun m ↦
      (Submodule.Quotient.mk_eq_zero _).2 (hU u hu m)
  choose U hU using h
  have hcompat {m n : ℕ} (hmn : m ≤ n) :
      Submodule.factorPow I T hmn ∘ₗ liftMod I φ n (U n) (hU n) = liftMod I φ m (U m) (hU m) := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨y, hy⟩ := exists_proj_of_eq x (U m ⊓ U n) n
    rw [LinearMap.comp_apply, liftMod_eq φ (hU n) (proj_eq_proj_of_le inf_le_right le_rfl hy),
      liftMod_eq φ (hU m) (proj_eq_proj_of_le inf_le_left hmn hy)]
    exact Submodule.factor_mk _ _
  let F : CompletedRelativeBarH1 I H M →ₗ[R] T :=
    IsAdicComplete.lift I (fun n ↦ liftMod I φ n (U n) (hU n)) hcompat
  have hF (n : ℕ) (x : CompletedRelativeBarH1 I H M) :
      Submodule.Quotient.mk (F x) = liftMod I φ n (U n) (hU n) x :=
    IsAdicComplete.mk_lift I hcompat n x
  have : Continuous F := by
    refine continuous_of_continuousAt_zero F ?_
    rw [ContinuousAt, map_zero]
    refine (hasBasis_nhds_zero.tendsto_iff hbasis).2 fun n _ ↦
      ⟨(U n, n), trivial, fun x hx ↦ ?_⟩
    rw [SetLike.mem_coe, ← Submodule.Quotient.mk_eq_zero, hF,
      liftMod_eq φ (hU n) (y := 0) (by rw [map_zero, map_zero, LinearMap.mem_ker.1 hx]), map_zero,
      Submodule.Quotient.mk_zero]
  refine ⟨⟨F, this⟩, fun x ↦ IsHausdorff.eq_iff_smodEq (I := I) |>.2 fun n ↦ ?_⟩
  exact (hF n _).trans (liftMod_eq φ (hU n) rfl)

variable [SeparatelyContinuousMul Γ] [CompactSpace Γ] [Module.Finite R M.V]

/-- **Extension to the completed homology, for a compact group**: let `Γ` be a compact group, `M`
finitely generated and `T` an `I`-adically complete module with its `I`-adic topology. A linear map
`φ` out of `H₁(Γ, H; M)` for which `g ↦ φ ([g] ⊗ m)` is continuous at `1` for every `m` extends to a
continuous linear map out of the completed relative homology. -/
theorem exists_continuousLinearMap_apply_of_eq_of_continuousAt
    (hT : ‹TopologicalSpace T› = I.adicModuleTopology T)
    (hφ : ∀ m, ContinuousAt (fun g ↦ φ (RelativeBarH1.mk H M g m)) 1) :
    ∃ f : CompletedRelativeBarH1 I H M →L[R] T, ∀ x, f (of I H M x) = φ x := by
  refine exists_continuousLinearMap_apply_of_eq φ hT fun n ↦ ?_
  have hn : ((I ^ n • ⊤ : Submodule R T) : Set T) ∈ 𝓝 0 := by
    rw [hT]
    exact I.hasBasis_nhds_zero_adicModule.mem_of_mem (i := n) trivial
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_comp_mk_eq_zero
    ((I ^ n • (⊤ : Submodule R T)).mkQ ∘ₗ φ) fun m ↦ by
      have hm := hφ m
      rw [ContinuousAt, mk_one, LinearMap.zero_apply, map_zero] at hm
      filter_upwards [hm hn] with g hg
      rwa [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨U, fun u hu m ↦ (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun (hU u hu) m)⟩

variable (H M T) [TopologicalSpace M.V] [ContinuousAdd T] [ContinuousConstSMul R T]

/-- **The universal property of the completed relative homology.** Let `Γ` be a compact group, `M`
a finitely generated module with a linear action of `Γ` and `T` an `I`-adically complete module,
both with their `I`-adic topologies. Then `φ ↦ ((g, m) ↦ φ ([g] ⊗ m))` is a linear bijection from
the continuous linear maps `H₁(Γ, H; M)^ → T` onto the continuous relative cocycles, the
continuous maps `α : Γ × M → T` which are linear in `M`, vanish on `H × M` and satisfy
`α (g g', m) = α (g, g' m) + α (g', m)`.

The topology of `M` may also be finer than the `I`-adic one: this does not change the continuous
cocycles. -/
def homEquivContinuousCocycles (hM : ‹TopologicalSpace M.V› ≤ I.adicModuleTopology M.V)
    (hT : ‹TopologicalSpace T› = I.adicModuleTopology T) :
    (CompletedRelativeBarH1 I H M →L[R] T) ≃ₗ[R] continuousRelativeCocycles H M T :=
  .ofBijective
    { toFun := fun f ↦ ⟨fun g ↦ (f.toLinearMap ∘ₗ of I H M) ∘ₗ RelativeBarH1.mk H M g,
        comp_mk_mul_apply _, fun _ hh ↦ comp_mk_eq_zero_of_mem _ hh,
        f.continuous.comp (continuous_of_mk hM)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ⟨fun f f' h ↦
      have : T2Space T := hT ▸ I.t2Space_adicModuleTopology
      continuousLinearMap_ext fun g ↦ LinearMap.congr_fun (congrFun (congrArg Subtype.val h) g),
    fun α ↦ by
      obtain ⟨hα, hH, hcont⟩ := mem_continuousRelativeCocycles_iff.1 α.property
      obtain ⟨f, hf⟩ := exists_continuousLinearMap_apply_of_eq_of_continuousAt (I := I)
        (RelativeBarH1.lift _ hα hH) hT fun m ↦ by
          simp only [lift_mk]
          exact (hcont.comp (.prodMk_left m)).continuousAt
      exact ⟨f, Subtype.ext <| funext fun g ↦ LinearMap.ext fun m ↦ (hf _).trans (lift_mk ..)⟩⟩

variable {H M T}

@[simp]
lemma homEquivContinuousCocycles_apply (hM : ‹TopologicalSpace M.V› ≤ I.adicModuleTopology M.V)
    (hT : ‹TopologicalSpace T› = I.adicModuleTopology T)
    (f : CompletedRelativeBarH1 I H M →L[R] T) (g : Γ) (m : M.V) :
    (homEquivContinuousCocycles H M T hM hT f).val g m =
      f (of I H M (RelativeBarH1.mk H M g m)) :=
  (rfl)

/-- The continuous linear map attached to a continuous cocycle `α` sends `[g] ⊗ m` to
`α (g, m)`. -/
@[simp]
lemma homEquivContinuousCocycles_symm_of_mk
    (hM : ‹TopologicalSpace M.V› ≤ I.adicModuleTopology M.V)
    (hT : ‹TopologicalSpace T› = I.adicModuleTopology T)
    (α : continuousRelativeCocycles H M T) (g : Γ) (m : M.V) :
    (homEquivContinuousCocycles H M T hM hT).symm α (of I H M (RelativeBarH1.mk H M g m)) =
      α.val g m := by
  rw [← homEquivContinuousCocycles_apply hM hT, LinearEquiv.apply_symm_apply]

end Lift

end CompletedRelativeBarH1

end TauCeti
