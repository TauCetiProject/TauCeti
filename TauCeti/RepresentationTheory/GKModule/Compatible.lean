/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.EndLie.Conj
public import TauCeti.Geometry.Lie.Tangent.Differential
public import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.RepresentationTheory.Continuous.GFinite.DerivedAction
public import TauCeti.RepresentationTheory.GKModule.Basic

/-!
# Compatible `(𝔤, K)`-modules

Let `K` be a Lie group modelled on `I` over `ℝ`, let `𝔤` be a Lie algebra over a normed field
extension `k` of `ℝ` (in the analytic theory `k = ℂ` and `𝔤` is a complexified Lie algebra) and let
`ι : Lie K → 𝔤` be the differentiated inclusion: for a Lie group `G` containing `K` through
`j : K →* G`, this is `c ∘ₗ (j.groupLieAlgebraMap I I').toLinearMap`, the differential
`MonoidHom.groupLieAlgebraMap` of `j` at `1` followed by a linear map `c : Lie G → 𝔤` (in the
analytic theory, the inclusion of `Lie G` into its complexification). A `(𝔤, K)`-module `M` in the
sense of harmonic analysis is a `TauCeti.GKModule` whose `K`-action is smooth on each
finite-dimensional `K`-stable subspace, with differential the action of `Lie K` through `ι`.

Every vector lies in the finite-dimensional `K`-stable span of its orbit, and a map into a
finite-dimensional space is smooth exactly when its coordinates are, with derivative computed
coordinatewise. So the condition is stated on matrix coefficients: for every linear functional `f`
and vector `v`, the function `g ↦ f (ρ g v)` is smooth, and its differential at `1` sends
`X ∈ Lie K` to `f ⁅ι X, v⁆`. No topology on `V` is needed.

Admissibility and the Harish-Chandra condition of `TauCeti.GKModule` are properties of the
underlying algebraic module and use no compatibility: a Harish-Chandra module in the sense of
harmonic analysis is a `TauCeti.GKModule` `M` with `M.IsCompatible ι` and
`M.IsHarishChandraModule`.

## Main definitions

* `TauCeti.GKModule.IsCompatible M ι`: the `K`-action of `M` is smooth on finite-dimensional
  `K`-stable subspaces, with differential the action of `Lie K` through `ι`.
* `TauCeti.GKModule.glStd V`: for a finite-dimensional real normed space `V`, the defining
  representation of `GL(V)` on `V` as a `(𝔤𝔩(V), GL(V))`-module, with `GL(V)` acting on `𝔤𝔩(V)` by
  conjugation (`TauCeti.EndLie.conj`).

## Main statements

* `TauCeti.GKModule.IsCompatible.isContinuousGFinite`: the action of `K` on a compatible
  `(𝔤, K)`-module is continuous and locally finite.
* `TauCeti.GKModule.isCompatible_iff_derivedAction`: compatibility says that the derived action of
  `Lie K` is the action through `ι`.
* `TauCeti.GKModule.IsCompatible.lie_mem_of_forall_ρ_apply_mem`: a subspace containing the `K`-orbit
  of a vector `v` contains the images of `v` under `Lie K`.
* `TauCeti.GKModule.IsCompatible.map_lie`: a `K`-equivariant map between compatible modules commutes
  with the action of `Lie K`.
* `TauCeti.GKModule.IsCompatible.lie_mem`: a `K`-stable subspace of a compatible module is stable
  under `Lie K`.
* `TauCeti.GKModule.isCompatible_glStd`: `glStd V` is compatible with the differentiated inclusion
  of `GL(V)` in itself.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), 45–111, §4.1.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), §3.3.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.GKModule

variable {k 𝔤 : Type*} [NontriviallyNormedField k] [NormedAlgebra ℝ k] [LieRing 𝔤]
  [LieAlgebra k 𝔤] [Module ℝ 𝔤] [IsScalarTower ℝ k 𝔤]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K]
  {Ad : Representation k K 𝔤} [Ad.IsLieAction] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule 𝔤 V] [LieModule k 𝔤 V]

/-- A `(𝔤, K)`-module `M` is **compatible** with a map `ι : Lie K → 𝔤` when its `K`-action is
smooth on every finite-dimensional `K`-stable subspace with differential the action of `Lie K`
through `ι`. This is stated on matrix coefficients: each `g ↦ f (M.ρ g v)` is smooth, with
differential at `1` sending `X` to `f ⁅ι X, v⁆`. -/
structure IsCompatible (M : GKModule Ad V) (ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤) : Prop where
  /-- Every matrix coefficient of the `K`-action is smooth. -/
  contMDiff (f : Module.Dual k V) (v : V) : ContMDiff I 𝓘(ℝ, k) ∞ fun g ↦ f (M.ρ g v)
  /-- The differential of the `K`-action at `1` is the action of `Lie K` through `ι`. -/
  mfderiv_apply (f : Module.Dual k V) (v : V) (X : GroupLieAlgebra I K) :
    mfderiv I 𝓘(ℝ, k) (fun g ↦ f (M.ρ g v)) 1 X = f ⁅ι X, v⁆

omit [IsScalarTower ℝ k 𝔤] in
/-- The action of `K` on a compatible `(𝔤, K)`-module is continuous and locally finite. -/
theorem IsCompatible.isContinuousGFinite {M : GKModule Ad V} {ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤}
    (hM : M.IsCompatible ι) : M.ρ.IsContinuousGFinite where
  isGFinite := M.isGFinite
  continuous_dual_apply f v := (hM.contMDiff f v).continuous

omit [IsScalarTower ℝ k 𝔤] in
/-- The differential of the `K`-action at `1` is the action of `Lie K` through `ι`, for the
derivative with values in `k`. -/
theorem IsCompatible.mvfderiv_apply {M : GKModule Ad V} {ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤}
    (hM : M.IsCompatible ι) (f : Module.Dual k V) (v : V) (X : GroupLieAlgebra I K) :
    mvfderiv I (fun g ↦ f (M.ρ g v)) 1 X = f ⁅ι X, v⁆ := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    hM.mfderiv_apply]

omit [IsScalarTower ℝ k 𝔤] in
/-- If a subspace `W` of a compatible `(𝔤, K)`-module contains the `K`-orbit of `v`, then it
contains `⁅ι X, v⁆` for every `X ∈ Lie K`. In particular a `K`-stable subspace is stable under
`Lie K`. -/
theorem IsCompatible.lie_mem_of_forall_ρ_apply_mem {M : GKModule Ad V}
    {ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤} (hM : M.IsCompatible ι) {W : Submodule k V} {v : V}
    (h : ∀ g, M.ρ g v ∈ W) (X : GroupLieAlgebra I K) : ⁅ι X, v⁆ ∈ W := by
  by_contra hmem
  obtain ⟨f, hf, hWf⟩ := Submodule.exists_le_ker_of_notMem hmem
  have h0 : (fun g ↦ f (M.ρ g v)) = fun _ ↦ 0 := funext fun g ↦ hWf (h g)
  refine hf ?_
  rw [← hM.mvfderiv_apply, h0, mvfderiv_const]
  simp

omit [IsScalarTower ℝ k 𝔤] in
/-- **A `K`-equivariant map between compatible `(𝔤, K)`-modules commutes with `Lie K`.** -/
theorem IsCompatible.map_lie {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W]
    [LieModule k 𝔤 W] {M : GKModule Ad V} {N : GKModule Ad W} {ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤}
    (hM : M.IsCompatible ι) (hN : N.IsCompatible ι) (φ : M.ρ.IntertwiningMap N.ρ)
    (X : GroupLieAlgebra I K) (v : V) : φ ⁅ι X, v⁆ = ⁅ι X, φ v⁆ := by
  refine Module.eval_apply_injective k (LinearMap.ext fun f ↦ ?_)
  rw [Module.Dual.eval_apply, Module.Dual.eval_apply, ← hN.mvfderiv_apply]
  simpa [φ.isIntertwining] using (hM.mvfderiv_apply (f ∘ₗ φ.toLinearMap) v X).symm

omit [IsScalarTower ℝ k 𝔤] in
/-- **`K`-stable subspaces are stable under `Lie K`.** A subspace of a compatible `(𝔤, K)`-module
stable under `K` is stable under the `k`-span of the image of `Lie K` in `𝔤`. -/
theorem IsCompatible.lie_mem {M : GKModule Ad V} {ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤}
    (hM : M.IsCompatible ι) (E : Subrepresentation M.ρ) {x : 𝔤}
    (hx : x ∈ Submodule.span k (Set.range ι)) {e : V} (he : e ∈ E.toSubmodule) :
    ⁅x, e⁆ ∈ E.toSubmodule := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, rfl⟩ := hx
    -- A functional vanishing on `E` has zero matrix coefficient at `e`.
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff E.toSubmodule _).1 fun f hf ↦ ?_
    have h : (fun g ↦ f (M.ρ g e)) = fun _ ↦ 0 := funext fun g ↦
      (Submodule.mem_dualAnnihilator f).1 hf _ (E.apply_mem_toSubmodule g he)
    rw [← hM.mvfderiv_apply, h, mvfderiv_const, _root_.zero_apply]
  | zero => simp
  | add x y _ _ hx hy => simpa only [add_lie] using add_mem hx hy
  | smul c x _ hx => simpa only [smul_lie] using Submodule.smul_mem _ c hx

section DerivedAction

open Representation.IsContinuousGFinite
open scoped TensorProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {𝕜 𝔤 : Type*} [RCLike 𝕜] [LieRing 𝔤] [LieAlgebra 𝕜 𝔤] [Module ℝ 𝔤]
  [FiniteDimensional ℝ E] [LieGroup I ∞ K] {Ad : Representation 𝕜 K 𝔤} [Ad.IsLieAction]
  {V : Type*} [AddCommGroup V] [Module 𝕜 V] [LieRingModule 𝔤 V] [LieModule 𝕜 𝔤 V]
  {M : GKModule Ad V} {ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤}

/-- **Compatibility in terms of the derived action**: a `(𝔤, K)`-module is compatible with `ι` when
its `K`-action is continuous and `Lie K` acts through `ι` by the derived action. -/
theorem isCompatible_iff_derivedAction : M.IsCompatible ι ↔
    ∃ h : M.ρ.IsContinuousGFinite, ∀ (X : GroupLieAlgebra I K) (v : V),
      h.derivedAction I (1 ⊗ₜ X) v = ⁅ι X, v⁆ := by
  refine ⟨fun hM ↦ ⟨hM.isContinuousGFinite, fun X v ↦
    derivedAction_one_tmul_apply_eq_iff _ |>.2 fun f ↦ (hM.mvfderiv_apply f v X).symm⟩, ?_⟩
  rintro ⟨h, hX⟩
  refine ⟨h.contMDiff_dual_apply, fun f v X ↦ ?_⟩
  rw [h.derivedAction_one_tmul_apply_eq_iff.1 (hX X v) f,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]

/-- On a compatible `(𝔤, K)`-module the derived action of `𝕜 ⊗ Lie K` is the action through the
linear extension of `ι`. This is not a `simp` lemma: `ι` occurs in the left side only inside a
proof, so `simp` cannot find it. -/
theorem IsCompatible.derivedAction_apply [IsScalarTower ℝ 𝕜 𝔤] (hM : M.IsCompatible ι)
    (y : 𝕜 ⊗[ℝ] GroupLieAlgebra I K) (v : V) :
    hM.isContinuousGFinite.derivedAction I y v = ⁅ι.liftBaseChange 𝕜 y, v⁆ := by
  obtain ⟨h, hX⟩ := isCompatible_iff_derivedAction.1 hM
  induction y with
  | tmul c X => rw [derivedAction_tmul_apply, hX, LinearMap.liftBaseChange_tmul, smul_lie]
  | add y z hy hz => simp only [map_add, LinearMap.add_apply, add_lie, hy, hz]

end DerivedAction

section GeneralLinear

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [FiniteDimensional ℝ V]

/-- The defining representation of `GL(V)` on `V`, as a `(𝔤𝔩(V), GL(V))`-module, with `GL(V)`
acting on `𝔤𝔩(V)` by conjugation through its image in the units of `Module.End ℝ V`. -/
noncomputable def glStd : GKModule ((EndLie.conj ℝ V).comp
    (Units.map (ContinuousLinearMap.toLinearMapRingHom :
      (V →L[ℝ] V) →+* Module.End ℝ V).toMonoidHom)) V where
  ρ := (ContinuousLinearMap.toLinearMapRingHom : (V →L[ℝ] V) →+* Module.End ℝ V).toMonoidHom.comp
    (Units.coeHom _)
  map_lie g X v := by
    have hv : (↑g⁻¹ : V →L[ℝ] V) ((g : V →L[ℝ] V) v) = v := by
      rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
    simp [hv]
  isGFinite v := .of_finiteDimensional v

variable {V} in
/-- `GL(V)` acts on `V` by evaluation. -/
@[simp]
theorem glStd_ρ_apply (g : (V →L[ℝ] V)ˣ) (v : V) : (glStd V).ρ g v = (g : V →L[ℝ] V) v :=
  (rfl)

/-- The defining representation of `GL(V)` is compatible with the differentiated inclusion of
`GL(V)` in itself: its matrix coefficients `g ↦ f (g v)` are smooth, with differential
`X ↦ f (X v)` at `1`. -/
theorem isCompatible_glStd : (glStd V).IsCompatible
    ((EndLie.ofContinuousLinearMap ℝ V).toLinearMap ∘ₗ
      ((MonoidHom.id (V →L[ℝ] V)ˣ).groupLieAlgebraMap
        𝓘(ℝ, V →L[ℝ] V) 𝓘(ℝ, V →L[ℝ] V)).toLinearMap) := by
  have key (f : Module.Dual ℝ V) (v : V) : (fun g : (V →L[ℝ] V)ˣ ↦ f ((glStd V).ρ g v)) =
      (LinearMap.toContinuousLinearMap f ∘L ContinuousLinearMap.apply ℝ V v) ∘ Units.val := by
    funext g
    simp
  refine ⟨fun f v ↦ ?_, fun f v X ↦ ?_⟩
  · rw [key]
    exact (ContinuousLinearMap.contMDiff _).comp Units.contMDiff_val
  · rw [key, ((ContinuousLinearMap.hasMFDerivAt _).comp 1 (Units.hasMFDerivAt_val 1)).mfderiv,
      MonoidHom.groupLieAlgebraMap_id]
    have h (Y : V →L[ℝ] V) : ⁅EndLie.ofContinuousLinearMap ℝ V Y, v⁆ = Y v := by simp
    -- `GroupLieAlgebra 𝓘(ℝ, V →L[ℝ] V) (V →L[ℝ] V)ˣ` is `V →L[ℝ] V` only by definition, so
    -- `simp` cannot apply `LinearMap.comp_id` across it; up to that unfolding, the goal is `h`.
    exact congrArg f (h X).symm

end GeneralLinear

end TauCeti.GKModule
