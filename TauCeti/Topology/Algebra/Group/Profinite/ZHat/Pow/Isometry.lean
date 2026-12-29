/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.ZMod
public import TauCeti.Topology.MetricSpace.Isometry.Group
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.Topology.Separation.Hausdorff
public import TauCeti.Topology.MetricSpace.Ultra.Isometry

/-!
# Profinite powers of isometries

For an isometric equivalence of a complete ultrametric space whose factorial powers tend pointwise
to the identity, `zHat.liftIsometryEquiv` extends the integer powers to a continuous homomorphism
on the profinite integers. Under the same hypotheses, `zHat.liftIsometryEquiv_gen` gives its
value on the generator, and `zHat.liftIsometryEquiv_unique` characterizes the extension by this
value. The theorem `zHat.range_liftIsometryEquiv` identifies its image with the closure
of the integer powers in the pointwise topology.

## References

* Peter Scholze, *Étale cohomology of diamonds*, Lemma 21.17 and its proof, p. 127.
-/

public section

open Filter Topology Additive

universe u

namespace TauCeti.zHat

variable {X : Type*} [MetricSpace X] [IsUltrametricDist X] (g : X ≃ᵢ X)
  (hg : ∀ x : X, Tendsto (fun n : ℕ ↦ (g ^ n.factorial) x) atTop (𝓝 x))

include hg in
private theorem dist_zpow_lt_of_dvd (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ+, ∀ a b : ℤ, (n.val : ℤ) ∣ b - a → dist ((g ^ a) x) ((g ^ b) x) < ε := by
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp (hg x) ε hε).exists
  refine ⟨⟨k.factorial, Nat.factorial_pos k⟩, ?_⟩
  intro a b hab
  obtain ⟨j, hj⟩ := hab
  have he : (g ^ a) ((g ^ (b - a)) x) = (g ^ b) x := by
    rw [← IsometryEquiv.mul_apply, ← zpow_add, add_sub_cancel]
  rw [← he, (g ^ a).dist_eq, hj, zpow_mul, zpow_natCast]
  rw [dist_comm]
  exact ((g ^ k.factorial).dist_zpow_apply_le j x).trans_lt hk

include hg in
private theorem uniformContinuous_zpow_apply (x : X) :
    letI : UniformSpace zHat.{u} := IsTopologicalGroup.rightUniformSpace _
    letI : UniformSpace ℤ := UniformSpace.comap (fun n : ℤ ↦ (gen : zHat.{u}) ^ n) inferInstance
    UniformContinuous (fun n : ℤ ↦ (g ^ n) x) := by
  apply Metric.uniformity_basis_dist.tendsto_right_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := dist_zpow_lt_of_dvd g hg x hε
  rw [uniformity_comap, uniformity_eq_comap_nhds_one', comap_comap, eventually_comap]
  have hc := (continuous_toZMod n).comp (continuous_ofMul (X := zHat.{u}))
  filter_upwards [hc.continuousAt (x := 1) (isOpen_discrete {0} |>.mem_nhds (by simp))]
    with u hu p hp
  apply hn
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [← hp] at hu
  obtain ⟨a, b⟩ := p
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, Prod.map_apply] at hu
  rw [← zpow_sub, ← toMul_intCast, ofMul_toMul, map_intCast] at hu
  exact hu

private noncomputable def orbit (x : X) : zHat.{u} → X :=
  letI : UniformSpace zHat.{u} := IsTopologicalGroup.rightUniformSpace _
  letI : UniformSpace ℤ := UniformSpace.comap (fun n : ℤ ↦ (gen : zHat.{u}) ^ n) inferInstance
  letI : TopologicalSpace ℤ := (inferInstance : UniformSpace ℤ).toTopologicalSpace
  let hi : IsUniformInducing (fun n : ℤ ↦ (gen : zHat.{u}) ^ n) := ⟨(uniformity_comap _).symm⟩
  let di := hi.isDenseInducing denseRange_zpow_gen
  di.extend (fun n : ℤ ↦ (g ^ n) x)

variable [CompleteSpace X]

include hg in
private theorem continuous_orbit (x : X) : Continuous (orbit.{u} g x) := by
  let _ : UniformSpace zHat.{u} := IsTopologicalGroup.rightUniformSpace _
  let _ : UniformSpace ℤ := UniformSpace.comap (fun n : ℤ ↦ (gen : zHat.{u}) ^ n) inferInstance
  let _ : TopologicalSpace ℤ := (inferInstance : UniformSpace ℤ).toTopologicalSpace
  have hi : IsUniformInducing (fun n : ℤ ↦ (gen : zHat.{u}) ^ n) := ⟨(uniformity_comap _).symm⟩
  exact (uniformContinuous_uniformly_extend hi denseRange_zpow_gen
    (uniformContinuous_zpow_apply g hg x)).continuous

omit [CompleteSpace X] in
include hg in
private theorem orbit_zpow (x : X) (n : ℤ) : orbit.{u} g x (gen ^ n) = (g ^ n) x := by
  let _ : UniformSpace zHat.{u} := IsTopologicalGroup.rightUniformSpace _
  let _ : UniformSpace ℤ := UniformSpace.comap (fun n : ℤ ↦ (gen : zHat.{u}) ^ n) inferInstance
  let _ : TopologicalSpace ℤ := (inferInstance : UniformSpace ℤ).toTopologicalSpace
  have hi : IsUniformInducing (fun n : ℤ ↦ (gen : zHat.{u}) ^ n) := ⟨(uniformity_comap _).symm⟩
  exact uniformly_extend_of_ind hi denseRange_zpow_gen (uniformContinuous_zpow_apply g hg x) n

include hg in
private theorem orbit_isometry (a : zHat.{u}) : Isometry (fun x ↦ orbit g x a) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  exact denseRange_zpow_gen.induction_on a
    (isClosed_eq ((continuous_orbit g hg x).dist (continuous_orbit g hg y)) continuous_const)
    (fun n ↦ by simp only [orbit_zpow g hg, IsometryEquiv.dist_eq])

include hg in
private theorem orbit_mul (a b : zHat.{u}) (x : X) :
    orbit g x (a * b) = orbit g (orbit g x b) a := by
  refine denseRange_zpow_gen.induction_on a (isClosed_eq
    ((continuous_orbit g hg x).comp (continuous_id.mul continuous_const))
    (continuous_orbit g hg _)) ?_
  intro n
  rw [orbit_zpow g hg]
  refine denseRange_zpow_gen.induction_on b (isClosed_eq
    ((continuous_orbit g hg x).comp (continuous_const.mul continuous_id))
    ((g ^ n).continuous.comp (continuous_orbit g hg x))) ?_
  intro m
  rw [← zpow_add, orbit_zpow g hg, orbit_zpow g hg, zpow_add, IsometryEquiv.mul_apply]

omit [CompleteSpace X] in
include hg in
private theorem orbit_one (x : X) : orbit.{u} g x 1 = x := by
  simpa using orbit_zpow.{u} g hg x 0

/-- For an isometry of a complete ultrametric space with factorial powers tending pointwise
to the identity, the continuous homomorphism from the profinite integers extending its powers. -/
noncomputable def liftIsometryEquiv : zHat.{u} →ₜ* (X ≃ᵢ X) where
  toFun a :=
    { toFun := fun x ↦ orbit g x a
      invFun := fun x ↦ orbit g x a⁻¹
      left_inv := fun x ↦
        (orbit_mul g hg a⁻¹ a x).symm.trans (by rw [inv_mul_cancel, orbit_one g hg])
      right_inv := fun x ↦
        (orbit_mul g hg a a⁻¹ x).symm.trans (by rw [mul_inv_cancel, orbit_one g hg])
      isometry_toFun := orbit_isometry g hg a }
  map_one' := IsometryEquiv.ext (orbit_one g hg)
  map_mul' a b := IsometryEquiv.ext (orbit_mul g hg a b)
  continuous_toFun := IsometryEquiv.continuous_iff.mpr (continuous_orbit g hg)

/-- For an isometric equivalence of a complete ultrametric space with factorial powers tending
pointwise to the identity, the extension sends the generator to the given equivalence. -/
@[simp] theorem liftIsometryEquiv_gen : liftIsometryEquiv.{u} g hg gen = g := by
  ext x
  have h := orbit_zpow.{u} g hg x 1
  rw [zpow_one, zpow_one] at h
  exact h

/-- A continuous homomorphism that sends the generator to `g` agrees with the extension. -/
theorem liftIsometryEquiv_unique (φ : zHat.{u} →ₜ* (X ≃ᵢ X)) (hφ : φ gen = g) :
    φ = liftIsometryEquiv g hg :=
  hom_ext (by rw [hφ, liftIsometryEquiv_gen])

/-- For an isometric equivalence of a complete ultrametric space with factorial powers tending
pointwise to the identity, the range of the extension is the pointwise closure of the powers. -/
theorem range_liftIsometryEquiv :
    Set.range (liftIsometryEquiv.{u} g hg) = closure (Set.range (fun n : ℤ ↦ g ^ n)) := by
  have hc := (liftIsometryEquiv.{u} g hg).continuous
  have he : (liftIsometryEquiv.{u} g hg) ∘ (fun n : ℤ ↦ gen ^ n) = fun n : ℤ ↦ g ^ n := by
    funext n
    simp only [Function.comp_apply, map_zpow, liftIsometryEquiv_gen]
  rw [← he]
  exact (denseRange_zpow_gen.closure_range_comp hc).symm

end TauCeti.zHat
