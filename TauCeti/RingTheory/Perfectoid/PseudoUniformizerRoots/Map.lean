/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Gauge
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Strict inclusions and spectral gauges

For uniform Tate rings with compatible systems of roots, a homomorphism matching the
pseudouniformisers induces the topology on its source exactly when it preserves the normalized
spectral gauges. In particular this detects strict inclusions when the source is Hausdorff.
The criterion applies on both sides of tilting.

See K. S. Kedlaya, *Sheaves, stacks, and shtukas*, Arizona Winter School 2017, §2.8.
-/

public section

open TauCeti.Huber Topology Filter

namespace TauCeti.Perfectoid.PseudoUniformizerRoots

variable {p : ℕ} {A B : Type*}
  [CommRing A] [TopologicalSpace A] [CommRing B] [TopologicalSpace B]

section Transport

variable [NonarchimedeanRing A] [NonarchimedeanRing B] (ϖ : PseudoUniformizerRoots p A)

/-- The images of the roots under a continuous homomorphism form a compatible
system in the target, including the divisibility condition in its power-bounded subring. -/
theorem exists_map (f : A →+* B) (hf : Continuous f) :
    ∃ ψ : PseudoUniformizerRoots p B, ∀ n, f (ϖ.root n) = ψ.root n := by
  let g := f.restrict (powerBoundedSubring A) (powerBoundedSubring B) fun _ ha ↦
    mem_powerBoundedSubring.mpr ((mem_powerBoundedSubring.mp ha).map_of_isPseudoUniformizer
      ϖ.isPseudoUniformizer_root_zero hf.continuousAt)
  refine ⟨ofPowerBounded (Perfection.mapMonoidHom p g.toMonoidHom ϖ.rootsPB) ?_ ?_, ?_⟩
  · simpa only [Perfection.coeffMonoidHom_mapMonoidHom, coeffMonoidHom_rootsPB,
      RingHom.coe_toMonoidHom, g, RingHom.coe_restrict_apply, coe_rootPB] using
      ϖ.isPseudoUniformizer_root_zero.map hf
  · simpa only [Perfection.coeffMonoidHom_mapMonoidHom, coeffMonoidHom_rootsPB,
      RingHom.coe_toMonoidHom, map_pow, map_natCast] using map_dvd g (ϖ.rootPB_pow_dvd 0)
  · intro n
    simp [Perfection.coeffMonoidHom_mapMonoidHom, g]

end Transport

variable [IsTopologicalRing A] [IsHuberRing A] [IsUniform A]
  [IsTopologicalRing B] [IsHuberRing B] [IsUniform B]
  (ϖ : PseudoUniformizerRoots p A) (ψ : PseudoUniformizerRoots p B)

/-- A continuous homomorphism matching the pseudouniformisers is contractive for the
two spectral gauges. The higher roots need not match. -/
theorem gauge_map_le (f : A →+* B) (hf : Continuous f) (h : f (ϖ.root 0) = ψ.root 0) (x : A) :
    ψ.gauge (f x) ≤ ϖ.gauge x := by
  rw [gauge_eq_spectralSeminorm, gauge_eq_spectralSeminorm]
  refine spectralSeminorm_map_le _ _ f ?_ (by simpa using h) (by simp) x
  simp only [normDatum_ringOfDefinition, mem_powerBoundedSubring]
  exact fun _ ha ↦ ha.map_of_isPseudoUniformizer ϖ.isPseudoUniformizer_root_zero hf.continuousAt

/-- Testing topological nilpotence after multiplication by successively smaller
positive powers of the parameter detects the closed unit ball. -/
theorem gauge_le_one_iff_forall_isTopologicallyNilpotent (hp : 1 < p) (x : A) :
    ϖ.gauge x ≤ 1 ↔ ∀ n, IsTopologicallyNilpotent (ϖ.root n * x) := by
  refine ⟨fun hx n ↦ ?_, fun hx ↦ ?_⟩
  · rw [mul_comm]
    exact (mem_powerBoundedSubring.mp (ϖ.gauge_le_one_iff.mp hx)).isTopologicallyNilpotent_mul
      (ϖ.isPseudoUniformizer_root n).isTopologicallyNilpotent
  · let : NeZero p := ⟨by omega⟩
    have hlim := (tendsto_const_rpow_div_pow_atTop (b := 2) (by norm_num)
      (by exact_mod_cast hp : (1 : ℝ) < p) (-1)).mul_const (ϖ.gauge x)
    rw [one_mul] at hlim
    apply le_of_tendsto' hlim
    intro n
    simpa only [gauge_root_mul, neg_div] using (ϖ.gauge_lt_one_iff.mpr (hx n)).le

/-- **The spectral gauge criterion for inducing the topology.** Only the zeroth roots
need to match. The isometric direction also supplies continuity. -/
theorem isInducing_iff_gauge_eq (hp : 1 < p) (f : A →+* B)
    (h₀ : f (ϖ.root 0) = ψ.root 0) :
    IsInducing f ↔ ∀ x, ψ.gauge (f x) = ϖ.gauge x := by
  constructor
  · intro hf x
    -- Compute the target gauge using the actual images of the source roots.
    obtain ⟨φ, h⟩ := ϖ.exists_map f hf.continuous
    have hd : ψ.normDatum = φ.normDatum := by
      apply TateNormDatum.ext
      · simp
      · exact Units.ext (by simpa using h₀.symm.trans (h 0))
      · simp
    rw [ψ.gauge_eq_spectralSeminorm, hd, ← φ.gauge_eq_spectralSeminorm]
    have hball (a : A) : f a ∈ powerBoundedSubring B ↔ a ∈ powerBoundedSubring A := by
      rw [← φ.gauge_le_one_iff, ← ϖ.gauge_le_one_iff,
        gauge_le_one_iff_forall_isTopologicallyNilpotent _ hp,
        gauge_le_one_iff_forall_isTopologicallyNilpotent _ hp]
      simp only [IsTopologicallyNilpotent, hf.tendsto_nhds_iff (y := (0 : A)),
        Function.comp_def, map_pow, map_mul, h, map_zero]
    have hpow (m : ℤ) (n : ℕ) : f (ϖ.zpow m n : A) = (φ.zpow m n : B) := by
      have hu : Units.map f.toMonoidHom (ϖ.unitRoot n) = φ.unitRoot n :=
        Units.ext (by simpa using h n)
      rw [zpow_def, zpow_def, ← hu, ← map_zpow, Units.coe_map, RingHom.coe_toMonoidHom]
    let : NeZero p := ⟨by omega⟩
    rw [gauge_eq_sInf _ hp, gauge_eq_sInf _ hp]
    simp only [← hpow, ← map_mul, hball]
  · intro he
    rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
    apply ϖ.gauge_hasBasis_nhds_zero.eq_of_same_basis
    simpa only [Set.preimage_ofPred_eq, he] using ψ.gauge_hasBasis_nhds_zero.comap f

end TauCeti.Perfectoid.PseudoUniformizerRoots
