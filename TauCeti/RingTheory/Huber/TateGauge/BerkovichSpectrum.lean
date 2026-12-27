/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TateGauge.NormDatum
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm
import TauCeti.RingTheory.Huber.PowerBounded

/-!
# The normalised Berkovich spectrum of a topological ring

For an element `ϖ` of a topological ring `A`, the normalised Berkovich spectrum consists of the
continuous nonarchimedean multiplicative seminorms `α` on `A` with `α ϖ = 1 / 2`, with the topology
of pointwise convergence. It is meant for a Tate ring with a pseudouniformiser `ϖ`; the definition
itself asks nothing of `A` or `ϖ`.

This differs from `TauCeti.Spectrum` of a seminormed ring, whose points are bounded by a fixed norm:
here the seminorms are only asked to be continuous. For a norm datum of a Tate ring whose radius is
the value of the seminorm at the pseudouniformiser, continuity forces the bound by the Tate norm.

## Main definitions

* `TauCeti.Huber.BerkovichSpectrum A ϖ`: the normalised Berkovich spectrum.

## Main results

* `TauCeti.Huber.apply_le_one_of_isPowerBounded`: a continuous multiplicative seminorm on a ring
  with a topologically nilpotent unit is at most one on power-bounded elements.
* `TauCeti.Huber.le_tateNorm`: a continuous multiplicative seminorm taking the radius of a norm
  datum on its pseudouniformiser is bounded by the norm of the datum.
* `TauCeti.Huber.BerkovichSpectrum.apply_le_tateNorm`: the same for the points of the spectrum of
  radius `1 / 2`.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Definition 13.7.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Remark 2.4.4.
-/

public section

open Filter Topology

namespace TauCeti.Huber

section Seminorm

variable {A : Type*} [Ring A] [TopologicalSpace A]

/-- A continuous multiplicative seminorm on a ring with a topologically nilpotent unit is at most
one on every power-bounded element. -/
theorem apply_le_one_of_isPowerBounded {p : MulRingSeminorm A} (hp : Continuous p) {ϖ : Aˣ}
    (hϖ : IsTopologicallyNilpotent (ϖ : A)) {a : A} (ha : IsPowerBounded a) : p a ≤ 1 := by
  have hU : {x | p x < 1} ∈ 𝓝 (0 : A) :=
    (isOpen_lt hp continuous_const).mem_nhds (by simp)
  obtain ⟨V, hV, hVU⟩ := isBounded_iff.1 (isPowerBounded_iff.1 ha) _ hU
  obtain ⟨m, hm⟩ := (hϖ.eventually_mem hV).exists
  have h0 : p ϖ * p ↑ϖ⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hpos : 0 < p ((ϖ : A) ^ m) := by
    rw [map_pow p]
    exact pow_pos ((apply_nonneg p _).lt_of_ne' (left_ne_zero_of_mul_eq_one h0)) m
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p ((ϖ : A) ^ m))⁻¹ h
  have hlt : p ((ϖ : A) ^ m * a ^ n) < 1 := hVU (Set.mul_mem_mul hm ⟨n, rfl⟩)
  rw [map_mul, map_pow p a] at hlt
  rw [inv_lt_iff_one_lt_mul₀' hpos] at hn
  exact hn.not_gt hlt

end Seminorm

section TateNorm

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- A continuous multiplicative seminorm whose value at the pseudouniformiser of a norm datum is
the radius of the datum is bounded by the norm of the datum. -/
theorem le_tateNorm (d : TateNormDatum A) {p : MulRingSeminorm A} (hp : Continuous p)
    (hϖ : p d.pseudoUniformizer = d.radius) (x : A) : p x ≤ tateNorm d x := by
  refine le_of_forall_gt fun t ht ↦ ?_
  obtain ⟨n, hn, hnt⟩ := (tateNorm_lt_iff d).1 ht
  have hu : p ((d.pseudoUniformizer ^ n : Aˣ) : A) = d.radius ^ n := by
    let q : A →* ℝ := { toFun := p, map_one' := map_one p, map_mul' := map_mul p }
    have h := congrArg Units.val (map_zpow (Units.map q) d.pseudoUniformizer n)
    rw [Units.val_zpow_eq_zpow_val] at h
    exact h.trans (congrArg (· ^ n) hϖ)
  have h1 : p (((d.pseudoUniformizer ^ (-n) : Aˣ) : A) * x) ≤ 1 :=
    apply_le_one_of_isPowerBounded hp d.isTopologicallyNilpotent_pseudoUniformizer
      (d.isBounded_ringOfDefinition.isPowerBounded_of_mem hn)
  refine lt_of_le_of_lt ?_ hnt
  calc p x = p ((d.pseudoUniformizer ^ n : Aˣ) : A) *
        p (((d.pseudoUniformizer ^ (-n) : Aˣ) : A) * x) := by
        rw [← map_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          Units.val_one, one_mul]
    _ ≤ d.radius ^ n := by
        rw [hu]
        exact mul_le_of_le_one_right (zpow_nonneg d.radius_pos.le n) h1

end TateNorm

/-- The *normalised Berkovich spectrum* of a topological ring `A` at `ϖ`: the continuous
nonarchimedean multiplicative seminorms `α` on `A` with `α ϖ = 1 / 2`. -/
structure BerkovichSpectrum (A : Type*) [Ring A] [TopologicalSpace A] (ϖ : A)
    extends MulRingSeminorm A where
  /-- A point of the Berkovich spectrum is a continuous function. -/
  continuous_toFun : Continuous toFun
  /-- A point of the Berkovich spectrum is nonarchimedean. -/
  isNonarchimedean_toFun : IsNonarchimedean toFun
  /-- A point of the Berkovich spectrum takes the value `1 / 2` at `ϖ`. -/
  toFun_normalized : toFun ϖ = 1 / 2

namespace BerkovichSpectrum

variable {A : Type*} [Ring A] [TopologicalSpace A] {ϖ : A}

instance : FunLike (BerkovichSpectrum A ϖ) A ℝ where
  coe α := α.toMulRingSeminorm
  coe_injective α β h := by
    cases α
    cases β
    congr
    exact DFunLike.coe_injective h

instance : MulRingSeminormClass (BerkovichSpectrum A ϖ) A ℝ where
  map_zero α := map_zero α.toMulRingSeminorm
  map_add_le_add α := map_add_le_add α.toMulRingSeminorm
  map_neg_eq_map α := map_neg_eq_map α.toMulRingSeminorm
  map_one α := map_one α.toMulRingSeminorm
  map_mul α := map_mul α.toMulRingSeminorm

@[simp]
theorem coe_toMulRingSeminorm (α : BerkovichSpectrum A ϖ) : ⇑α.toMulRingSeminorm = α :=
  (rfl)

@[ext]
theorem ext {α β : BerkovichSpectrum A ϖ} (h : ∀ a, α a = β a) : α = β :=
  DFunLike.ext α β h

/-- A point of the Berkovich spectrum is a continuous function on the ring. -/
@[fun_prop]
protected theorem continuous (α : BerkovichSpectrum A ϖ) : Continuous α :=
  α.continuous_toFun

/-- A point of the Berkovich spectrum is nonarchimedean. -/
protected theorem isNonarchimedean (α : BerkovichSpectrum A ϖ) : IsNonarchimedean α :=
  α.isNonarchimedean_toFun

/-- A point of the Berkovich spectrum at `ϖ` takes the value `1 / 2` at `ϖ`. -/
@[simp]
theorem apply_normalized (α : BerkovichSpectrum A ϖ) : α ϖ = 1 / 2 :=
  α.toFun_normalized

/-- The topology of pointwise convergence on the Berkovich spectrum. -/
instance : TopologicalSpace (BerkovichSpectrum A ϖ) :=
  .induced (fun α : BerkovichSpectrum A ϖ ↦ (α : A → ℝ)) inferInstance

/-- Evaluation embeds the Berkovich spectrum into the product space `A → ℝ`. -/
theorem isEmbedding_coe : IsEmbedding (fun α : BerkovichSpectrum A ϖ ↦ (α : A → ℝ)) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

/-- Evaluation at a ring element is continuous on the Berkovich spectrum. -/
@[fun_prop]
theorem continuous_eval (a : A) : Continuous fun α : BerkovichSpectrum A ϖ ↦ α a :=
  (continuous_apply a).comp isEmbedding_coe.continuous

instance : T2Space (BerkovichSpectrum A ϖ) :=
  isEmbedding_coe.t2Space

/-- A point of the Berkovich spectrum at the pseudouniformiser of a norm datum of radius `1 / 2`
is bounded by the norm of the datum. -/
theorem apply_le_tateNorm {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (d : TateNormDatum A) (hd : d.radius = 1 / 2)
    (α : BerkovichSpectrum A (d.pseudoUniformizer : A)) (x : A) : α x ≤ tateNorm d x :=
  le_tateNorm d (p := α.toMulRingSeminorm) α.continuous (by simp [hd]) x

end BerkovichSpectrum

end TauCeti.Huber
