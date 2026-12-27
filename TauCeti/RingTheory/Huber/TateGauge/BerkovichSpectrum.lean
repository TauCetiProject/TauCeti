/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TateGauge.NormDatum
import TauCeti.RingTheory.Huber.TateGauge.MulRingSeminorm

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

* `TauCeti.Huber.BerkovichSpectrum.continuous_iff`: a map into the spectrum is continuous exactly
  when each of its evaluations is.
* `TauCeti.Huber.BerkovichSpectrum.apply_le_tateNorm`: at the pseudouniformiser of a norm datum of
  radius `1 / 2`, each point of the spectrum is bounded by the norm of the datum.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Definition 13.7.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Remark 2.4.4.
-/

public section

open Topology

namespace TauCeti.Huber

/-- The *normalised Berkovich spectrum* of a topological ring `A` at `ϖ`: the continuous
nonarchimedean multiplicative seminorms `α` on `A` with `α ϖ = 1 / 2`. -/
structure BerkovichSpectrum (A : Type*) [Ring A] [TopologicalSpace A] (ϖ : A)
    extends MulRingSeminorm A where
  /-- A point of the Berkovich spectrum is a continuous function. -/
  continuous_toFun : Continuous toFun
  /-- A point of the Berkovich spectrum is nonarchimedean. -/
  isNonarchimedean_toFun : IsNonarchimedean toFun
  /-- A point of the Berkovich spectrum takes the value `1 / 2` at `ϖ`. -/
  toFun_eq_one_half : toFun ϖ = 1 / 2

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

instance : NonarchimedeanHomClass (BerkovichSpectrum A ϖ) A ℝ where
  map_add_le_max α := α.isNonarchimedean_toFun

@[simp]
theorem coe_toMulRingSeminorm (α : BerkovichSpectrum A ϖ) : ⇑α.toMulRingSeminorm = α :=
  (rfl)

@[simp]
theorem coe_mk (p : MulRingSeminorm A) (hc : Continuous p) (hn : IsNonarchimedean p)
    (h : p ϖ = 1 / 2) : ⇑(⟨p, hc, hn, h⟩ : BerkovichSpectrum A ϖ) = ⇑p :=
  (rfl)

@[ext]
theorem ext {α β : BerkovichSpectrum A ϖ} (h : ∀ a, α a = β a) : α = β :=
  DFunLike.ext α β h

theorem toMulRingSeminorm_injective :
    Function.Injective (toMulRingSeminorm : BerkovichSpectrum A ϖ → MulRingSeminorm A) :=
  fun α β h ↦ ext fun a ↦ by simp [← coe_toMulRingSeminorm, h]

/-- A point of the Berkovich spectrum is a continuous function on the ring. -/
@[fun_prop]
protected theorem continuous (α : BerkovichSpectrum A ϖ) : Continuous α :=
  α.continuous_toFun

/-- A point of the Berkovich spectrum is nonarchimedean. -/
protected theorem isNonarchimedean (α : BerkovichSpectrum A ϖ) : IsNonarchimedean α :=
  α.isNonarchimedean_toFun

/-- A point of the Berkovich spectrum at `ϖ` takes the value `1 / 2` at `ϖ`. -/
@[simp]
theorem apply_eq_one_half (α : BerkovichSpectrum A ϖ) : α ϖ = 1 / 2 :=
  α.toFun_eq_one_half

/-- The topology of pointwise convergence on the Berkovich spectrum. -/
instance : TopologicalSpace (BerkovichSpectrum A ϖ) :=
  .induced (fun α : BerkovichSpectrum A ϖ ↦ (α : A → ℝ)) inferInstance

/-- Evaluation embeds the Berkovich spectrum into the product space `A → ℝ`. -/
theorem isEmbedding_coe : IsEmbedding (fun α : BerkovichSpectrum A ϖ ↦ (α : A → ℝ)) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

/-- A map into the Berkovich spectrum is continuous exactly when each of its evaluations is. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → BerkovichSpectrum A ϖ} :
    Continuous f ↔ ∀ a, Continuous fun z ↦ f z a := by
  rw [isEmbedding_coe.isInducing.continuous_iff, continuous_pi_iff]
  simp only [Function.comp_apply]

/-- Evaluation at a ring element is continuous on the Berkovich spectrum. -/
@[fun_prop]
theorem continuous_eval (a : A) : Continuous fun α : BerkovichSpectrum A ϖ ↦ α a :=
  (continuous_apply a).comp isEmbedding_coe.continuous

instance : T2Space (BerkovichSpectrum A ϖ) :=
  isEmbedding_coe.t2Space

/-- If `ϖ` is the pseudouniformiser of a norm datum of radius `1 / 2`, a point of the Berkovich
spectrum at `ϖ` is bounded by the norm of the datum. -/
theorem apply_le_tateNorm {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    {ϖ : A} (d : TateNormDatum A) (hϖ : (d.pseudoUniformizer : A) = ϖ) (hd : d.radius = 1 / 2)
    (α : BerkovichSpectrum A ϖ) (x : A) : α x ≤ tateNorm d x :=
  le_tateNorm d α.continuous (by rw [hϖ, apply_eq_one_half, hd]) x

end BerkovichSpectrum

end TauCeti.Huber
