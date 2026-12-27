/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Coarse.Close
public import TauCeti.Topology.MetricSpace.Length.Ray
import Mathlib.Topology.MetricSpace.Closeds

/-!
# Asymptotic geodesic rays and the visual boundary

A *geodesic ray* in a space `X` with a pseudo-extended-metric is an isometry `ρ : ℝ≥0 → X`; in a
pseudometric space, the rays with a given origin form the set `TauCeti.basedMinimizingRays`. Two
geodesic rays are *asymptotic* if their images are at finite Hausdorff distance, and the *visual
boundary* of `X` is the set of geodesic rays up to asymptoty. It is defined without curvature,
completeness or properness hypotheses, and distances in `X` may be infinite. It is a set here: it
carries no topology.

Finite Hausdorff distance is a condition on the images of the rays. In a pseudometric space it is
equivalent to a bound on `dist (ρ t) (σ t)` that is uniform in the time `t`, because a point `σ s`
close to `ρ t` has `s` close to `t`.

The extended distance `Metric.hausdorffEDist` is needed in the definition. The real-valued
`Metric.hausdorffDist` takes the value `0` when the extended distance is infinite.

## Main definitions

* `Metric.AsymptoticRays ρ σ`: the images of `ρ` and `σ` are at finite Hausdorff distance.
* `Metric.VisualBoundary X`: the visual boundary, and `Metric.VisualBoundary.mk` the class of a
  geodesic ray.
* `Metric.VisualBoundary.map`: the map of visual boundaries induced by an isometry. In particular
  an isometric action on `X` induces an action on its visual boundary.

## Main results

* `Isometry.edist_apply_le_two_mul_hausdorffEDist_add`: two geodesic rays whose images are at
  Hausdorff distance `D` are at distance at most `2 * D + d(ρ 0, σ 0)` at every time.
* `Metric.asymptoticRays_iff_coarselyClose`: two geodesic rays of a pseudometric space are
  asymptotic if and only if their distance is bounded uniformly in time.
* `Metric.VisualBoundary.map_injective`: isometries induce injective maps of visual boundaries.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, Definition 3.78 and §3.11.3.

The quotient `Metric.VisualBoundary`, its induced maps and its actions are modelled on the formal
development of `Metric.GromovBoundary` in
`TauCeti/Topology/MetricSpace/Hyperbolic/Boundary/Basic.lean` and
`TauCeti/Topology/MetricSpace/Hyperbolic/Boundary/Isometry.lean`.
-/

public section

open Metric Set TauCeti
open scoped ENNReal NNReal

variable {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
  [PseudoEMetricSpace Z] {ρ σ τ : ℝ≥0 → X} {f : X → Y} {g : Y → Z}

/-- If the images of two geodesic rays are at Hausdorff distance `D`, then the rays are at distance
at most `2 * D + d(ρ 0, σ 0)` at every time. -/
theorem Isometry.edist_apply_le_two_mul_hausdorffEDist_add (hρ : Isometry ρ) (hσ : Isometry σ)
    (t : ℝ≥0) : edist (ρ t) (σ t) ≤
      2 * hausdorffEDist (range ρ) (range σ) + edist (ρ 0) (σ 0) := by
  calc edist (ρ t) (σ t)
    _ ≤ ⨅ s, (2 * edist (ρ t) (σ s) + edist (ρ 0) (σ 0)) :=
      le_iInf fun s ↦ hρ.edist_apply_le_two_mul_edist_add hσ s t
    _ = 2 * infEDist (ρ t) (range σ) + edist (ρ 0) (σ 0) := by
      rw [infEDist, iInf_range, ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top,
        ENNReal.iInf_add]
    _ ≤ _ := by gcongr; exact infEDist_le_hausdorffEDist_of_mem (mem_range_self t)

namespace Metric

/-! ### Asymptotic rays -/

/-- Two rays `ρ` and `σ` are *asymptotic* if their images are at finite Hausdorff distance. For
geodesic rays of a pseudometric space this means that `dist (ρ t) (σ t)` is bounded uniformly in
`t`, by `Metric.asymptoticRays_iff_coarselyClose`. -/
def AsymptoticRays (ρ σ : ℝ≥0 → X) : Prop := hausdorffEDist (range ρ) (range σ) ≠ ∞

/-- Two rays are asymptotic if and only if their images are at finite Hausdorff distance. -/
theorem asymptoticRays_def : AsymptoticRays ρ σ ↔ hausdorffEDist (range ρ) (range σ) ≠ ∞ := .rfl

/-- Being asymptotic is an equivalence relation: it is the pullback along `Set.range` of the
relation of being at finite distance for the Hausdorff extended distance on `Set X`. -/
theorem asymptoticRays_equivalence : Equivalence (AsymptoticRays (X := X)) := by
  let _ : PseudoEMetricSpace (Set X) := .hausdorff
  -- By definition, `edistLtTopSetoid` relates two sets if their extended distance is `< ∞`, and
  -- this distance is `hausdorffEDist`; Mathlib has no lemma for either.
  have h : AsymptoticRays (X := X) = edistLtTopSetoid.comap range :=
    funext₂ fun _ _ ↦ propext (asymptoticRays_def.trans lt_top_iff_ne_top.symm)
  exact h ▸ (edistLtTopSetoid.comap range).iseqv

/-- Every ray is asymptotic to itself. -/
@[simp]
theorem AsymptoticRays.refl (ρ : ℝ≥0 → X) : AsymptoticRays ρ ρ := asymptoticRays_equivalence.refl ρ

/-- Being asymptotic is symmetric. -/
theorem AsymptoticRays.symm (h : AsymptoticRays ρ σ) : AsymptoticRays σ ρ :=
  asymptoticRays_equivalence.symm h

/-- Being asymptotic is symmetric. -/
theorem asymptoticRays_comm : AsymptoticRays ρ σ ↔ AsymptoticRays σ ρ := ⟨.symm, .symm⟩

/-- Being asymptotic is transitive. -/
theorem AsymptoticRays.trans (h : AsymptoticRays ρ σ) (h' : AsymptoticRays σ τ) :
    AsymptoticRays ρ τ :=
  asymptoticRays_equivalence.trans h h'

/-- An isometric embedding preserves and reflects asymptoty of rays. -/
theorem _root_.Isometry.asymptoticRays_comp_iff (hf : Isometry f) :
    AsymptoticRays (f ∘ ρ) (f ∘ σ) ↔ AsymptoticRays ρ σ := by
  rw [asymptoticRays_def, range_comp, range_comp, hausdorffEDist_image hf, asymptoticRays_def]

/-- Rays at uniformly bounded distance are asymptotic. -/
theorem CoarselyClose.asymptoticRays {X : Type*} [PseudoMetricSpace X] {ρ σ : ℝ≥0 → X}
    (h : CoarselyClose ρ σ) : AsymptoticRays ρ σ :=
  let ⟨_, hC⟩ := coarselyClose_iff.1 h
  asymptoticRays_def.2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hC.hausdorffEDist_range_le)

/-- Two geodesic rays of a pseudometric space are asymptotic if and only if the distance between
them is bounded uniformly in time. -/
theorem asymptoticRays_iff_coarselyClose {X : Type*} [PseudoMetricSpace X] {ρ σ : ℝ≥0 → X}
    (hρ : Isometry ρ) (hσ : Isometry σ) :
    AsymptoticRays ρ σ ↔ CoarselyClose ρ σ := by
  refine ⟨fun h ↦ ?_, CoarselyClose.asymptoticRays⟩
  have hfin : 2 * hausdorffEDist (range ρ) (range σ) + edist (ρ 0) (σ 0) ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top (asymptoticRays_def.1 h),
      edist_ne_top _ _⟩
  exact coarselyClose_iff.2 ⟨(2 * hausdorffEDist (range ρ) (range σ) + edist (ρ 0) (σ 0)).toReal,
    closeWith_iff.2 fun t ↦ (dist_edist _ _).trans_le
      (ENNReal.toReal_mono hfin (hρ.edist_apply_le_two_mul_hausdorffEDist_add hσ t))⟩

/-- A geodesic ray is asymptotic to each of its final parts. -/
theorem _root_.Isometry.asymptoticRays_comp_add_const (hρ : Isometry ρ) (a : ℝ≥0) :
    AsymptoticRays (fun t ↦ ρ (t + a)) ρ :=
  (hρ.asymptoticRays_comp_iff (ρ := (· + a)) (σ := id)).2 <| CoarselyClose.asymptoticRays <|
    coarselyClose_iff.2 ⟨a, closeWith_iff.2 fun t ↦ by simp [NNReal.dist_eq]⟩

/-! ### The visual boundary -/

/-- Asymptoty is an equivalence relation on the geodesic rays of a space. -/
def asymptoticSetoid (X : Type*) [PseudoEMetricSpace X] : Setoid {ρ : ℝ≥0 → X // Isometry ρ} :=
  .comap Subtype.val ⟨AsymptoticRays, asymptoticRays_equivalence⟩

/-- Two geodesic rays are related by `Metric.asymptoticSetoid` if and only if they are
asymptotic. -/
@[simp]
theorem asymptoticSetoid_iff {ρ σ : {ρ : ℝ≥0 → X // Isometry ρ}} :
    asymptoticSetoid X ρ σ ↔ AsymptoticRays ρ.val σ.val :=
  .rfl

/-- The *visual boundary* of `X`: the geodesic rays `ℝ≥0 → X`, up to being asymptotic. -/
def VisualBoundary (X : Type*) [PseudoEMetricSpace X] : Type _ := Quotient (asymptoticSetoid X)

namespace VisualBoundary

/-- The point of the visual boundary defined by a geodesic ray. -/
def mk (ρ : ℝ≥0 → X) (hρ : Isometry ρ) : VisualBoundary X :=
  Quotient.mk (asymptoticSetoid X) ⟨ρ, hρ⟩

/-- Every point of the visual boundary is the class of a geodesic ray. -/
@[elab_as_elim, induction_eliminator, cases_eliminator]
theorem ind {P : VisualBoundary X → Prop} (mk : ∀ ρ hρ, P (mk ρ hρ)) (ξ : VisualBoundary X) :
    P ξ :=
  Quotient.ind (fun ρ ↦ mk ρ.val ρ.property) ξ

/-- Two geodesic rays define the same point of the visual boundary if and only if they are
asymptotic. -/
@[simp]
theorem mk_eq_mk_iff {hρ : Isometry ρ} {hσ : Isometry σ} :
    mk ρ hρ = mk σ hσ ↔ AsymptoticRays ρ σ :=
  Quotient.eq.trans asymptoticSetoid_iff

/-- A function on geodesic rays that takes equal values on asymptotic ones descends to the visual
boundary. -/
def lift {β : Sort*} (f : ∀ ρ : ℝ≥0 → X, Isometry ρ → β)
    (hf : ∀ ρ σ hρ hσ, AsymptoticRays ρ σ → f ρ hρ = f σ hσ) : VisualBoundary X → β :=
  Quotient.lift (fun ρ ↦ f ρ.val ρ.property) fun ρ σ ↦ hf ρ.val σ.val ρ.property σ.property

@[simp]
theorem lift_mk {β : Sort*} (f : ∀ ρ : ℝ≥0 → X, Isometry ρ → β)
    (hf : ∀ ρ σ hρ hσ, AsymptoticRays ρ σ → f ρ hρ = f σ hσ) (hρ : Isometry ρ) :
    lift f hf (mk ρ hρ) = f ρ hρ :=
  (rfl)

/-- A bounded space has empty visual boundary. -/
instance instIsEmpty {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] :
    IsEmpty (VisualBoundary X) :=
  ⟨fun ξ ↦ by cases ξ with | mk ρ hρ => exact not_isometry_nnreal ρ hρ⟩

/-! ### The induced map of visual boundaries -/

/-- The map of visual boundaries induced by an isometry, sending the class of `ρ` to the class of
`f ∘ ρ`. -/
def map (f : X → Y) (hf : Isometry f) : VisualBoundary X → VisualBoundary Y :=
  lift (fun ρ hρ ↦ mk (f ∘ ρ) (hf.comp hρ)) fun _ _ _ _ h ↦
    mk_eq_mk_iff.2 (hf.asymptoticRays_comp_iff.2 h)

@[simp]
theorem map_mk (hf : Isometry f) (hρ : Isometry ρ) :
    map f hf (mk ρ hρ) = mk (f ∘ ρ) (hf.comp hρ) :=
  lift_mk ..

@[simp]
theorem map_id (ξ : VisualBoundary X) : map id isometry_id ξ = ξ := by
  cases ξ with | mk ρ hρ => simp

@[simp]
theorem map_map (hg : Isometry g) (hf : Isometry f) (ξ : VisualBoundary X) :
    map g hg (map f hf ξ) = map (g ∘ f) (hg.comp hf) ξ := by
  cases ξ with | mk ρ hρ => simp [Function.comp_assoc]

/-- An isometry induces an injective map of visual boundaries. -/
theorem map_injective (hf : Isometry f) : Function.Injective (map f hf) := fun ξ η h ↦ by
  cases ξ with | mk ρ hρ
  cases η with | mk σ hσ
  simpa [hf.asymptoticRays_comp_iff] using h

/-! ### Isometric actions -/

/-- An isometric scalar multiplication on a space induces a scalar multiplication on its visual
boundary. -/
@[to_additive
/-- An isometric vector addition on a space induces a vector addition on its visual boundary. -/]
instance {M : Type*} [SMul M X] [IsIsometricSMul M X] : SMul M (VisualBoundary X) where
  smul m := map (m • ·) (isometry_smul X m)

@[to_additive]
theorem smul_def {M : Type*} [SMul M X] [IsIsometricSMul M X] (m : M) (ξ : VisualBoundary X) :
    m • ξ = ξ.map (m • ·) (isometry_smul X m) :=
  (rfl)

@[to_additive (attr := simp)]
theorem smul_mk {M : Type*} [SMul M X] [IsIsometricSMul M X] (m : M) (hρ : Isometry ρ) :
    m • mk ρ hρ = mk ((m • ·) ∘ ρ) ((isometry_smul X m).comp hρ) := by
  rw [smul_def, map_mk]

/-- An isometric monoid action on a space induces an action on its visual boundary. -/
@[to_additive
/-- An isometric additive monoid action on a space induces an action on its visual boundary. -/]
instance {M : Type*} [Monoid M] [MulAction M X] [IsIsometricSMul M X] :
    MulAction M (VisualBoundary X) where
  one_smul ξ := by
    cases ξ with | mk ρ hρ => simp [Function.comp_def]
  mul_smul m n ξ := by
    cases ξ with | mk ρ hρ => simp [Function.comp_def, mul_smul]

end VisualBoundary

end Metric
