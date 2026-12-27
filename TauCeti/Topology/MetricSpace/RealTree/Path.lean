/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.RealTree.Basic
import TauCeti.Topology.Arc.Basic
import TauCeti.Topology.Path.Reparametrization
import TauCeti.Topology.UnitInterval.OrderIso

/-!
# Injective paths in a real tree

In a real tree all injective paths from `a` to `b` have the same range, the segment `[[a, b]]`.
This file proves that they are the same path up to an increasing change of time, and that for
`a ≠ b` they are the reparametrizations of the isometry from `[0, d(a, b)]` that joins `a` to `b`.
Equivalently, the injective paths starting at `a` are those along which the distance to `a` is
strictly increasing.

## Main results

* `TauCeti.IsRealTree.existsUnique_orderIso_of_injective`: two injective paths from `a` to `b`
  differ by a unique increasing bijection of `[0, 1]`.
* `TauCeti.IsRealTree.injective_iff_existsUnique_orderIso`: a path from `a` to `b` is injective if
  and only if it is `t ↦ f (φ t * d(a, b))` for a unique increasing bijection `φ` of `[0, 1]`, where
  `f` is the isometry from `[0, d(a, b)]` that joins `a` to `b`.
* `TauCeti.IsRealTree.injective_iff_strictMono_dist`: a path starting at `a` is injective if and
  only if the distance to `a` is strictly increasing along it.

## References

* J.-F. Le Gall, *Random trees and applications*, Probability Surveys 2 (2005), 245–311,
  Definition 2.1.
-/

public section

open Function Set unitInterval

namespace TauCeti.IsRealTree

variable {T : Type*} [MetricSpace T] {a b : T} (hT : IsRealTree T)

include hT

/-- **The arc from `a` to `b` in a real tree has one parametrization, up to an increasing change of
time.** Two injective paths `p` and `q` from `a` to `b` satisfy `q = p ∘ φ` for a unique increasing
bijection `φ` of `[0, 1]`. -/
theorem existsUnique_orderIso_of_injective {p q : Path a b} (hp : Injective p)
    (hq : Injective q) : ∃! φ : I ≃o I, ∀ t, q t = p (φ t) :=
  Path.existsUnique_orderIso_of_range_subset hp hq <| by
    rw [hT.range_eq_treeSegment_of_injective p hp, hT.range_eq_treeSegment_of_injective q hq]

/-- **The injective paths of a real tree are the reparametrized segments.** Let `f` be the isometry
from `[0, d(a, b)]` that joins `a` to `b`, and `hf.toPath h0 h1` the path `t ↦ f (t * d(a, b))`. A
path `q` from `a` to `b` is injective if and only if it is this path composed with a unique
increasing bijection `φ` of `[0, 1]`. For `a = b` neither side holds: no path from `a` to `a` is
injective, and either `q` is constant and every `φ` is suitable, or none is. -/
theorem injective_iff_existsUnique_orderIso {f : Icc (0 : ℝ) (dist a b) → T} (hf : Isometry f)
    (h0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (h1 : f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) (q : Path a b) :
    Injective q ↔ ∃! φ : I ≃o I, ∀ t, q t = hf.toPath h0 h1 (φ t) := by
  have hp := hf.injective_toPath_iff h0 h1
  refine ⟨fun hq ↦ hT.existsUnique_orderIso_of_injective (hp.2 (isArcBetween_range hq).ne) hq,
    fun ⟨φ, hφ, hu⟩ ↦ ?_⟩
  rcases eq_or_ne a b with rfl | hab
  · -- `[0, d(a, a)]` is a point, so every `ψ` is suitable
    have hconst (s t : I) : hf.toPath h0 h1 s = hf.toPath h0 h1 t := by
      simp only [Isometry.toPath_apply, dist_self, mul_zero]
    obtain ⟨ψ, hψ⟩ := exists_ne φ
    exact absurd (hu ψ fun t ↦ (hφ t).trans (hconst _ _)) hψ
  · rw [show ⇑q = hf.toPath h0 h1 ∘ φ from funext hφ]
    exact (hp.2 hab).comp φ.injective

/-- In a real tree, a path starting at `a` is injective if and only if the distance to `a` is
strictly increasing along it. -/
theorem injective_iff_strictMono_dist (q : Path a b) :
    Injective q ↔ StrictMono fun t ↦ dist a (q t) := by
  refine ⟨fun hq ↦ ?_, fun h ↦ .of_comp (f := dist a) h.injective⟩
  obtain ⟨f, ⟨hf, h0, h1⟩, -⟩ := hT.existsUnique_isometry a b
  obtain ⟨φ, hφ, -⟩ := (hT.injective_iff_existsUnique_orderIso hf h0 h1 q).1 hq
  intro s t hst
  simp only [hφ, Isometry.toPath_apply, hf.dist_apply_of_apply_zero h0]
  exact mul_lt_mul_of_pos_right (φ.strictMono hst) (dist_pos.2 (isArcBetween_range hq).ne)

end TauCeti.IsRealTree
