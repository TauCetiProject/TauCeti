/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Basic.ENNReal.Real

/-!
# The truncated distance of an extended metric

An extended (pseudo)metric `edist` may take the value `∞`, for instance between points of
different components of a manifold for the Riemannian distance. Its truncation

`d(x, y) = ENNReal.truncateToReal 1 (edist x y) = (min 1 (edist x y)).toReal`

is a genuine real-valued (pseudo)metric, and it has the same uniformity: two points are at
truncated distance less than `ε ≤ 1` exactly when their extended distance is less than `ε`. This
file constructs the truncated structures `PseudoEMetricSpace.toTruncatedPseudoMetricSpace` and
`EMetricSpace.toTruncatedMetricSpace`. Their uniformity, hence their topology, is the given one by
definition (`PseudoEMetricSpace.toUniformSpace_toTruncatedPseudoMetricSpace`,
`EMetricSpace.toUniformSpace_toTruncatedMetricSpace`), so applied to an extended metric that is
itself designed to induce a given topology, such as `EMetricSpace.ofRiemannianMetric` on a
manifold, they keep that topology definitionally.
This makes results about metric spaces available for extended metrics, when they only involve
small distances.

The comparison between the truncated and the extended distance is a statement about
`ENNReal.truncateToReal`: for `ε ≤ t.toReal` with `t ≠ ∞`, `truncateToReal t a < ε` exactly when
`a < ENNReal.ofReal ε` (`ENNReal.truncateToReal_lt_iff`), in particular `truncateToReal t a` is
less than `(min ε t).toReal` exactly when `a < min ε t`
(`ENNReal.truncateToReal_lt_toReal_min_iff`), so then `a < ε`
(`ENNReal.lt_of_truncateToReal_lt_toReal_min`), and `truncateToReal t a ≤ r` as soon as
`a ≤ ENNReal.ofReal r` with `0 ≤ r` (`ENNReal.truncateToReal_le_of_le_ofReal`).
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal Topology Uniformity

namespace ENNReal

/-- Below a finite truncation level `t`, the truncated real cast of `a` is less than `ε` exactly
when `a` is less than `ε`. -/
theorem truncateToReal_lt_iff {t a : ℝ≥0∞} {ε : ℝ} (ht : t ≠ ∞) (hε : ε ≤ t.toReal) :
    truncateToReal t a < ε ↔ a < ENNReal.ofReal ε := by
  have hεt : ENNReal.ofReal ε ≤ t := ENNReal.ofReal_le_of_le_toReal hε
  rw [truncateToReal, ← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (min_lt_of_left_lt ht.lt_top).ne, min_lt_iff, or_iff_right hεt.not_gt]

/-- For `0 ≤ r`, the truncated real cast of `a` is at most `r` whenever `a ≤ ENNReal.ofReal r`. -/
theorem truncateToReal_le_of_le_ofReal {t a : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r)
    (h : a ≤ ENNReal.ofReal r) : truncateToReal t a ≤ r := by
  rw [truncateToReal, ← ENNReal.toReal_ofReal hr]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_right _ _).trans h)

/-- Below a finite truncation level `t`, the truncated real cast of `a` is less than the real cast
of `min ε t` exactly when `a` is less than `min ε t`. -/
theorem truncateToReal_lt_toReal_min_iff {t a : ℝ≥0∞} (ht : t ≠ ∞) (ε : ℝ≥0∞) :
    truncateToReal t a < (min ε t).toReal ↔ a < min ε t := by
  rw [truncateToReal_lt_iff ht (ENNReal.toReal_mono ht (min_le_right _ _)),
    ENNReal.ofReal_toReal (min_lt_of_right_lt ht.lt_top).ne]

/-- If `a` has truncated real cast less than the real cast of `min ε t` for a finite truncation
level `t`, then `a` is less than `ε`. -/
theorem lt_of_truncateToReal_lt_toReal_min {t a ε : ℝ≥0∞} (ht : t ≠ ∞)
    (h : truncateToReal t a < (min ε t).toReal) : a < ε :=
  ((truncateToReal_lt_toReal_min_iff ht ε).1 h).trans_le (min_le_left _ _)

end ENNReal

variable {α : Type*}

namespace PseudoEMetricSpace

/-- The pseudometric space structure given by the **truncated distance**
`ENNReal.truncateToReal 1 (edist x y)` of an extended pseudometric `m`. Its uniformity, hence its
topology, is the uniformity of `m` by definition.

This should only be used when constructing data in specific situations, for instance to apply
results about metric spaces to an extended metric that takes infinite values. -/
-- The body is exposed because the characteristic properties of the construction, its distance
-- and the fact that it keeps the uniformity of `m`, are definitional equalities.
@[expose, reducible] def toTruncatedPseudoMetricSpace (m : PseudoEMetricSpace α) :
    PseudoMetricSpace α :=
  letI := m
  { dist x y := ENNReal.truncateToReal 1 (edist x y)
    dist_self x := by simp [ENNReal.truncateToReal]
    dist_comm x y := by rw [edist_comm]
    dist_triangle x y z := by
      simp only [ENNReal.truncateToReal]
      rw [← ENNReal.toReal_add (by simp) (by simp)]
      refine ENNReal.toReal_mono (by simp) ?_
      -- If one of the two distances on the right is at least `1`, the right side is at least
      -- `1`; otherwise it is their sum.
      rcases le_total 1 (edist x y) with hb | hb
      · exact (min_le_left _ _).trans ((min_eq_left hb).ge.trans le_self_add)
      rcases le_total 1 (edist y z) with hc | hc
      · exact (min_le_left _ _).trans ((min_eq_left hc).ge.trans le_add_self)
      rw [min_eq_right hb, min_eq_right hc]
      exact (min_le_right _ _).trans (edist_triangle _ _ _)
    toUniformSpace := m.toUniformSpace
    uniformity_dist := by
      -- The sets `{edist < ε}` and `{truncated distance < ε}` refine each other.
      refine (uniformity_basis_edist.to_hasBasis (fun ε hε ↦ ⟨(min ε 1).toReal,
        min_comm ε 1 ▸ ENNReal.toReal_min_one_pos hε.ne',
        fun p hp ↦ ENNReal.lt_of_truncateToReal_lt_toReal_min ENNReal.one_ne_top hp⟩)
        fun ε hε ↦ ⟨ENNReal.ofReal (min ε 1), ENNReal.ofReal_pos.2 (lt_min hε one_pos),
          fun p hp ↦ ?_⟩).eq_biInf
      exact ((ENNReal.truncateToReal_lt_iff ENNReal.one_ne_top
          ((min_le_right _ _).trans_eq ENNReal.toReal_one.symm)).2 hp).trans_le
            (min_le_left _ _) }

/-- The distance of `PseudoEMetricSpace.toTruncatedPseudoMetricSpace m` is the extended distance of
`m` truncated at `1`. -/
theorem dist_toTruncatedPseudoMetricSpace (m : PseudoEMetricSpace α) (x y : α) :
    letI := m.toTruncatedPseudoMetricSpace
    dist x y = ENNReal.truncateToReal 1 (@edist α m.toEDist x y) :=
  rfl

/-- The uniformity of `PseudoEMetricSpace.toTruncatedPseudoMetricSpace m` is that of `m`. -/
theorem toUniformSpace_toTruncatedPseudoMetricSpace (m : PseudoEMetricSpace α) :
    m.toTruncatedPseudoMetricSpace.toUniformSpace = m.toUniformSpace :=
  rfl

end PseudoEMetricSpace

/-- The metric space structure given by the **truncated distance**
`ENNReal.truncateToReal 1 (edist x y)` of an extended metric `m`. Its uniformity, hence its
topology, is the uniformity of `m` by definition.

This should only be used when constructing data in specific situations, for instance to apply
results about metric spaces to an extended metric that takes infinite values. -/
-- The body is exposed for the same reason as that of
-- `PseudoEMetricSpace.toTruncatedPseudoMetricSpace`.
@[expose, reducible] def EMetricSpace.toTruncatedMetricSpace (m : EMetricSpace α) : MetricSpace α :=
  letI := m
  { m.toTruncatedPseudoMetricSpace with
    eq_of_dist_eq_zero := fun {x y} h ↦ by
      rw [PseudoEMetricSpace.dist_toTruncatedPseudoMetricSpace, ENNReal.truncateToReal,
        ENNReal.toReal_eq_zero_iff, or_iff_left (min_lt_of_left_lt ENNReal.one_lt_top).ne,
        min_eq_iff] at h
      exact edist_eq_zero.1 (h.elim (fun h ↦ absurd h.1 one_ne_zero) And.left) }

/-- The distance of `EMetricSpace.toTruncatedMetricSpace m` is the extended distance of `m`
truncated at `1`. -/
theorem EMetricSpace.dist_toTruncatedMetricSpace (m : EMetricSpace α) (x y : α) :
    letI := m.toTruncatedMetricSpace
    dist x y = ENNReal.truncateToReal 1 (@edist α m.toEDist x y) :=
  rfl

/-- The uniformity of `EMetricSpace.toTruncatedMetricSpace m` is that of `m`. -/
theorem EMetricSpace.toUniformSpace_toTruncatedMetricSpace (m : EMetricSpace α) :
    m.toTruncatedMetricSpace.toUniformSpace = m.toUniformSpace :=
  rfl
