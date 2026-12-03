/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Basic
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# Similarity iterated function systems

A `TauCeti.IFS` is a similarity system (`TauCeti.IFS.IsSimilarity`) if each map
scales distances by its prescribed contraction ratio (`TauCeti.IFS.IsSimilarity.dist_image`).
On a nontrivial metric space, `TauCeti.IFS.IsSimilarity.lipschitzWith_iff` identifies that
ratio as the least Lipschitz constant, refining the upper bound `TauCeti.IFS.lipschitz` and
specializing `TauCeti.lipschitzWith_iff_of_dist_eq_mul`.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Definition 2.1.2.
* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  section 2.3.
-/

public section

open scoped NNReal

namespace TauCeti.IFS
variable {ι X : Type*} [MetricSpace X]

/-- An iterated function system `F` is a similarity system if each map scales every distance
by its prescribed contraction ratio `F.ratio i` (Bishop and Peres, Definition 2.1.2). -/
structure IsSimilarity (F : IFS ι X) : Prop where
  /-- The distance between the images under `F i` is the original distance scaled by `F.ratio i`. -/
  dist_image (i : ι) (x y : X) : dist (F i x) (F i y) = (F.ratio i : ℝ) * dist x y

attribute [simp] IsSimilarity.dist_image

variable {F : IFS ι X}

/-- On a nontrivial metric space, a Lipschitz constant `K` for a map of a similarity system
must be at least its prescribed ratio `F.ratio i`, and every such constant works. -/
@[simp]
theorem IsSimilarity.lipschitzWith_iff [Nontrivial X] (hF : F.IsSimilarity) (i : ι) {K : ℝ≥0} :
    LipschitzWith K (F i) ↔ F.ratio i ≤ K :=
  TauCeti.lipschitzWith_iff_of_dist_eq_mul (hF.dist_image i)

end TauCeti.IFS
