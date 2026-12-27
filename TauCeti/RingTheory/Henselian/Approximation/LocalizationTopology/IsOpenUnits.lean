/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsOpenUnits
public import TauCeti.RingTheory.Henselian.Approximation.LocalizationTopology
import TauCeti.Algebra.Ring.Units
import TauCeti.Topology.Algebra.IsOpenUnits

/-!
# Units of `R[1/t]` for the `(t, I)`-adic topology

Let `S = R[1/t]` carry the `(t, I)`-adic topology, and let `t I` lie in the Jacobson radical of `R`,
as it does when the pair `(R, t I)` is henselian. Then the units of `S` are open and inversion is
continuous on them. These are the hypotheses of
`TauCeti.PointTopology.isOpenEmbedding_localization`, by which the `S`-points of a principal open
subset of an affine scheme are an open subspace of all `S`-points.

## Main results

* `TauCeti.HenselianApproximation.localizedTopology_isOpenUnits`: `R[1/t]` has open units if
  `t I` lies in the Jacobson radical of `R`.

## References

* O. Gabber and L. Ramero, *Almost ring theory*, Springer, 2003, 5.4.10 to 5.4.19.
* The proof follows Mathlib's `IsOpenUnits.of_isAdic`, the case of an `I`-adic topology.
-/

public section

open Topology

namespace TauCeti.HenselianApproximation

variable {R : Type*} [CommRing R] {t : R} {I : Ideal R}
  (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.Away t S]

/-- **`R[1/t]` has open units for the `(t, I)`-adic topology** if `t I` lies in the Jacobson radical
of `R`. The hypothesis holds when `(R, t I)` is henselian, by `HenselianRing.jac`. -/
theorem localizedTopology_isOpenUnits (hI : filtrationIdeal t I 1 ≤ Ring.jacobson R) :
    @IsOpenUnits S _ (localizedTopology t I S) := by
  let := localizedTopology t I S
  have := localizedTopology_isTopologicalRing t I S
  have hb := hasBasis_nhds_localizedTopology t I S 1
  refine .of_nhds_one fun U hU ↦ ?_
  obtain ⟨n, -, hn⟩ := hb.mem_iff.mp hU
  filter_upwards [hb.mem_of_mem (i := n + 1) trivial] with x hx
  obtain ⟨a, ha, hax⟩ := mem_localizedSubgroup.mp hx
  have hu : IsUnit (a + 1) := by
    simpa using Ring.mem_jacobson_iff.mp
      (hI (filtrationIdeal_antitone t I (Nat.le_add_left 1 n) ha)) 1
  obtain ⟨u, hu⟩ := hu
  refine ⟨Units.map (algebraMap R S).toMonoidHom u, ?_, hn ?_⟩
  · simp [hu, hax]
  · refine mem_localizedSubgroup.mpr ⟨↑u⁻¹ - 1, ?_, by simp⟩
    exact Ideal.mem_of_dvd _ (Units.dvd_val_inv_sub_one_iff.mpr (by simp [hu]))
      (filtrationIdeal_antitone t I n.le_succ ha)

end TauCeti.HenselianApproximation
