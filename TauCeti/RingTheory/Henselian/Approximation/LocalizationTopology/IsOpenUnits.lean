/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsOpenUnits
public import TauCeti.RingTheory.Henselian.Approximation.LocalizationTopology
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.Topology.Algebra.IsOpenUnits
import TauCeti.Topology.Algebra.PointTopology.Localization

/-!
# Units of `R[1/t]` for the `(t, I)`-adic topology

Let `S = R[1/t]` carry the `(t, I)`-adic topology, and let `t I` lie in the Jacobson radical of `R`,
as it does when the pair `(R, t I)` is henselian. Then the units of `S` are open and inversion is
continuous on them. So the `S`-points of a principal open subset of an affine scheme are an open
subspace of all `S`-points, which is what glues the topologies on the `S`-points of affine open
subsets.

## Main results

* `TauCeti.HenselianApproximation.localizedTopology_isOpenUnits`: `R[1/t]` has open units if
  `t I` lies in the Jacobson radical of `R`.
* `TauCeti.HenselianApproximation.isOpenEmbedding_localization_localizedTopology`: under the same
  hypothesis, restriction from the points of `A[1/f]` with values in `R[1/t]` to those of `A` is an
  open embedding.

## References

* O. Gabber and L. Ramero, *Almost ring theory*, Springer, 2003, 5.4.10 to 5.4.19.
-/

public section

open Topology
open scoped TauCeti.PointTopology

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
  · refine mem_localizedSubgroup.mpr ⟨-↑u⁻¹ * a, Ideal.mul_mem_left _ _
      (filtrationIdeal_antitone t I n.le_succ ha), ?_⟩
    have h : -↑u⁻¹ * a = ↑u⁻¹ - 1 := by
      rw [eq_sub_of_add_eq hu.symm, mul_sub, neg_mul, Units.inv_mul]
      ring
    simp [h]

/-- **Principal open subsets have open sets of points over `R[1/t]`.** Let `t I` lie in the Jacobson
radical of `R`, and let `B` be a localization of the `k`-algebra `A` away from `f`. For the
`(t, I)`-adic topology on `S = R[1/t]`, restriction to `A` is an open embedding of the `S`-points of
`B` in the `S`-points of `A`. -/
theorem isOpenEmbedding_localization_localizedTopology
    (hI : filtrationIdeal t I 1 ≤ Ring.jacobson R)
    {k A B : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A] [CommSemiring B] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] [Algebra k S] (f : A) [IsLocalization.Away f B] :
    letI := localizedTopology t I S
    IsOpenEmbedding fun x : B →ₐ[k] S ↦ x.comp (IsScalarTower.toAlgHom k A B) := by
  let := localizedTopology t I S
  have := localizedTopology_isTopologicalRing t I S
  have := localizedTopology_isOpenUnits S hI
  have h : IsOpenEmbedding (Units.val : Sˣ → S) := IsOpenUnits.isOpenEmbedding_unitsVal
  exact PointTopology.isOpenEmbedding_localization f h.isEmbedding h.isOpen_range

end TauCeti.HenselianApproximation
