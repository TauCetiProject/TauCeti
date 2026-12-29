/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Topology
public import TauCeti.RingTheory.AdicCompletion.Pow
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
public import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Adic topology and adic completeness

Two ideals defining the same topology on a ring give the same notion of separated completeness,
for the ring itself and for every module over it (`IsAdic.isAdicComplete_iff_of_isAdic`). Each of
the two ideals has a power inside the other, so their adic filtrations are cofinal in each other
and adic completeness transfers by `IsAdicComplete.of_pow_le_of_pow_le`. Callers need only specify
the ring topology: no uniform structure on the ring and no topology on the module is involved.

In an `I`-adically complete ring carrying the `I`-adic topology, `I` is open and contained in the
Jacobson radical, so the topological nilradical also lies in the Jacobson radical
(`IsAdic.topologicalNilradical_le_jacobson`).

An algebra `S` over a ring `R` with an ideal `I` is `I`-adically complete exactly when it is a
complete Hausdorff space for the `I S`-adic topology
(`IsAdic.isAdicComplete_iff_completeSpace_and_t2Space`).

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, §7.1.9.
-/

public section

namespace IsAdic

variable {R : Type*} [CommRing R] [TopologicalSpace R] {I J : Ideal R}
  {M : Type*} [AddCommGroup M] [Module R M]

/-- Separated adic completeness of a module depends only on the topology defined by the ideal on
the ring. There is no finite generation hypothesis on either ideal. -/
theorem isAdicComplete_iff_of_isAdic (hI : IsAdic I) (hJ : IsAdic J) :
    IsAdicComplete I M ↔ IsAdicComplete J M := by
  obtain ⟨-, k, hJI⟩ := hI.isAdic_iff_isOpen_and_exists_pow_le.mp hJ
  obtain ⟨-, l, hIJ⟩ := hJ.isAdic_iff_isOpen_and_exists_pow_le.mp hI
  exact ⟨fun _ ↦ .of_pow_le_of_pow_le hJI hIJ, fun _ ↦ .of_pow_le_of_pow_le hIJ hJI⟩

/-- In an `I`-adically complete ring whose topology is `I`-adic, the topological nilradical lies in
the Jacobson radical. -/
theorem topologicalNilradical_le_jacobson [IsLinearTopology R R] (hI : IsAdic I)
    [IsAdicComplete I R] : topologicalNilradical R ≤ Ring.jacobson R :=
  _root_.topologicalNilradical_le_jacobson
    ((by simpa using hI.isOpen_pow 1 : IsOpen (I : Set R)).mem_nhds I.zero_mem)
    (IsAdicComplete.le_jacobson I)

/-- An `R`-algebra `S` is `I`-adically complete, for an ideal `I` of `R`, exactly when it is a
complete Hausdorff space for the `I S`-adic topology. For `S = R` this is
`IsAdic.isAdicComplete_iff`. -/
theorem isAdicComplete_iff_completeSpace_and_t2Space {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [UniformSpace S] [IsUniformAddGroup S] {I : Ideal R}
    (hS : IsAdic (I.map (algebraMap R S))) :
    IsAdicComplete I S ↔ CompleteSpace S ∧ T2Space S :=
  (IsAdicComplete.map_algebraMap_iff I S).symm.trans hS.isAdicComplete_iff

end IsAdic

/-- The topology which `WithIdeal` puts on a ring is the adic topology of the registered ideal. -/
theorem WithIdeal.isAdic (R : Type*) [CommRing R] [WithIdeal R] : IsAdic (WithIdeal.i : Ideal R) :=
  rfl
