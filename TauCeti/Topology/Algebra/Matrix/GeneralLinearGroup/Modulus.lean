/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Basic
import Mathlib.Topology.Separation.Connected
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LeviProjection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Commutator
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Instances.Matrix

/-!
# The modulus of conjugation on `GL m K` and on its standard Levi subgroups

Over a locally compact, totally disconnected topological semiring `R`, the group `GL m R` is
nonarchimedean, so its automorphisms have a modulus. Let `K` be a field with a topology such that
`GL m K` is a locally compact nonarchimedean group, for instance a nonarchimedean local field. The
group `GL m K` and its block diagonal subgroups are unimodular: conjugations have modulus `1`.

The modulus is a homomorphism to `ℚ≥0` that is trivial on the centre, and such a homomorphism is
trivial: some power of every element of `GL m K` is the product of a scalar matrix and an element of
the commutator subgroup.

## Main results

* `Matrix.GeneralLinearGroup.instNonarchimedeanGroup`: `GL m R` is a nonarchimedean group.
* `Matrix.GeneralLinearGroup.modulus_conj`: conjugations of `GL m K` have modulus `1`.
* `TauCeti.modulus_conj_leviSubgroup`: conjugations of a standard Levi subgroup have modulus `1`.

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §7.
-/

public section

open Matrix

namespace TauCeti

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **`GL m R` is a nonarchimedean group** if `R` is a locally compact, totally disconnected
topological semiring. -/
instance _root_.Matrix.GeneralLinearGroup.instNonarchimedeanGroup {R : Type*} [Semiring R]
    [TopologicalSpace R] [IsTopologicalSemiring R] [LocallyCompactSpace R]
    [TotallyDisconnectedSpace R] : NonarchimedeanGroup (GL m R) :=
  -- With many imports, instance search exceeds its size limit before it finds this composition.
  IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace

variable {K : Type*} [Field K] [TopologicalSpace K]

/-- **`GL m K` is unimodular**: conjugations have modulus `1`. -/
theorem _root_.Matrix.GeneralLinearGroup.modulus_conj [NonarchimedeanGroup (GL m K)]
    [WeaklyLocallyCompactSpace (GL m K)] (g : GL m K) :
    ContinuousAut.modulus (GL m K) (ContinuousAut.conj g) = 1 :=
  DFunLike.congr_fun (GeneralLinearGroup.monoidHom_eq_one_of_scalar
    (f := (ContinuousAut.modulus (GL m K)).comp ContinuousAut.conj) fun c ↦ by
      have h : GeneralLinearGroup.scalar m c ∈ (ContinuousAut.conj : GL m K →* _).ker :=
        ContinuousAut.ker_conj (G := GL m K) ▸ scalar_mem_center c
      rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 h, map_one]) g

/-- **The standard Levi subgroups of `GL m K` are unimodular**: conjugations have modulus `1`. -/
theorem modulus_conj_leviSubgroup {α : Type*} {b : m → α}
    [NonarchimedeanGroup (leviSubgroup b K)] [WeaklyLocallyCompactSpace (leviSubgroup b K)]
    (g : leviSubgroup b K) :
    ContinuousAut.modulus (leviSubgroup b K) (ContinuousAut.conj g) = 1 :=
  DFunLike.congr_fun (monoidHom_leviSubgroup_eq_one_of_center
    (f := (ContinuousAut.modulus (leviSubgroup b K)).comp ContinuousAut.conj) fun z hz ↦ by
      rw [← ContinuousAut.ker_conj, MonoidHom.mem_ker] at hz
      rw [MonoidHom.comp_apply, hz, map_one]) g

end TauCeti
