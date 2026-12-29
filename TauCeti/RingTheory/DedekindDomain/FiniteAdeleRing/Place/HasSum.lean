/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.Topology.Algebra.RestrictedProduct.ContinuousRng

/-!
# A finite adele is the sum of its components

Let `K` be the fraction field of a Dedekind domain `R`. A finite adele `a` of `K` is the
unconditional sum of the finite adeles `single K v (a v)` supported at one place, in the restricted
product topology (`IsDedekindDomain.FiniteAdeleRing.hasSum_single`): a finite partial sum has the
components of `a` at finitely many places and `0` elsewhere, so it is integral wherever `a` is.
-/

public section

open Filter Topology

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **A finite adele is the sum of its components**, each regarded as a finite adele supported at
one place. -/
theorem hasSum_single (a : FiniteAdeleRing R K) :
    HasSum (fun v ↦ single K v (a v)) a := by
  classical
  have hsum (S : Finset (HeightOneSpectrum R)) (v : HeightOneSpectrum R) :=
    sum_single_apply (fun v ↦ a v) S v
  refine (TauCeti.tendsto_restrictedProduct_iff_of_eventually_mem
    (le_principal_iff.mpr a.eventually) (.of_forall fun S v hv ↦ ?_)).mpr fun v ↦ ?_
  · refine hsum S v ▸ ?_
    split_ifs
    exacts [hv, zero_mem _]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({v} : Finset _)] with S hS
    have := hsum S v
    rw [ite_eq_left (hS (Finset.mem_singleton_self v))] at this
    exact this.symm

end IsDedekindDomain.FiniteAdeleRing
