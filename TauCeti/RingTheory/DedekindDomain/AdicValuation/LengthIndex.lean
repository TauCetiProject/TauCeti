/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Defs
public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.LatticeSupport

/-!
# The finite support of local lattice indices

The signed length indices of two finitely generated lattices with the same generic fibre
form a finitely supported integer function on the finite places. Its support detects
nonzero signed index, not lattice disagreement: distinct local lattices can have equal
relative lengths.

These signed indices and their support follow L. Alpöge's
[published formalization of Dirichlet GRH][alpoege], in particular
`GlobalTheory.T.extendedData_nonzero_index_places_correspond_alt`.

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

open IsDedekindDomain

namespace Submodule

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- The signed length index of `P` relative to `Q`, computed at each completed local ring.
The two finitely generated submodules have the same generic fibre, so their completions
agree off a finite set and the signed indices can be recorded in a `Finsupp`. -/
noncomputable def adicLengthIndex (P Q : Submodule R M) (hP : P.FG) (hQ : Q.FG)
    (h : P.baseChange K = Q.baseChange K) : HeightOneSpectrum R →₀ ℤ :=
  Finsupp.ofSupportFinite
    (fun v ↦ (P.baseChange (v.adicCompletionIntegers K)).lengthIndex
      (Q.baseChange (v.adicCompletionIntegers K))) <| by
    apply Filter.eventually_cofinite.mp
    filter_upwards [eventually_baseChange_adicCompletionIntegers_le hP h.le,
      eventually_baseChange_adicCompletionIntegers_le hQ h.ge] with v hv hv'
    rw [le_antisymm hv hv', lengthIndex_self]

/-- Evaluation gives the signed length index over the completed local ring at `v`. -/
@[simp] theorem adicLengthIndex_apply (P Q : Submodule R M) (hP : P.FG) (hQ : Q.FG)
    (h : P.baseChange K = Q.baseChange K) (v : HeightOneSpectrum R) :
    P.adicLengthIndex K Q hP hQ h v =
      (P.baseChange (v.adicCompletionIntegers K)).lengthIndex
        (Q.baseChange (v.adicCompletionIntegers K)) := by
  unfold adicLengthIndex
  exact congrFun Finsupp.ofSupportFinite_coe v

/-- The collection of signed indices of two identical lattices vanishes. -/
@[simp] theorem adicLengthIndex_self (P : Submodule R M) (hP : P.FG) :
    P.adicLengthIndex K P hP hP rfl = 0 := by
  ext v
  simp

/-- Reversing the pair of lattices negates the local indices at every place. -/
theorem neg_adicLengthIndex (P Q : Submodule R M) (hP : P.FG) (hQ : Q.FG)
    (h : P.baseChange K = Q.baseChange K) :
    -(P.adicLengthIndex K Q hP hQ h) = Q.adicLengthIndex K P hQ hP h.symm := by
  ext v
  simp [neg_lengthIndex]

end Submodule
