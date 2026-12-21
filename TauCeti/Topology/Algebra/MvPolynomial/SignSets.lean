/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Topology.Algebra.MvPolynomial
public import TauCeti.Algebra.MvPolynomial.SignSets

/-!
# Topology of the sign sets and zero sets of multivariate polynomials

Over a linearly ordered topological ring whose order is closed (`OrderClosedTopology`), the sign
sets `MvPolynomial.posSet f` and `MvPolynomial.negSet f` of a multivariate polynomial `f` are open
(`MvPolynomial.isOpen_posSet`, `MvPolynomial.isOpen_negSet`), and over any topological ring in
which points are closed its zero set `MvPolynomial.zeroSet f` is closed
(`MvPolynomial.isClosed_zeroSet`).
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]

theorem isOpen_posSet [LinearOrder R] [OrderClosedTopology R] (f : MvPolynomial σ R) :
    IsOpen (posSet f) :=
  posSet_def f ▸ isOpen_lt continuous_const (continuous_eval f)

theorem isOpen_negSet [LinearOrder R] [OrderClosedTopology R] (f : MvPolynomial σ R) :
    IsOpen (negSet f) :=
  negSet_def f ▸ isOpen_lt (continuous_eval f) continuous_const

theorem isClosed_zeroSet [T1Space R] (f : MvPolynomial σ R) : IsClosed (zeroSet f) :=
  zeroSet_eq_preimage f ▸ isClosed_singleton.preimage (continuous_eval f)

end MvPolynomial
