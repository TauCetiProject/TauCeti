/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Induction.Exact
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction.Projective

/-!
# Exactness of cyclotomic induction

For finitely many colours, induction from `R^Λ(β)` to `R^Λ(β + ν)` is exact over any commutative
coefficient ring. Its defining bimodule `R^Λ(β + ν)e(β,ν)` is projective as a right
`R^Λ(β)`-module by the fixed-content form of Kang–Kashiwara's Theorem 4.5, so importing this
module gives finite-limit and finite-colimit preservation for `inductionFunctor` by the
instances for corner induction.

For homogeneous parameters, the same conclusion holds for `gradedInductionFunctor`: forgetting
the grading gives the ungraded induction functor, and exactness of graded modules is detected on
underlying modules. Taking `ν = Finsupp.single i 1` gives exactness of cyclotomic `Fᵢ`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Theorem 4.5 and Corollary 4.6.
-/
