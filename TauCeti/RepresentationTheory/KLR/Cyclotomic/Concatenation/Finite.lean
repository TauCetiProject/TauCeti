/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Finite

/-!
# Finite generation under initial-block placement

For finitely many colours, the cyclotomic algebra on `m` strands is finitely generated as a
left or right module over the algebra on its initial `n ≤ m` strands: it is already finite over
the coefficient ring. This supplies the finiteness part of cyclotomic induction and restriction.
-/

public section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

/-- With finitely many colours, the cyclotomic algebra on `m` strands is finitely generated
as a right module over its initial `n ≤ m` strands. -/
theorem finite_initialBlockModule (n m : ℕ) (h : n ≤ m) :
    letI := initialBlockModule P Λ n m h
    Module.Finite (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ
      (CyclotomicQuiverHeckeAlgebra P m Λ) := by
  let _ := initialBlockModule P Λ n m h
  have := initialBlockModule_isScalarTower P Λ n m h
  exact Module.Finite.of_restrictScalars_finite k _ _

/-- With finitely many colours, `R^Λₘ` is finitely generated as a left module over the
cyclotomic algebra on its initial `n ≤ m` strands. -/
theorem finite_toModule_initialBlockMap {n m : ℕ} (h : n ≤ m) :
    letI := (initialBlockMap P Λ n m h).toRingHom.toModule
    Module.Finite (CyclotomicQuiverHeckeAlgebra P n Λ) (CyclotomicQuiverHeckeAlgebra P m Λ) := by
  let _ := (initialBlockMap P Λ n m h).toRingHom.toModule
  have : IsScalarTower k (CyclotomicQuiverHeckeAlgebra P n Λ)
      (CyclotomicQuiverHeckeAlgebra P m Λ) := (initialBlockMap P Λ n m h).isScalarTower_compHom
  exact Module.Finite.of_restrictScalars_finite k _ _

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
