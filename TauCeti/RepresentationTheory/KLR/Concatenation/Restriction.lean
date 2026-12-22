/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.RepresentationTheory.KLR.Concatenation.Basis

/-!
# Restriction along concatenation

Let `ι : Rₙ ⊗ Rₘ → Rₙ₊ₘ` be the concatenation map of finite-colour quiver Hecke algebras
(`TauCeti.KLR.QuiverHeckeAlgebra.concat`). Since `ι` is unital, every `Rₙ₊ₘ`-module restricts
along it to an `Rₙ ⊗ Rₘ`-module. As `Rₙ₊ₘ` is a finite free left `Rₙ ⊗ Rₘ`-module on the reversed
shuffle crossings (`TauCeti.KLR.QuiverHeckeAlgebra.concatShuffleBasis`), this restriction sends
projective `Rₙ₊ₘ`-modules to projective `Rₙ ⊗ Rₘ`-modules
(`TauCeti.KLR.QuiverHeckeAlgebra.projective_restrictScalars_concat`) and finitely generated ones
to finitely generated ones (`TauCeti.KLR.QuiverHeckeAlgebra.finite_restrictScalars_concat`).

The coefficient ring is any commutative ring, and the parameters need not be homogeneous.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Proposition 2.16.
* R. Rouquier, *2-Kac–Moody algebras*, Proposition 3.12.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR

namespace QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n m : ℕ}

/-- **Restriction along concatenation preserves projectivity.** A projective
`Rₙ₊ₘ`-module is projective over `Rₙ ⊗ Rₘ` acting through `ι`. -/
theorem projective_restrictScalars_concat (M : Type*) [AddCommMonoid M]
    [Module (QuiverHeckeAlgebra P (n + m)) M] [Module.Projective (QuiverHeckeAlgebra P (n + m)) M] :
    letI := Module.compHom M (concat P n m).toRingHom
    Module.Projective (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) M := by
  let := Module.compHom M (concat P n m).toRingHom
  let := (concat P n m).toRingHom.toModule
  have := free_concat P n m
  have := SMul.comp.isScalarTower (M := QuiverHeckeAlgebra P (n + m))
    (α := QuiverHeckeAlgebra P (n + m)) (β := QuiverHeckeAlgebra P (n + m)) ⇑(concat P n m)
  have := SMul.comp.isScalarTower (α := QuiverHeckeAlgebra P (n + m)) (β := M) ⇑(concat P n m)
  exact Module.Projective.trans _ (QuiverHeckeAlgebra P (n + m)) M

/-- **Restriction along concatenation preserves finite generation.** A finitely generated
`Rₙ₊ₘ`-module is finitely generated over `Rₙ ⊗ Rₘ` acting through `ι`. -/
theorem finite_restrictScalars_concat (M : Type*) [AddCommMonoid M]
    [Module (QuiverHeckeAlgebra P (n + m)) M] [Module.Finite (QuiverHeckeAlgebra P (n + m)) M] :
    letI := Module.compHom M (concat P n m).toRingHom
    Module.Finite (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) M := by
  let := Module.compHom M (concat P n m).toRingHom
  let := (concat P n m).toRingHom.toModule
  have := finite_concat P n m
  have := SMul.comp.isScalarTower (α := QuiverHeckeAlgebra P (n + m)) (β := M) ⇑(concat P n m)
  exact Module.Finite.trans (QuiverHeckeAlgebra P (n + m)) M

end QuiverHeckeAlgebra

end TauCeti.KLR
