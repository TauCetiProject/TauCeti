/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.RestrictScalars
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.RepresentationTheory.KLR.Concatenation.Basis
public import TauCeti.RepresentationTheory.KLR.Concatenation.Grading

/-!
# Restriction along concatenation

Let `ι : Rₙ ⊗ Rₘ → Rₙ₊ₘ` be the concatenation map of finite-colour quiver Hecke algebras
(`TauCeti.KLR.QuiverHeckeAlgebra.concat`). Since `ι` is unital, every `Rₙ₊ₘ`-module restricts
along it to an `Rₙ ⊗ Rₘ`-module. As `Rₙ₊ₘ` is a finite free left `Rₙ ⊗ Rₘ`-module on the reversed
shuffle crossings (`TauCeti.KLR.QuiverHeckeAlgebra.concatShuffleBasis`), this restriction sends
projective `Rₙ₊ₘ`-modules to projective `Rₙ ⊗ Rₘ`-modules
(`TauCeti.KLR.QuiverHeckeAlgebra.projective_restrictScalars_concat`) and finitely generated ones
to finitely generated ones (`TauCeti.KLR.QuiverHeckeAlgebra.finite_restrictScalars_concat`).

The coefficient ring is any commutative ring, and the parameters need not be homogeneous. For
homogeneous parameters, `TauCeti.KLR.QuiverHeckeAlgebra.gradedConcatRestriction` is the graded
restriction along `ι`, for the total-degree grading of `Rₙ ⊗ Rₘ`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Proposition 2.16 (freeness) and Corollary 2.17 (restriction preserves projectivity).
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
`Rₙ₊ₘ`-module is projective over `Rₙ ⊗ Rₘ` acting through `ι`. This is the ungraded,
all-content counterpart of Khovanov–Lauda I, Corollary 2.17. -/
theorem projective_restrictScalars_concat (M : Type*) [AddCommMonoid M]
    [Module (QuiverHeckeAlgebra P (n + m)) M] [Module.Projective (QuiverHeckeAlgebra P (n + m)) M] :
    letI := Module.compHom M (concat P n m).toRingHom
    Module.Projective (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) M := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup (QuiverHeckeAlgebra P (n + m))
  let := (concat P n m).toRingHom.toModule
  have := free_concat P n m
  -- Restricting `ModuleCat.of _ M` along f is definitionally M with `Module.compHom M f`;
  -- `addCommMonoidToAddCommGroup` above preserves the original addition.
  exact (concat P n m).toRingHom.projective_restrictScalars_of_projective
    (Module.Projective.of_free) (ModuleCat.of _ M)

/-- **Restriction along concatenation preserves finite generation.** A finitely generated
`Rₙ₊ₘ`-module is finitely generated over `Rₙ ⊗ Rₘ` acting through `ι`. -/
theorem finite_restrictScalars_concat (M : Type*) [AddCommMonoid M]
    [Module (QuiverHeckeAlgebra P (n + m)) M] [Module.Finite (QuiverHeckeAlgebra P (n + m)) M] :
    letI := Module.compHom M (concat P n m).toRingHom
    Module.Finite (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) M := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup (QuiverHeckeAlgebra P (n + m))
  -- Restricting `ModuleCat.of _ M` along f is definitionally M with `Module.compHom M f`;
  -- `addCommMonoidToAddCommGroup` above preserves the original addition.
  exact ((concat P n m).toRingHom.finite_restrictScalars_iff_of_finite
    (finite_concat P n m) (ModuleCat.of _ M)).mpr inferInstance

variable [Fact P.IsHomogeneous]

open CategoryTheory in
variable (P n m) in
/-- Restriction of graded `Rₙ₊ₘ`-modules along the graded concatenation map
`ι : Rₙ ⊗ Rₘ → Rₙ₊ₘ`. -/
abbrev gradedConcatRestriction :
    GradedModuleCat (gradedPiece P (n + m)) ⥤ GradedModuleCat (tensorProductGrading P n m).piece :=
  GradedModuleCat.restrictScalars (concat P n m) fun _ _ ↦ concat_mem_gradedPiece

end QuiverHeckeAlgebra

end TauCeti.KLR
