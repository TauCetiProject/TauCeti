/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import TauCeti.RingTheory.SplitAlgebra.Projective
import Mathlib.RingTheory.Adjoin.Tower

/-!
# Finite presentation along finite split algebras

Finite presentation over `R` descends from a finite split `A`-algebra.
In particular, this applies to a finite, projective, faithfully flat `A`-algebra.
The latter is the finite locally free case of the Stacks Project, Tag 02KK.
-/

public section

namespace Algebra.FinitePresentation

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra A B]
  [Algebra R A] [Algebra R B] [IsScalarTower R A B]

/-- If `B` is finite and split over `A` and finitely presented over `R`, then `A` is
finitely presented over `R`. -/
theorem of_finite_of_splitAlgebra [FinitePresentation R B] [Module.Finite A B]
    (h : TauCeti.SplitAlgebra A B) : FinitePresentation R A := by
  -- Present B as a finite module over a polynomial ring over R, then descend to its retract A.
  have hType : Algebra.FiniteType R B := inferInstance
  obtain ⟨A₀, hA₀, hB₀⟩ := exists_subalgebra_of_fg R A B hType.out Module.Finite.fg_top
  let : Algebra.FiniteType R A₀ := (Subalgebra.fg_iff_finiteType A₀).mp hA₀
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R A₀)
  let P := MvPolynomial (Fin n) R
  let : Algebra P A₀ := φ.toRingHom.toAlgebra
  let : Algebra P A := ((algebraMap A₀ A).comp φ.toRingHom).toAlgebra
  let : Algebra P B := ((algebraMap A B).comp (algebraMap P A)).toAlgebra
  have : IsScalarTower R P A₀ := .of_algHom φ
  have : IsScalarTower P A₀ A := .of_algebraMap_eq' rfl
  have : IsScalarTower P A B := .of_algebraMap_eq' rfl
  have : IsScalarTower R P A := .to₁₂₄ R P A₀ A
  have : IsScalarTower R P B := .to₁₂₄ R P A B
  have : IsScalarTower P A₀ B := .of_algebraMap_eq fun x ↦
    (IsScalarTower.algebraMap_apply A₀ A B (φ x)).symm
  have : Module.Finite P A₀ := RingHom.finite_algebraMap.mp (.of_surjective _ hφ)
  have : Module.Finite A₀ B := ⟨hB₀⟩
  have : Module.Finite P B := Module.Finite.trans A₀ B
  have : FinitePresentation P B := .of_restrict_scalars_finitePresentation R P B
  have : Module.FinitePresentation P B := .of_finite_of_finitePresentation P B
  obtain ⟨r, hr⟩ := h.exists_leftInverse
  let l := r.restrictScalars P
  let i := (Algebra.linearMap A B).restrictScalars P
  have hi : l ∘ₗ i = .id := by
    ext a
    exact hr a
  have : Module.FinitePresentation P A := Module.finitePresentation_of_surjective l
    (Function.LeftInverse.surjective (DFunLike.congr_fun hi))
    (LinearMap.ker_eq_range_of_comp_eq_id hi ▸ Submodule.fg_range _)
  have : FinitePresentation P A := .of_finitePresentation P A
  exact .trans R P A

/-- If `B` is a finite, projective, faithfully flat `A`-algebra that is finitely presented over
`R`, then `A` is finitely presented over `R`. -/
theorem of_finite_projective_of_faithfullyFlat [FinitePresentation R B] [Module.Finite A B]
    [Module.Projective A B] [Module.FaithfullyFlat A B] : FinitePresentation R A :=
  of_finite_of_splitAlgebra (B := B) TauCeti.splitAlgebra_of_projective_of_faithfullyFlat

end Algebra.FinitePresentation
