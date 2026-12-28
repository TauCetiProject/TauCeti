/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import TauCeti.Algebra.Module.Projective.FreeComplement
import TauCeti.LinearAlgebra.SymmetricAlgebra.Kaehler
import TauCeti.LinearAlgebra.SymmetricAlgebra.Smooth
import TauCeti.RingTheory.Kaehler.BaseChange

/-!
# Smooth algebras as retracts of smooth algebras with free differentials

The differentials of a smooth `R`-algebra `A` are a finite projective `A`-module, and in general not
a free one. This file shows that `A` is a retract of a smooth `R`-algebra `B` whose differentials
are free over `B`. So a statement about smooth algebras that passes to retracts, such as a lifting
property, needs a proof only for free differentials.

Geometrically, `Spec B` is the vector bundle over `Spec A` whose sheaf of sections is dual to a
complement `K` of `Ω[A⁄R]` in a finite free module, and `Spec A` is its zero section.

## Main results

* `Algebra.Smooth.exists_retract_free_kaehlerDifferential`: a smooth algebra is a retract of a
  smooth algebra with free differentials.

## References

* [Stacks Project, Lemma 15.13.3](https://stacks.math.columbia.edu/tag/0H74)
* The reduction through the symmetric algebra of a complement is adapted from Moritz Firsching's
  closed Tau Ceti PR [#43140](https://github.com/TauCetiProject/TauCeti/pull/43140).
-/

public section

open KaehlerDifferential TensorProduct

universe u v

/-- Every smooth `R`-algebra `A` is a retract, as an `R`-algebra, of a smooth `R`-algebra `B` such
that `Ω[B⁄R]` is a free `B`-module. -/
theorem Algebra.Smooth.exists_retract_free_kaehlerDifferential (R : Type u) (A : Type v)
    [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A] :
    ∃ (B : Type v) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Smooth R B)
      (α : A →ₐ[R] B) (β : B →ₐ[R] A), β.comp α = AlgHom.id R A ∧ Module.Free B Ω[B⁄R] := by
  -- `B` is the symmetric algebra of a complement `K` of `Ω[A⁄R]` in a finite free module.
  obtain ⟨K, _, _, _, _, n, ⟨e⟩⟩ := Module.Projective.exists_prod_linearEquiv_fin A Ω[A⁄R]
  let : Module R K := Module.compHom K (algebraMap R A)
  have : IsScalarTower R A K := .of_algebraMap_smul fun _ _ ↦ rfl
  let B := SymmetricAlgebra A K
  have : Algebra.Smooth R B := .comp R A B
  refine ⟨B, inferInstance, inferInstance, inferInstance, IsScalarTower.toAlgHom R A B,
    (SymmetricAlgebra.algebraMapInv (R := A) (M := K)).restrictScalars R,
    AlgHom.ext (SymmetricAlgebra.algebraMap_leftInverse K), ?_⟩
  -- The sequence `0 → B ⊗ Ω[A⁄R] → Ω[B⁄R] → Ω[B⁄A] → 0` splits, and `Ω[B⁄A] ≃ B ⊗ K`.
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (KaehlerDifferential.map R A B B)
    LinearMap.id (KaehlerDifferential.map_surjective R A B)
  obtain ⟨eB, -⟩ := (KaehlerDifferential.exact_mapBaseChange_map R A B).splitSurjectiveEquiv
    (TauCeti.injective_mapBaseChange_of_subsingleton_h1Cotangent R A B) ⟨s, hs⟩
  have : Module.Free A (Ω[A⁄R] × K) := .of_equiv e.symm
  let e' : B ⊗[A] (Ω[A⁄R] × K) ≃ₗ[B] Ω[B⁄R] :=
    TensorProduct.prodRight A B B Ω[A⁄R] K ≪≫ₗ
      (LinearEquiv.refl B (B ⊗[A] Ω[A⁄R])).prodCongr
        (SymmetricAlgebra.kaehlerDifferentialEquiv A K).symm ≪≫ₗ eB.symm
  exact .of_equiv e'
