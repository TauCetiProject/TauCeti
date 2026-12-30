/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WeilRestriction.Smooth
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Algebra.TensorProduct.Ideal
import TauCeti.RingTheory.Henselian.FiniteDecomposition

/-!
# Unramifiedness and étaleness of Weil restrictions

Weil restriction along a finite projective algebra preserves formal unramifiedness. Combined
with preservation of finite type (`WeilRestriction.instFiniteType`), finite presentation
(`WeilRestriction.instFinitePresentation`), and formal smoothness
(`WeilRestriction.instFormallySmooth`), this shows that Weil restriction preserves
unramifiedness, formal étaleness, and étaleness.

For uniqueness of infinitesimal lifts through `WeilRestriction.homEquiv`, tensoring a quotient map
by a square-zero ideal with the base algebra yields a homomorphism whose kernel is again
square-zero (`Ideal.ker_tensorProduct_map_id_quotient`).

The Weil restriction of a faithfully flat étale algebra is faithfully flat
(`WeilRestriction.instFaithfullyFlat`). It is flat because it is étale, and the map on spectra is
surjective because its points over an algebraically closed field `Ω` are the points of the given
algebra over the finite `Ω`-algebra `B ⊗[A] Ω`, a product of strictly henselian local rings.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, §7.6, Proposition 5.
* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II*, §1.5.9, p. 28.
-/

public section

open Algebra TensorProduct

namespace TauCeti.Algebra.WeilRestriction

variable (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Module.Finite A B] [Module.Projective A B]

/-- Weil restriction along a finite projective algebra preserves formal unramifiedness. -/
instance instFormallyUnramified [FormallyUnramified B C] :
    FormallyUnramified A (WeilRestriction A B C) := by
  rw [FormallyUnramified.iff_comp_injective]
  intro T _ _ I hI f₁ f₂ h
  let q := Algebra.TensorProduct.lTensor (S := B) B (Ideal.Quotient.mkₐ A I)
  have hker_eq : RingHom.ker q.toRingHom = Ideal.rightTensorIdeal A B I :=
    Ideal.ker_tensorProduct_map_id_quotient (R := A) (A := B) I
  have hker : RingHom.ker q.toRingHom ^ 2 = ⊥ := by
    rw [hker_eq, Ideal.rightTensorIdeal_def, ← Ideal.map_pow, hI, Ideal.map_bot]
  apply (homEquiv A B C T).injective
  refine FormallyUnramified.lift_unique' q ⟨2, hker⟩ _ _ ?_
  rw [← homEquiv_comp, ← homEquiv_comp, h]

/-- Weil restriction along a finite projective algebra preserves unramifiedness. -/
instance instUnramified [Unramified B C] : Unramified A (WeilRestriction A B C) where

/-- Weil restriction along a finite projective algebra preserves formal étaleness. -/
instance instFormallyEtale [FormallyEtale B C] :
    FormallyEtale A (WeilRestriction A B C) :=
  .of_formallyUnramified_and_formallySmooth

/-- Weil restriction along a finite projective algebra preserves étaleness. -/
instance instEtale [Etale B C] : Etale A (WeilRestriction A B C) where

/-- Weil restriction along a finite projective algebra takes faithfully flat étale algebras to
faithfully flat algebras. -/
instance instFaithfullyFlat [Etale B C] [Module.FaithfullyFlat B C] :
    Module.FaithfullyFlat A (WeilRestriction A B C) := by
  refine .of_comap_surjective fun p ↦ ?_
  let Ω := AlgebraicClosure p.asIdeal.ResidueField
  let : Algebra Ω (B ⊗[A] Ω) := Algebra.TensorProduct.rightAlgebra
  have : Module.Finite Ω (B ⊗[A] Ω) :=
    .equiv (Algebra.TensorProduct.commRight A Ω B).toLinearEquiv
  obtain ⟨ψ⟩ := HenselianLocalRing.nonempty_algHom_of_etale Ω (B ⊗[A] Ω) B C
  let g := (homEquiv A B C Ω).symm ψ
  refine ⟨⟨RingHom.ker g.toRingHom, RingHom.ker_isPrime _⟩, PrimeSpectrum.ext ?_⟩
  ext a
  simp [RingHom.mem_ker, IsScalarTower.algebraMap_apply A p.asIdeal.ResidueField Ω]

end TauCeti.Algebra.WeilRestriction
