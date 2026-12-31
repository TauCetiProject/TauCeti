/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WeilRestriction.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Smooth.Basic

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.TensorProduct.Ideal
import TauCeti.RingTheory.Henselian.FiniteDecomposition
import TauCeti.RingTheory.Spectrum.Prime.Point

/-!
# Smoothness of Weil restrictions

Weil restriction along a finite projective algebra preserves formal smoothness. Together with
preservation of finite presentation, this also shows that it preserves smoothness. These
instances allow smooth affine schemes, and in particular smooth affine groups, to be restricted
to the smaller base ring.

The infinitesimal lifting property passes through `WeilRestriction.homEquiv`: tensoring a
surjection with square-zero kernel gives another surjection with square-zero kernel.
`Ideal.ker_tensorProduct_map_id_quotient` supplies the kernel calculation from Mathlib's
tensor-product right exactness; no flatness assumption is needed for that calculation.

The Weil restriction of a faithfully flat smooth algebra is faithfully flat
(`WeilRestriction.instFaithfullyFlat`). It is flat because it is smooth, and the map on spectra is
surjective because its points over an algebraically closed field `Ω` are the points of the given
algebra over the finite `Ω`-algebra `B ⊗[A] Ω`, a product of strictly henselian local rings.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, §7.6.
* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II*, §1.5.9, p. 28.
-/

public section

open Algebra TensorProduct

namespace TauCeti.Algebra.WeilRestriction

variable (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Module.Finite A B] [Module.Projective A B]

/-- Weil restriction along a finite projective algebra preserves formal smoothness. -/
instance instFormallySmooth [FormallySmooth B C] :
    FormallySmooth A (WeilRestriction A B C) := by
  refine FormallySmooth.of_comp_surjective fun T _ _ I hI f ↦ ?_
  let q := Algebra.TensorProduct.lTensor (S := B) B (Ideal.Quotient.mkₐ A I)
  have hq : Function.Surjective q :=
    LinearMap.lTensor_surjective B Ideal.Quotient.mk_surjective
  have hqker : RingHom.ker (q : TensorProduct A B T →+* TensorProduct A B (T ⧸ I)) =
      Ideal.rightTensorIdeal A B I :=
    Ideal.ker_tensorProduct_map_id_quotient (R := A) (A := B) I
  have hker : RingHom.ker (q : TensorProduct A B T →+* TensorProduct A B (T ⧸ I)) ^ 2 = ⊥ := by
    rw [hqker, Ideal.rightTensorIdeal_def, ← Ideal.map_pow, hI, Ideal.map_bot]
  let g := FormallySmooth.liftOfSurjective (homEquiv A B C (T ⧸ I) f) q hq ⟨2, hker⟩
  refine ⟨(homEquiv A B C T).symm g, ?_⟩
  apply (homEquiv A B C (T ⧸ I)).injective
  rw [homEquiv_comp, Equiv.apply_symm_apply]
  exact FormallySmooth.comp_liftOfSurjective (homEquiv A B C (T ⧸ I) f) q hq ⟨2, hker⟩

/-- Weil restriction along a finite projective algebra preserves smoothness. -/
instance instSmooth [Smooth B C] : Smooth A (WeilRestriction A B C) where

/-- Weil restriction along a finite projective algebra takes faithfully flat smooth algebras to
faithfully flat algebras. -/
instance instFaithfullyFlat [Smooth B C] [Module.FaithfullyFlat B C] :
    Module.FaithfullyFlat A (WeilRestriction A B C) := by
  refine .of_comap_surjective fun p ↦ ?_
  let Ω := AlgebraicClosure p.asIdeal.ResidueField
  let : Algebra Ω (B ⊗[A] Ω) := Algebra.TensorProduct.rightAlgebra
  have : Module.Finite Ω (B ⊗[A] Ω) :=
    .equiv (Algebra.TensorProduct.commRight A Ω B).toLinearEquiv
  obtain ⟨ψ⟩ := IsStrictlyHenselianLocalRing.nonempty_algHom_of_smooth_of_faithfullyFlat
    Ω (B ⊗[A] Ω) B C
  let g := (homEquiv A B C Ω).symm ψ
  exact ⟨⟨RingHom.ker (g : WeilRestriction A B C →+* Ω), RingHom.ker_isPrime _⟩,
    PrimeSpectrum.ext g.comap_ker_eq_of_residueField⟩

end TauCeti.Algebra.WeilRestriction
