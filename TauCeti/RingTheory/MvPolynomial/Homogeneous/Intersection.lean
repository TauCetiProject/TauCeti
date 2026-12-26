/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.KrullDimension.Intersection
public import TauCeti.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.GradedAlgebra.Radical
import TauCeti.RingTheory.Spectrum.Prime.Irreducible

/-!
# Intersecting an affine cone with a diagonal

Every irreducible component of an affine cone over a field contains the origin.
Consequently the dimension inequality for intersections applies to a cone and
any irreducible closed set through the origin. The key observation is that a minimal
prime of a homogeneous ideal equals its homogeneous core, since the latter is prime
by `Ideal.IsPrime.homogeneousCore`.

A map of coordinates `f : σ → τ` defines a diagonal by repeating coordinates,
`a ↦ a ∘ f`. If every geometric point mapping into the cone is zero,
`Ideal.IsHomogeneous.ringKrullDim_quotient_add_le_of_diagonal` bounds the dimension
of the cone by `#σ - #τ`. Taking `f` to be the projection onto the second factor treats
the diagonal of a product of copies of the same affine space. The equations of the
cone may be defined over a smaller field than the one used to test the diagonal.

## References

* T. Browning and W. Sawin, *A geometric version of the circle method*, proof of
  Proposition 6.2.
-/

public section

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Ideal.IsHomogeneous

variable {σ : Type*}

/-- A proper homogeneous ideal over a semifield vanishes at the origin. -/
theorem le_idealOfVars {k : Type*} [Semifield k] {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (hne : I ≠ ⊤) :
    I ≤ idealOfVars σ k := by
  rw [← ker_constantCoeff]
  intro p hp
  rw [RingHom.mem_ker]
  by_contra h
  have hc := homogeneousComponent_mem_of_mem hI hp 0
  rw [homogeneousComponent_zero, ← constantCoeff_eq] at hc
  exact hne (I.eq_top_of_isUnit_mem hc ((isUnit_iff_ne_zero.mpr h).map C))

variable {k : Type*} [Field k] {I J : Ideal (MvPolynomial σ k)}

/-- Every irreducible component of a homogeneous cone contains the origin. -/
theorem le_idealOfVars_of_mem_minimalPrimes (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    (hJ : J ∈ I.minimalPrimes) : J ≤ idealOfVars σ k := by
  -- The homogeneous core of J is a prime between I and J.
  have h : J.IsHomogeneous (homogeneousSubmodule σ k) := by
    rw [IsHomogeneous.iff_eq]
    exact le_antisymm (J.toIdeal_homogeneousCore_le _) (hJ.2
      ⟨hJ.isPrime.homogeneousCore,
        hI.toIdeal_homogeneousCore_eq_self.symm.trans_le (homogeneousCore_mono _ hJ.le)⟩
      (J.toIdeal_homogeneousCore_le _))
  exact h.le_idealOfVars hJ.isPrime.ne_top

variable [Finite σ]

open PrimeSpectrum in
/-- A cone and an irreducible closed set through its vertex satisfy the affine dimension
inequality, even if the cone is reducible or has components of different dimensions. -/
theorem ringKrullDim_quotient_add_le_of_le_idealOfVars
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) [hJ : J.IsPrime] (h0 : J ≤ idealOfVars σ k) :
    ringKrullDim (MvPolynomial σ k ⧸ I) + ringKrullDim (MvPolynomial σ k ⧸ J) ≤
      ringKrullDim (MvPolynomial σ k ⧸ (I ⊔ J)) + Nat.card σ := by
  rw [← I.topologicalKrullDim_zeroLocus, ← J.topologicalKrullDim_zeroLocus,
    ← Ideal.topologicalKrullDim_zeroLocus, PrimeSpectrum.zeroLocus_sup]
  refine TauCeti.topologicalKrullDim_add_le_of_forall_irreducibleComponents_inter_nonempty
    (isClosed_zeroLocus _) ((isIrreducible_zeroLocus_iff_of_radical _ hJ.isRadical).mpr hJ)
    (isClosed_zeroLocus _) ?_
  intro C hC
  have hP := (vanishingIdeal_image_mem_minimalPrimes_iff (I := I) rfl (C := C)).mpr
    (by rwa [(isClosed_of_mem_irreducibleComponents C hC).closure_eq])
  refine ⟨⟨idealOfVars σ k, inferInstance⟩, ?_, h0⟩
  have hc := (isClosed_zeroLocus _).isClosedMap_subtypeVal _
    (isClosed_of_mem_irreducibleComponents C hC)
  rw [← hc.closure_eq, ← zeroLocus_vanishingIdeal_eq_closure]
  exact hI.le_idealOfVars_of_mem_minimalPrimes hP

/-- If the diagonal `a ↦ a ∘ f` meets a cone only at zero over an algebraically closed
extension, the dimension of the cone is at most the codimension of the diagonal. -/
theorem ringKrullDim_quotient_add_le_of_diagonal (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    {τ K : Type*} [Field K] [Algebra k K] [IsAlgClosed K] (f : σ → τ)
    (h : ∀ a : τ → K, a ∘ f ∈ zeroLocus K I → a = 0) :
    ringKrullDim (MvPolynomial σ k ⧸ I) + Nat.card τ ≤ (Nat.card σ : WithBot ℕ∞) := by
  classical
  by_cases htop : I = ⊤
  · simp [htop, ringKrullDim_eq_bot_of_subsingleton]
  -- Otherwise every coordinate must occur, since an unused one could be set to one.
  have hf : Function.Surjective f := by
    intro j
    by_contra hj
    let a := Function.update (0 : τ → K) j 1
    have ha : a ∘ f = 0 := funext fun i ↦ Function.update_of_ne (fun e ↦ hj ⟨i, e⟩) _ _
    have hz : a ∘ f ∈ zeroLocus K I := by
      rw [ha]
      intro p hp
      have hp0 := hI.le_idealOfVars htop hp
      rw [← ker_constantCoeff, RingHom.mem_ker] at hp0
      rw [aeval_zero, hp0, map_zero]
    simpa [a] using congrFun (h a hz) j
  have : Finite τ := Finite.of_surjective _ hf
  let J := RingHom.ker (rename (R := k) f : MvPolynomial σ k →+* MvPolynomial τ k)
  have : J.IsPrime := RingHom.ker_isPrime _
  have hJ : J ≤ idealOfVars σ k := by
    rw [← ker_constantCoeff]
    intro p hp
    rw [RingHom.mem_ker, ← constantCoeff_rename f]
    exact (congrArg constantCoeff (RingHom.mem_ker.mp hp)).trans (map_zero _)
  have hd := hI.ringKrullDim_quotient_add_le_of_le_idealOfVars hJ
  -- The Nullstellensatz makes the scheme-theoretic intersection zero-dimensional.
  have hle : idealOfVars σ k ≤ (I ⊔ J).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩ x hx
    have he : x.FactorsThrough f := by
      intro u v huv
      have hp : X u - X v ∈ J := by simp [J, RingHom.mem_ker, huv]
      simpa [sub_eq_zero] using hx _ (Ideal.mem_sup_right hp)
    obtain ⟨a, rfl⟩ := (Function.factorsThrough_iff _).mp he
    rw [aeval_X, h a (zeroLocus_anti_mono le_sup_left hx)]
    rfl
  let := Ideal.Quotient.field (idealOfVars σ k)
  have hdim := TauCeti.ringKrullDim_quotient_le_of_le_radical hle
  rw [ringKrullDim_eq_zero_of_field] at hdim
  let e := Ideal.quotientKerAlgEquivOfSurjective (rename_surjective (R := k) f hf)
  rw [e.toRingEquiv.ringKrullDim, ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add] at hd
  simpa only [zero_add] using hd.trans (add_le_add_left hdim _)

end Ideal.IsHomogeneous
