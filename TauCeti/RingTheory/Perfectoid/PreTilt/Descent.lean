/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.RingHom.Pure
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Descending surjectivity modulo `p`

For a map from a `p`-adically precomplete ring to a `p`-adically separated ring, surjectivity
can be checked modulo `p` after pure base change, in particular after faithfully flat base
change. Indeed, purity detects vanishing in the cokernel modulo `p`. Successive approximation
then lifts surjectivity to the original rings.

This is the descent step for the surjectivity of perfectoidization after adjoining roots,
as in Bhatt and Scholze, *Prisms and prismatic cohomology*, proof of Theorem 7.4.
-/

public section

open TensorProduct

/-- If every element of `C` modulo `p` comes from `D` after a pure base change
`R/(p) → D`, the map `R → C` is surjective. -/
theorem RingHom.surjective_of_isPure_modP {R C : Type*} [CommRing R] [CommRing C]
    (p : ℕ) (i : R →+* C) [IsPrecomplete (Ideal.span {(p : R)}) R]
    [IsHausdorff (Ideal.span {(p : C)}) C] (D : Type*) [CommRing D]
    [Algebra (ModP R p) D] (hD : (algebraMap (ModP R p) D).IsPure)
    (h : letI := (ModP.map p i).toAlgebra
         ∀ c : C, ∃ d : D, (Ideal.Quotient.mk _ c : ModP C p) ⊗ₜ[ModP R p] (1 : D) =
           (1 : ModP C p) ⊗ₜ[ModP R p] d) :
    Function.Surjective i := by
  let := (ModP.map p i).toAlgebra
  have : IsHausdorff ((Ideal.span {(p : R)}).map i) C := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    infer_instance
  apply surjective_of_mk_map_comp_surjective (I := Ideal.span {(p : R)}) i
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  intro y
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨d, hd⟩ := h c
  let U : Submodule (ModP R p) (ModP C p) := 1
  have h1 : U.mkQ 1 = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  have hc : U.mkQ (Ideal.Quotient.mk _ c) = 0 := by
    apply hD.injective_tensorProduct_mk
    apply (TensorProduct.comm _ _ _).injective
    simpa only [mk_apply, comm_tmul, LinearMap.rTensor_tmul, h1, zero_tmul] using
      congrArg (U.mkQ.rTensor D) hd
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp hc
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact ⟨r, (ModP.map_mk p i r).symm.trans hr⟩
