/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Rescale.Basic
public import TauCeti.RepresentationTheory.KLR.Restrict.Basic
import TauCeti.Data.Set.Pi

/-!
# Rescaling and colour restriction of quiver Hecke algebras

Restricting the colours of a quiver Hecke algebra along an embedding `f : J ↪ I` commutes with
rescaling the dots and crossings, when the scales on `J` are those on `I` pulled back along `f`.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
-/

public section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I J k : Type*} [CommRing k] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : SymmetrizableDatum I} {B : SymmetrizableDatum J} {P P' : Parameters A k}
  {R R' : Parameters B k} {n : ℕ} {μ : I → kˣ} {κ : ∀ i j : I, i ≠ j → kˣ}
  {μ' : J → kˣ} {κ' : ∀ i j : J, i ≠ j → kˣ}

/-- Colour restriction commutes with rescaling when the scales match along the embedding. -/
theorem restrictColors_rescaleAlgHom (f : J ↪ I) (hQ : ∀ i j, P.Q (f i) (f j) = R.Q i j)
    (hQ' : ∀ i j, P'.Q (f i) (f j) = R'.Q i j) (hP : P.rescale μ κ = P')
    (hR : R.rescale μ' κ' = R') (hμ : ∀ j, μ (f j) = μ' j)
    (hκ : ∀ i j h, κ (f i) (f j) (f.injective.ne h) = κ' i j h) (a : QuiverHeckeAlgebra P' n) :
    restrictColors f hQ (rescaleAlgHom μ κ hP a) =
      rescaleAlgHom μ' κ' hR (restrictColors f hQ' a) := by
  have hscale (i j : J) : crossingScale μ κ (f i) (f j) = crossingScale μ' κ' i j := by
    by_cases h : i = j
    · simp [h, hμ]
    · rw [crossingScale_of_ne _ _ h, crossingScale_of_ne _ _ (f.injective.ne h), hκ]
  suffices h : (restrictColors f hQ).comp (rescaleAlgHom μ κ hP) =
      (rescaleAlgHom μ' κ' hR).comp (restrictColors (n := n) f hQ') from DFunLike.congr_fun h a
  refine hom_ext (Function.forall_of_comp_of_exists_notMem_range f (fun j ↦ by simp)
    fun i hi ↦ ?_) (fun r ↦ eq_of_forall_mul_e_eq fun j ↦ ?_)
    (fun r ↦ eq_of_forall_mul_e_eq fun j ↦ ?_)
  · have hi' : ∃ r, ∀ x : J, f x ≠ i r := by simpa using hi
    simp [restrictColors_e_eq_zero f hQ hi', restrictColors_e_eq_zero f hQ' hi']
  · have h := congrArg (restrictColors f hQ) (rescaleAlgHom_y_mul_e hP r (f ∘ j))
    have h' := rescaleAlgHom_y_mul_e hR r j
    simp only [map_mul, map_smul, rescaleAlgHom_e, restrictColors_e_comp, restrictColors_y,
      Function.comp_apply, hμ] at h h'
    simpa only [AlgHom.comp_apply, restrictColors_y] using h.trans h'.symm
  · have h := congrArg (restrictColors f hQ) (rescaleAlgHom_psi_mul_e hP r (f ∘ j))
    have h' := rescaleAlgHom_psi_mul_e hR r j
    simp only [map_mul, map_smul, rescaleAlgHom_e, restrictColors_e_comp, restrictColors_psi,
      Function.comp_apply, hscale] at h h'
    simpa only [AlgHom.comp_apply, restrictColors_psi] using h.trans h'.symm

end TauCeti.KLR.QuiverHeckeAlgebra
