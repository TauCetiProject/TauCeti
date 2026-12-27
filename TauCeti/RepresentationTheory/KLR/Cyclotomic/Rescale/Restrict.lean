/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Rescale.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Restrict.Basic
import TauCeti.RepresentationTheory.KLR.Rescale.Restrict

/-!
# Rescaling and colour restriction of cyclotomic quiver Hecke algebras

Cyclotomic colour restriction along an embedding `f : J ↪ I` commutes with rescaling the dots and
crossings, when the scales on `J` are those on `I` pulled back along `f`.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2, for the rescaling.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the cyclotomic quotients.
-/

public section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I J k : Type*} [CommRing k] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : SymmetrizableDatum I} {B : SymmetrizableDatum J} {P P' : Parameters A k}
  {R R' : Parameters B k} {n : ℕ} {Λ : I → ℕ} {Λ' : J → ℕ} {μ : I → kˣ}
  {κ : ∀ i j : I, i ≠ j → kˣ} {μ' : J → kˣ} {κ' : ∀ i j : J, i ≠ j → kˣ}

/-- Cyclotomic colour restriction commutes with rescaling when the scales match along the
embedding. -/
theorem restrictColors_rescaleAlgEquiv (f : J ↪ I) (hQ : ∀ i j, P.Q (f i) (f j) = R.Q i j)
    (hQ' : ∀ i j, P'.Q (f i) (f j) = R'.Q i j) (hΛ : ∀ j, Λ (f j) = Λ' j)
    (hP : P.rescale μ κ = P') (hR : R.rescale μ' κ' = R') (hμ : ∀ j, μ (f j) = μ' j)
    (hκ : ∀ i j h, κ (f i) (f j) (f.injective.ne h) = κ' i j h)
    (x : CyclotomicQuiverHeckeAlgebra P' n Λ) :
    restrictColors f hQ hΛ (rescaleAlgEquiv hP x) =
      rescaleAlgEquiv hR (restrictColors f hQ' hΛ x) := by
  obtain ⟨a, rfl⟩ := mkAlgHom_surjective x
  simp only [rescaleAlgEquiv_mkAlgHom, restrictColors_mkAlgHom,
    QuiverHeckeAlgebra.restrictColors_rescaleAlgHom f hQ hQ' hP hR hμ hκ]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
