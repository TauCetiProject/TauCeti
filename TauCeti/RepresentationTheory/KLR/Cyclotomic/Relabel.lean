/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Basic
public import TauCeti.RepresentationTheory.KLR.Relabel.Basic

/-!
# Relabelling the colours of a cyclotomic quiver Hecke algebra

Let `σ : I ≃ J` be a bijection of colour sets, and let `P` and `P'` be parameter families on
`I` and `J` with `P'.Q (σ i) (σ j) = P.Q i j` for all colours. A weight `Λ'` on `J` with
`Λ' ∘ σ = Λ` gives the isomorphism `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.relabelEquiv` of
cyclotomic quotients `R^Λ(P) ≃ₐ[k] R^Λ'(P')`. It is induced by the relabelling isomorphism
`TauCeti.KLR.QuiverHeckeAlgebra.relabelEquiv` of the quiver Hecke algebras, which sends
`e(i)` to `e(σ ∘ i)` and fixes every dot and crossing.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the cyclotomic quotients.
-/

public section

noncomputable section

namespace TauCeti.KLR

variable {I J k : Type*} [CommRing k]
  {A : SymmetrizableDatum I} {A' : SymmetrizableDatum J}
  {P : Parameters A k} {P' : Parameters A' k} {σ : I ≃ J}

namespace CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {n : ℕ} {Λ : I → ℕ} {Λ' : J → ℕ}

/-- The relabelled first dot satisfies the cyclotomic relation of the relabelled weight. -/
private theorem relabel_cyclotomic (hQ : ∀ i j, P'.Q (σ i) (σ j) = P.Q i j)
    (hΛ : ∀ i, Λ' (σ i) = Λ i) (r : Fin n) (hr : (r : ℕ) = 0) (i : Fin n → I) :
    (mkAlgHom (Λ := Λ')).comp (relabelEquiv σ hQ).toAlgHom (y r) ^ Λ (i r) *
      (mkAlgHom (Λ := Λ')).comp (relabelEquiv σ hQ).toAlgHom (e i) = 0 := by
  simpa [hΛ] using mkAlgHom_y_pow_mul_mkAlgHom_e (Λ := Λ') (P := P') r hr (σ ∘ i)

/-- The isomorphism of cyclotomic quiver Hecke algebras relabelling colours along `σ`, for
weights with `Λ' ∘ σ = Λ`. It is induced by `QuiverHeckeAlgebra.relabelEquiv`. -/
def relabelEquiv (σ : I ≃ J) (hQ : ∀ i j, P'.Q (σ i) (σ j) = P.Q i j)
    (hΛ : ∀ i, Λ' (σ i) = Λ i) :
    CyclotomicQuiverHeckeAlgebra P n Λ ≃ₐ[k] CyclotomicQuiverHeckeAlgebra P' n Λ' :=
  AlgEquiv.ofAlgHom
    (lift (mkAlgHom.comp (QuiverHeckeAlgebra.relabelEquiv σ hQ).toAlgHom)
      (relabel_cyclotomic hQ hΛ))
    (lift (mkAlgHom.comp (QuiverHeckeAlgebra.relabelEquiv σ.symm
        (Parameters.Q_symm_apply hQ)).toAlgHom)
      (relabel_cyclotomic _ fun j => by simpa using (hΛ (σ.symm j)).symm))
    (hom_ext (QuiverHeckeAlgebra.hom_ext (by simp [Function.comp_def]) (by simp) (by simp)))
    (hom_ext (QuiverHeckeAlgebra.hom_ext (by simp [Function.comp_def]) (by simp) (by simp)))

variable (hQ : ∀ i j, P'.Q (σ i) (σ j) = P.Q i j) (hΛ : ∀ i, Λ' (σ i) = Λ i)

/-- The cyclotomic relabelling is computed on representatives by the quiver Hecke
relabelling. -/
@[simp]
theorem relabelEquiv_mkAlgHom (a : QuiverHeckeAlgebra P n) :
    relabelEquiv σ hQ hΛ (mkAlgHom a) = mkAlgHom (QuiverHeckeAlgebra.relabelEquiv σ hQ a) := by
  simp [relabelEquiv]

/-- The inverse of a cyclotomic relabelling is the relabelling along the inverse bijection. -/
@[simp]
theorem relabelEquiv_symm :
    (relabelEquiv σ hQ hΛ).symm =
      relabelEquiv (n := n) σ.symm (Parameters.Q_symm_apply hQ)
        (fun j => by simpa using (hΛ (σ.symm j)).symm) := by
  refine AlgEquiv.coe_toAlgHom_injective (hom_ext (QuiverHeckeAlgebra.hom_ext ?_ ?_ ?_)) <;>
    intro <;> simp [AlgEquiv.symm_apply_eq, Function.comp_def]

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
