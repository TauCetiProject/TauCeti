/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Basic

/-!
# Relabelling the colours of a quiver Hecke algebra

Let `σ : I ≃ J` be a bijection of colour sets, and let `P` and `P'` be parameter families on
`I` and `J` with `P'.Q (σ i) (σ j) = P.Q i j` for all colours. Then
`TauCeti.KLR.QuiverHeckeAlgebra.relabelEquiv` is the isomorphism
`QuiverHeckeAlgebra P n ≃ₐ[k] QuiverHeckeAlgebra P' n` sending `e(i)` to `e(σ ∘ i)` and fixing
every dot and crossing. For `J = I`, the hypothesis holds when `σ` is a symmetry of the
Cartan matrix with `t_(σi σj) = tᵢⱼ` and `s_(σi σj)^(pq) = sᵢⱼ^(pq)`, since the relation
polynomials are built from these data; the resulting automorphisms are the colour symmetries
of the quiver Hecke algebra. They permute the sequence idempotents, sending a sequence of
content `ν` to one of content `σν`.

The hypothesis is only on the relation polynomials `Q`, which determine the braid defects.
It holds over every commutative ring and for all parameters, homogeneous or not.
`QuiverHeckeAlgebra.Relations.relabel` transports generator families satisfying the relations,
so representations of `QuiverHeckeAlgebra P' n` restrict to representations of
`QuiverHeckeAlgebra P n` along the relabelling. A weight `Λ'` on `J` with `Λ' ∘ σ = Λ`
gives the isomorphism `CyclotomicQuiverHeckeAlgebra.relabelEquiv` of cyclotomic quotients.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2, for the relations.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the cyclotomic quotients.
-/

public section

noncomputable section

namespace TauCeti.KLR

variable {I J k : Type*} [CommRing k]
  {A : SymmetrizableDatum I} {A' : SymmetrizableDatum J}
  {P : Parameters A k} {P' : Parameters A' k} {σ : I ≃ J}

/-- The relation polynomials are also matched along the inverse of a colour bijection. -/
theorem Parameters.Q_symm_apply (hQ : ∀ i j, P'.Q (σ i) (σ j) = P.Q i j) (i j : J) :
    P.Q (σ.symm i) (σ.symm j) = P'.Q i j := by
  simpa using (hQ (σ.symm i) (σ.symm j)).symm

namespace QuiverHeckeAlgebra

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

section Relations

variable {n : ℕ} {B : Type*} [Ring B] [Algebra k B]
  {E : (Fin n → J) → B} {Y : Fin n → B} {Ψ : Fin (n - 1) → B}

/-- Generator families satisfying the relations for `P'` give generator families for `P`
by relabelling the sequence idempotents along `σ`. -/
theorem Relations.relabel (σ : I ≃ J) (hQ : ∀ i j, P'.Q (σ i) (σ j) = P.Q i j)
    (h : Relations (P := P') E Y Ψ) : Relations (P := P) (fun i => E (σ ∘ i)) Y Ψ where
  idempotents i j := by
    simpa [(σ.injective.comp_left).eq_iff] using h.idempotents (σ ∘ i) (σ ∘ j)
  sum_idempotents :=
    (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) σ) _ E fun _ => rfl).trans
      h.sum_idempotents
  dot_idempotent r i := h.dot_idempotent r (σ ∘ i)
  crossing_idempotent r i := h.crossing_idempotent r (σ ∘ i)
  dots := h.dots
  distant_dot := h.distant_dot
  distant_crossing := h.distant_crossing
  psi_mul_y r i := by simpa using h.psi_mul_y r (σ ∘ i)
  y_mul_psi r i := by simpa using h.y_mul_psi r (σ ∘ i)
  quadratic r i := by simpa [hQ] using h.quadratic r (σ ∘ i)
  braid hrs i := by simpa [Parameters.braidPolynomial_def, hQ] using h.braid hrs (σ ∘ i)

end Relations

variable {n : ℕ}

/-- The isomorphism of quiver Hecke algebras relabelling colours along `σ`. It sends `e(i)` to
`e(σ ∘ i)` and fixes every dot and crossing. -/
def relabelEquiv (σ : I ≃ J) (hQ : ∀ i j, P'.Q (σ i) (σ j) = P.Q i j) :
    QuiverHeckeAlgebra P n ≃ₐ[k] QuiverHeckeAlgebra P' n :=
  AlgEquiv.ofAlgHom (lift (fun i => e (σ ∘ i)) y psi (relations.relabel σ hQ))
    (lift (fun j => e (σ.symm ∘ j)) y psi
      (relations.relabel σ.symm (Parameters.Q_symm_apply hQ)))
    (by apply hom_ext <;> intro <;> simp [Function.comp_def])
    (by apply hom_ext <;> intro <;> simp [Function.comp_def])

variable (hQ : ∀ i j, P'.Q (σ i) (σ j) = P.Q i j)

@[simp]
theorem relabelEquiv_e (i : Fin n → I) : relabelEquiv σ hQ (e i) = e (σ ∘ i) := by
  simp [relabelEquiv]

@[simp]
theorem relabelEquiv_y (r : Fin n) : relabelEquiv σ hQ (y (P := P) r) = y r := by
  simp [relabelEquiv]

@[simp]
theorem relabelEquiv_psi (r : Fin (n - 1)) :
    relabelEquiv σ hQ (psi (P := P) r) = psi r := by
  simp [relabelEquiv]

/-- The inverse of a relabelling is the relabelling along the inverse bijection. -/
theorem relabelEquiv_symm :
    (relabelEquiv σ hQ).symm =
      relabelEquiv (n := n) σ.symm (Parameters.Q_symm_apply hQ) := by
  refine AlgEquiv.coe_toAlgHom_injective (hom_ext ?_ ?_ ?_) <;> intro <;>
    simp [AlgEquiv.symm_apply_eq, Function.comp_def]

/-- Relabelling along the identity is the identity. -/
@[simp]
theorem relabelEquiv_refl :
    relabelEquiv (n := n) (P := P) (P' := P) (Equiv.refl I) (fun _ _ => by simp) =
      AlgEquiv.refl := by
  refine AlgEquiv.coe_toAlgHom_injective (hom_ext ?_ ?_ ?_) <;> intro <;> simp

/-- Successive relabellings compose to the relabelling along the composite bijection. -/
theorem relabelEquiv_trans {L : Type*} [Fintype L] [DecidableEq L]
    {A'' : SymmetrizableDatum L} {P'' : Parameters A'' k} {τ : J ≃ L}
    (hQ' : ∀ i j, P''.Q (τ i) (τ j) = P'.Q i j) :
    (relabelEquiv (n := n) σ hQ).trans (relabelEquiv τ hQ') =
      relabelEquiv (σ.trans τ) (fun i j => by simpa using (hQ' (σ i) (σ j)).trans (hQ i j)) := by
  refine AlgEquiv.coe_toAlgHom_injective (hom_ext ?_ ?_ ?_) <;> intro <;>
    simp [Function.comp_def]

end QuiverHeckeAlgebra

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
theorem relabelEquiv_symm :
    (relabelEquiv σ hQ hΛ).symm =
      relabelEquiv (n := n) σ.symm (Parameters.Q_symm_apply hQ)
        (fun j => by simpa using (hΛ (σ.symm j)).symm) := by
  refine AlgEquiv.coe_toAlgHom_injective (hom_ext (QuiverHeckeAlgebra.hom_ext ?_ ?_ ?_)) <;>
    intro <;> simp [AlgEquiv.symm_apply_eq, Function.comp_def]

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
