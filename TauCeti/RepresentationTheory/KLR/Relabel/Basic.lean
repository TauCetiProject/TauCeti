/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Restrict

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
`QuiverHeckeAlgebra P n` along the relabelling. The induced isomorphism of cyclotomic
quotients is in `TauCeti.RepresentationTheory.KLR.Cyclotomic.Relabel`.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2, for the relations.
-/

public section

noncomputable section

namespace TauCeti.KLR

variable {I J k : Type*} [CommRing k]
  {A : SymmetrizableDatum I} {A' : SymmetrizableDatum J}
  {P : Parameters A k} {P' : Parameters A' k} {σ : I ≃ J}

/-- The Cartan matrices are also matched along the inverse of a colour bijection. -/
theorem _root_.TauCeti.SymmetrizableDatum.cartan_symm_apply
    (hA : ∀ i j, A'.cartan (σ i) (σ j) = A.cartan i j) (i j : J) :
    A.cartan (σ.symm i) (σ.symm j) = A'.cartan i j := by
  simpa using (hA (σ.symm i) (σ.symm j)).symm

/-- The symmetrizers are also matched along the inverse of a colour bijection. -/
theorem _root_.TauCeti.SymmetrizableDatum.symmetrizer_symm_apply
    (hd : ∀ i, A'.symmetrizer (σ i) = A.symmetrizer i) (i : J) :
    A.symmetrizer (σ.symm i) = A'.symmetrizer i := by
  simpa using (hd (σ.symm i)).symm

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
    (h : Relations (P := P') E Y Ψ) : Relations (P := P) (fun i => E (σ ∘ i)) Y Ψ := by
  simpa only [Equiv.coe_toEmbedding] using
    h.restrict σ.toEmbedding (by simpa only [Equiv.coe_toEmbedding] using hQ)
      ((Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) σ) _ E fun _ => rfl).trans
        h.sum_idempotents)

end Relations

variable {n : ℕ}

/-- The isomorphism of quiver Hecke algebras relabelling colours along `σ`. It sends `e(i)` to
`e(σ ∘ i)` and fixes every dot and crossing. -/
def relabelEquiv (σ : I ≃ J) (hQ : ∀ i j, P'.Q (σ i) (σ j) = P.Q i j) :
    QuiverHeckeAlgebra P n ≃ₐ[k] QuiverHeckeAlgebra P' n :=
  AlgEquiv.ofAlgHom
    (restrictColors σ.symm.toEmbedding (Parameters.Q_symm_apply hQ))
    (restrictColors σ.toEmbedding hQ)
    (by
      rw [restrictColors_comp_restrictColors]
      have hσ : σ.symm.toEmbedding.trans σ.toEmbedding = Function.Embedding.refl J := by
        ext j
        simp
      simp only [hσ]
      exact restrictColors_refl)
    (by
      rw [restrictColors_comp_restrictColors]
      have hσ : σ.toEmbedding.trans σ.symm.toEmbedding = Function.Embedding.refl I := by
        ext i
        simp
      simp only [hσ]
      exact restrictColors_refl)

variable (hQ : ∀ i j, P'.Q (σ i) (σ j) = P.Q i j)

/-- Relabelling is colour restriction along the inverse bijection. -/
theorem relabelEquiv_toAlgHom :
    (relabelEquiv (n := n) σ hQ).toAlgHom =
      restrictColors σ.symm.toEmbedding (Parameters.Q_symm_apply hQ) := by
  rfl

@[simp]
theorem relabelEquiv_e (i : Fin n → I) : relabelEquiv σ hQ (e i) = e (σ ∘ i) := by
  rw [relabelEquiv, AlgEquiv.ofAlgHom_apply]
  simpa only [Equiv.coe_toEmbedding, Function.comp_def, Equiv.symm_apply_apply] using
    restrictColors_e_comp σ.symm.toEmbedding (Parameters.Q_symm_apply hQ) (σ ∘ i)

@[simp]
theorem relabelEquiv_y (r : Fin n) : relabelEquiv σ hQ (y (P := P) r) = y r := by
  simp [relabelEquiv]

@[simp]
theorem relabelEquiv_psi (r : Fin (n - 1)) :
    relabelEquiv σ hQ (psi (P := P) r) = psi r := by
  simp [relabelEquiv]

/-- The inverse of a relabelling is the relabelling along the inverse bijection. -/
@[simp]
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

end TauCeti.KLR
