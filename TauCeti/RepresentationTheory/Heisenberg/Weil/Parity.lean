/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Finite
public import TauCeti.Algebra.Module.EvenFunction
import TauCeti.LinearAlgebra.PerfectPairing.Finite
import TauCeti.LinearAlgebra.Trace.Negation
import TauCeti.RepresentationTheory.Intertwining.Trace

/-!
# Parity commutes with finite Weil operators

Parity on the Schrödinger model is pullback by negation, `R f z = f (-z)`. It implements the
symplectic automorphism `-1`. Any invertible operator with Egorov covariance commutes with parity:
its conjugate of `R` implements the same automorphism, so Schur's lemma makes it a scalar multiple
of `R`; invariance of the trace, which is one, makes that scalar one.

Consequently every such operator commutes with the even projector `TauCeti.evenPart`. This allows
the determinant normalization of the finite Weil representation to use its action on the even
functions. The result applies to each implementing operator separately, before any choice of a
projective lift or linearization. It holds equally for an operator between the Schrödinger models
of two pairings that implements a linear isomorphism of their symplectic spaces: such an operator
carries parity, and hence the even projector, of one model to that of the other
(`LinearMap.conj_evenPart_of_schroedinger_intertwines`). This is what transports the
parity-determinant normalization between polarized models.

## References

* M. Neuhauser, *An explicit construction of the metaplectic representation over a finite field*,
  J. Lie Theory 12 (2002), 15–30, Theorem 4.2.
-/

public section

noncomputable section

open Multiplicative TauCeti
open LinearMap (BilinForm)

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap

section Finite

variable {k X Y X' Y' K : Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
  [Finite k] [Finite X] [Field K] [CharZero K] [IsAlgClosed K]
  (B : X →ₗ[k] Y →ₗ[k] k) [B.IsPerfPair] (ψ : AddChar k K) [Invertible (2 : k)]

/-- **Egorov operators commute with parity.** Any invertible operator from the finite Schrödinger
model of `B` to that of a second pairing `B'`, implementing a linear isomorphism of the symplectic
spaces, carries pullback by negation to pullback by negation. Neither a projective multiplication
law nor a normalization of the operator is needed, and `B'` need not be perfect; for `B' = B` this
says that the operator commutes with parity. -/
theorem map_fun_neg_of_schroedinger_intertwines (hψ : ψ ≠ 1) {B' : X' →ₗ[k] Y' →ₗ[k] k}
    (g : (X × Y) ≃ₗ[k] (X' × Y')) (A : (X → K) ≃ₗ[K] (X' → K))
    (hA : ∀ p f, A (B.schroedinger ψ K p f) = B'.schroedinger ψ K
      ⟨p.left, ofAdd (g p.right.toAdd)⟩ (A f)) (f : X → K) :
    A (fun z ↦ f (-z)) = fun z ↦ A f (-z) := by
  let ρ := B.schroedinger ψ K
  let ρ' := B'.schroedinger ψ K
  let β : BilinForm k (X × Y) := ⅟(2 : k) • (B.polarizedForm - B.polarizedForm.flip)
  let β' : BilinForm k (X' × Y') := ⅟(2 : k) • (B'.polarizedForm - B'.polarizedForm.flip)
  let R := LinearEquiv.funCongrLeft K K (LinearEquiv.neg k (M := X)).toEquiv
  let R' := LinearEquiv.funCongrLeft K K (LinearEquiv.neg k (M := X')).toEquiv
  let n := BilinForm.isometryGroupToMulAut β
    ⟨LinearEquiv.neg k, mem_isometryGroup_iff.mpr fun x y ↦ by simp⟩
  let n' := BilinForm.isometryGroupToMulAut β'
    ⟨LinearEquiv.neg k, mem_isometryGroup_iff.mpr fun x y ↦ by simp⟩
  let φ (p : β.bilinearFactorSet.Extension) : β'.bilinearFactorSet.Extension :=
    ⟨p.left, ofAdd (g p.right.toAdd)⟩
  have hRf (f : X → K) : R f = fun z ↦ f (-z) := by
    ext z
    simp [R]
  have hRf' (f : X' → K) : R' f = fun z ↦ f (-z) := by
    ext z
    simp [R']
  -- Parity implements the automorphism `-1` on both models.
  have hR (p) (f : X → K) : R (ρ p f) = ρ (n p) (R f) := by
    ext z
    simpa only [hRf, ρ, n, BilinForm.isometryGroupToMulAut_apply, LinearEquiv.neg_apply] using
      schroedinger_apply_neg B ψ K p f z
  have hR' (p) (f : X' → K) : R' (ρ' p f) = ρ' (n' p) (R' f) := by
    ext z
    simpa only [hRf', ρ', n', BilinForm.isometryGroupToMulAut_apply, LinearEquiv.neg_apply] using
      schroedinger_apply_neg B' ψ K p f z
  have hcov (p) (f : X → K) : A (ρ p f) = ρ' (φ p) (A f) := hA p f
  have hinv (p) (f : X' → K) : A.symm (ρ' (φ p) f) = ρ p (A.symm f) := by
    apply A.injective
    rw [LinearEquiv.apply_symm_apply, hcov, LinearEquiv.apply_symm_apply]
  have hcomm (p) : n' (φ p) = φ (n p) := by
    ext <;> simp [φ, n, n', BilinForm.isometryGroupToMulAut_apply]
  have h2 : (2 : k) ≠ 0 := (isUnit_of_invertible (2 : k)).ne_zero
  have htr : trace K (X → K) (R : Module.End K (X → K)) = 1 :=
    trace_funLeft_neg K fun x hx ↦ by rwa [← two_smul k, smul_eq_zero_iff_right h2] at hx
  -- `X'` is finite, as `X' × Y'` is in bijection with the finite `X × Y`.
  have := IsPerfPair.finite_right B
  have : Finite X' := (Finite.of_equiv _ g.toEquiv).of_surjective Prod.fst Prod.fst_surjective
  have htr' : trace K (X' → K) (R' : Module.End K (X' → K)) = 1 :=
    trace_funLeft_neg K fun x hx ↦ by rwa [← two_smul k, smul_eq_zero_iff_right h2] at hx
  have := isIrreducible_schroedinger B ψ hψ
  -- The pullback `A⁻¹ R' A` of the parity of `B'` implements `-1` and has the trace of `R`, so it
  -- is `R`.
  have heq : (A.trans R').trans A.symm = R := by
    apply ρ.eq_of_intertwines_of_trace_eq (σ := ρ.comp n.toMonoidHom)
    · intro p f
      simp only [LinearEquiv.trans_apply, hcov, hR', hcomm, hinv, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom]
    · exact hR
    · rw [show (((A.trans R').trans A.symm : (X → K) ≃ₗ[K] (X → K)) : Module.End K (X → K)) =
          A.symm.conj (R' : Module.End K (X' → K)) from LinearMap.ext fun _ ↦ by simp,
        trace_conj', htr, htr']
    · rw [htr]
      exact one_ne_zero
  have hf := congrArg A (LinearEquiv.congr_fun heq f)
  simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hRf, hRf'] using hf.symm

/-- Every Egorov operator on the finite Schrödinger model commutes with the even projector, so
it preserves the even functions used in the parity-determinant normalization. -/
theorem commute_evenPart_of_schroedinger_intertwines [Invertible (2 : K)] (hψ : ψ ≠ 1)
    (g : (X × Y) ≃ₗ[k] (X × Y)) (A : (X → K) ≃ₗ[K] (X → K))
    (hA : ∀ p f, A (B.schroedinger ψ K p f) = B.schroedinger ψ K
      ⟨p.left, ofAdd (g p.right.toAdd)⟩ (A f)) :
    Commute (A : Module.End K (X → K)) (evenPart K X K) := by
  have hc : Commute (funLeft K K (fun x : X ↦ -x)) (A : Module.End K (X → K)) :=
    LinearMap.ext fun f ↦ (map_fun_neg_of_schroedinger_intertwines B ψ hψ g A hA f).symm
  rw [evenPart_def]
  exact (commute_halfOneAdd K hc).symm

/-- An Egorov operator from the finite Schrödinger model of `B` to that of a second pairing `B'`
carries the even projector of `X → K` to that of `X' → K`. -/
theorem conj_evenPart_of_schroedinger_intertwines [Invertible (2 : K)] (hψ : ψ ≠ 1)
    {B' : X' →ₗ[k] Y' →ₗ[k] k} (g : (X × Y) ≃ₗ[k] (X' × Y')) (A : (X → K) ≃ₗ[K] (X' → K))
    (hA : ∀ p f, A (B.schroedinger ψ K p f) = B'.schroedinger ψ K
      ⟨p.left, ofAdd (g p.right.toAdd)⟩ (A f)) :
    A.conj (evenPart K X K) = evenPart K X' K := by
  ext f : 1
  have hf : evenPart K X K (A.symm f) = ⅟(2 : K) • (A.symm f + fun z ↦ A.symm f (-z)) := by
    ext z
    simp
  rw [LinearEquiv.conj_apply_apply, hf, map_smul, map_add,
    map_fun_neg_of_schroedinger_intertwines B ψ hψ g A hA, LinearEquiv.apply_symm_apply]
  ext z
  simp

end Finite

end LinearMap
