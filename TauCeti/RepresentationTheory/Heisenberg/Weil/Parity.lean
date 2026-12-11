/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Finite
public import TauCeti.Algebra.Module.EvenFunction
import TauCeti.GroupTheory.SpecificGroups.Heisenberg.HalfForm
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
projective lift or linearization.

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

section Negation

variable {R X Y K E : Type*} [CommRing R] [Invertible (2 : R)]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [CommSemiring K] [AddCommMonoid E] [Module K E]

/-- Parity intertwines a Schrödinger operator with the operator having the opposite space
coordinate, while leaving the central coordinate unchanged. -/
theorem schroedinger_apply_neg (B : X →ₗ[R] Y →ₗ[R] R) (ψ : AddChar R K)
    (p : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    (f : X → E) (z : X) :
    B.schroedinger ψ E p f (-z) =
      B.schroedinger ψ E ⟨p.left, ofAdd (-p.right.toAdd)⟩ (fun u ↦ f (-u)) z := by
  simp [schroedinger_apply, add_comm]

end Negation

section Finite

variable {k X Y K : Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [Finite k] [Finite X] [Field K] [CharZero K] [IsAlgClosed K]
  (B : X →ₗ[k] Y →ₗ[k] k) [B.IsPerfPair] (ψ : AddChar k K) [Invertible (2 : k)]

/-- **Egorov operators commute with parity.** Any invertible operator on the finite Schrödinger
model implementing a linear automorphism of the symplectic space commutes with pullback by
negation. Neither a projective multiplication law nor a normalization of the operator is needed. -/
theorem map_fun_neg_of_schroedinger_intertwines (hψ : ψ ≠ 1)
    (g : (X × Y) ≃ₗ[k] (X × Y)) (A : (X → K) ≃ₗ[K] (X → K))
    (hA : ∀ p f, A (B.schroedinger ψ K p f) = B.schroedinger ψ K
      ⟨p.left, ofAdd (g p.right.toAdd)⟩ (A f)) (f : X → K) :
    A (fun z ↦ f (-z)) = fun z ↦ A f (-z) := by
  let ρ := B.schroedinger ψ K
  let β : BilinForm k (X × Y) := ⅟(2 : k) • (B.polarizedForm - B.polarizedForm.flip)
  let R := LinearEquiv.funCongrLeft K K (LinearEquiv.neg k (M := X)).toEquiv
  let n := BilinForm.isometryGroupToMulAut β
    ⟨LinearEquiv.neg k, mem_isometryGroup_iff.mpr fun x y ↦ by simp⟩
  let φ (p : β.bilinearFactorSet.Extension) : β.bilinearFactorSet.Extension :=
    ⟨p.left, ofAdd (g p.right.toAdd)⟩
  have hRf (f : X → K) : R f = fun z ↦ f (-z) := by
    ext z
    simp [R]
  have hR (p) (f : X → K) : R (ρ p f) = ρ (n p) (R f) := by
    ext z
    simpa only [hRf, ρ, n, BilinForm.isometryGroupToMulAut_apply, LinearEquiv.neg_apply] using
      schroedinger_apply_neg B ψ p f z
  have hcov (p) (f : X → K) : A (ρ p f) = ρ (φ p) (A f) := hA p f
  have hinv (p) (f : X → K) : A.symm (ρ (φ p) f) = ρ p (A.symm f) := by
    apply A.injective
    rw [LinearEquiv.apply_symm_apply, hcov, LinearEquiv.apply_symm_apply]
  have hcomm (p) : φ (n p) = n (φ p) := by
    ext <;> simp [φ, n, BilinForm.isometryGroupToMulAut_apply]
  have := isIrreducible_schroedinger B ψ hψ
  have heq : (A.symm.trans R).trans A = R := by
    apply ρ.eq_of_intertwines_of_trace_eq (σ := ρ.comp n.toMonoidHom)
    · intro p f
      obtain ⟨q, rfl⟩ : ∃ q, φ q = p :=
        ⟨⟨p.left, ofAdd (g.symm p.right.toAdd)⟩, by ext <;> simp [φ]⟩
      simp only [LinearEquiv.trans_apply, hinv, hR, hcov, ← hcomm,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    · exact hR
    · exact trace_conj' (R : Module.End K (X → K)) A
    · have htrace : trace K (X → K) (R : Module.End K (X → K)) = 1 :=
        trace_funLeft_neg K k X (isUnit_of_invertible (2 : k)).ne_zero
      rw [htrace]
      exact one_ne_zero
  have hf := LinearEquiv.congr_fun heq (A f)
  simpa only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hRf] using hf

/-- Every Egorov operator on the finite Schrödinger model commutes with the even projector, so
it preserves the even functions used in the parity-determinant normalization. -/
theorem commute_evenPart_of_schroedinger_intertwines [Invertible (2 : K)] (hψ : ψ ≠ 1)
    (g : (X × Y) ≃ₗ[k] (X × Y)) (A : (X → K) ≃ₗ[K] (X → K))
    (hA : ∀ p f, A (B.schroedinger ψ K p f) = B.schroedinger ψ K
      ⟨p.left, ofAdd (g p.right.toAdd)⟩ (A f)) :
    Commute (A : Module.End K (X → K)) (evenPart K X K) := by
  apply (commute_iff_eq _ _).mpr
  ext f z
  have hneg := congrFun (map_fun_neg_of_schroedinger_intertwines B ψ hψ g A hA f) z
  simp only [mul_apply_eq_comp, evenPart_apply]
  have heven : evenPart K X K f = ⅟(2 : K) • (f + fun z ↦ f (-z)) :=
    funext fun z ↦ evenPart_apply f z
  rw [heven, map_smul, map_add]
  simp only [Pi.smul_apply, Pi.add_apply]
  simpa only [LinearEquiv.coe_toLinearMap] using
    congrArg (fun a : K ↦ ⅟(2 : K) • (A f z + a)) hneg

end Finite

end LinearMap
