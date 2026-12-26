/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.RingTheory.Ideal.Height

/-!
# Jacobian criteria along ring maps

Let `S` be a polynomial algebra over `K` on generators `c : σ → S`, that is, evaluation
`MvPolynomial.aeval c` is bijective, and let `φ : S → L` be a ring map to a domain. For a square
family `P : σ → K[σ]`, if the Jacobian determinant `det (∂ Pᵢ / ∂ Yₖ)`, evaluated at `c`, vanishes
under `φ`, then a nonzero vector `v` in the kernel of the evaluated Jacobian matrix gives the
`K`-derivation `s ↦ ∑ₖ vₖ φ ((∂ s / ∂ Yₖ) (c))` of `S` into `L`, where `s` is written as a
polynomial in the `cₖ`. It kills every `Pᵢ (c)` and is not zero, as it sends `cₖ` to `vₖ`.

So if every `K`-derivation `S → L` vanishing on the `Pᵢ (c)` is zero, the Jacobian of `P` at `c`
is nonzero under `φ` (`TauCeti.algebraMap_aeval_jacobian_ne_zero`). Applied to a residue map
`φ : S → Frac (S ⧸ Q)` it says that the Jacobian lies outside the prime `Q`; this is how the
vanishing of derivations into residue fields, an unramifiedness statement, is turned into a
statement about Jacobians. If this holds at every height-one prime, the Jacobian lies in no
height-one prime of the Noetherian domain `S ≅ K[σ]`, so it is a unit by Krull's principal ideal
theorem (`TauCeti.isUnit_jacobian_of_forall_height_eq_one`).

## Main results

* `TauCeti.algebraMap_aeval_jacobian_ne_zero`: the Jacobian criterion along a ring map to a
  domain.
* `TauCeti.isUnit_jacobian_of_forall_height_eq_one`: the Jacobian is a unit when derivations into
  the residue fields of all height-one primes are detected by the `Pᵢ (c)`.
-/

public section

namespace TauCeti

open MvPolynomial

variable {K S L σ : Type*} [CommRing K] [CommRing S] [Algebra K S] [CommRing L] [IsDomain L]
  [Algebra S L] [Algebra K L] [IsScalarTower K S L] [Fintype σ] [DecidableEq σ]

/-- **The Jacobian criterion along a ring map.** Let `c : σ → S` be polynomial generators of the
`K`-algebra `S`, let `P : σ → K[σ]` be a square family, and let `S → L` be a ring map to a domain.
If every `K`-derivation `S → L` vanishing on the `Pᵢ (c)` is zero, then the Jacobian determinant
of `P`, evaluated at `c`, has nonzero image in `L`. -/
theorem algebraMap_aeval_jacobian_ne_zero {c : σ → S} (hc : Function.Bijective (aeval (R := K) c))
    (P : σ → MvPolynomial σ K)
    (h : ∀ δ : Derivation K S L, (∀ i, δ (aeval c (P i)) = 0) → δ = 0) :
    algebraMap S L (aeval c (jacobian P)) ≠ 0 := by
  intro h0
  rw [aeval_jacobian, RingHom.map_det] at h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  -- The derivation `s ↦ ∑ₖ vₖ φ ((∂ s / ∂ Yₖ) (c))`, with `s` written as a polynomial in `c`.
  let e := AlgEquiv.ofBijective (aeval c) hc
  let d : S →ₗ[K] L := ∑ k, v k • ((IsScalarTower.toAlgHom K S L).toLinearMap ∘ₗ
    (aeval c).toLinearMap ∘ₗ (pderiv k).toLinearMap ∘ₗ e.symm.toLinearMap)
  have hd (q : MvPolynomial σ K) :
      d (aeval c q) = ∑ k, v k * algebraMap S L (aeval c (pderiv k q)) := by
    have hq : e.symm (aeval c q) = q := e.symm_apply_apply q
    simp [d, hq]
  let δ : Derivation K S L := Derivation.mk' d fun a b ↦ by
    obtain ⟨p, rfl⟩ := hc.2 a
    obtain ⟨q, rfl⟩ := hc.2 b
    rw [← map_mul, hd, hd, hd, Algebra.smul_def, Algebra.smul_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    ring
  have hδ (q : MvPolynomial σ K) :
      δ (aeval c q) = ∑ k, v k * algebraMap S L (aeval c (pderiv k q)) :=
    hd q
  -- `δ` kills every `Pᵢ (c)`, the entries of the kernel equation, so it is zero; but `δ cₖ = vₖ`.
  have hδ0 := h δ fun i ↦ by
    simpa [hδ, Matrix.mulVec, dotProduct, mul_comm] using congrFun hv i
  refine hv0 (funext fun k ↦ ?_)
  have := congr($hδ0 (aeval (R := K) c (X k)))
  rw [hδ] at this
  simpa [Pi.single_apply] using this

omit [CommRing L] [IsDomain L] [Algebra S L] [Algebra K L] [IsScalarTower K S L] in
/-- **A Jacobian criterion for units.** Let `c : σ → S` be polynomial generators of the
`K`-algebra `S`, over a Noetherian domain `K`, and let `P : σ → K[σ]` be a square family. If, for
every height-one prime `Q` of `S`, every `K`-derivation of `S` into the fraction field of `S ⧸ Q`
vanishing on the `Pᵢ (c)` is zero, then the Jacobian determinant of `P` is a unit.

By `TauCeti.algebraMap_aeval_jacobian_ne_zero` the Jacobian, evaluated at `c`, lies in no
height-one prime; in the Noetherian domain `S ≅ K[σ]` it is then a unit, by Krull's principal
ideal theorem. -/
theorem isUnit_jacobian_of_forall_height_eq_one [IsDomain K] [IsNoetherianRing K] {c : σ → S}
    (hc : Function.Bijective (aeval (R := K) c)) (P : σ → MvPolynomial σ K)
    (h : ∀ (Q : Ideal S) [Q.IsPrime], Q.height = 1 → ∀ δ : Derivation K S (FractionRing (S ⧸ Q)),
      (∀ i, δ (aeval c (P i)) = 0) → δ = 0) :
    IsUnit (jacobian P) := by
  let e := AlgEquiv.ofBijective _ hc
  have : IsNoetherianRing S := isNoetherianRing_of_ringEquiv _ e.toRingEquiv
  have : IsDomain S := e.symm.toMulEquiv.isDomain
  -- The Jacobian, evaluated at `c`, lies in no height-one prime.
  have hQ (Q : Ideal S) [Q.IsPrime] (hQ : Q.height = 1) : aeval c (jacobian P) ∉ Q := fun hJ ↦ by
    refine algebraMap_aeval_jacobian_ne_zero (L := FractionRing (S ⧸ Q)) hc P (h Q hQ) ?_
    have : algebraMap S (S ⧸ Q) (aeval c (jacobian P)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hJ
    rw [IsScalarTower.algebraMap_apply S (S ⧸ Q), this, map_zero]
  -- It is not zero: otherwise `σ` is nonempty, so `S` is not a field and has a height-one prime.
  have h0 : aeval c (jacobian P) ≠ 0 := by
    intro hJ
    obtain hσ | ⟨⟨k⟩⟩ := isEmpty_or_nonempty σ
    · simp [jacobian_eq_det] at hJ
    have hS : ¬IsField S := fun hS ↦ by
      obtain ⟨b, hb⟩ := hS.mul_inv_cancel ((map_ne_zero_iff _ e.injective).2 (X_ne_zero k))
      exact MvPolynomial.not_isUnit_X (R := K) k
        ((isUnit_map_iff e _).1 (IsUnit.of_mul_eq_one b hb))
    obtain ⟨Q, _, hQ1⟩ := Ideal.exists_isPrime_height_eq_one_of_not_isField hS
    exact hQ Q hQ1 (hJ ▸ Q.zero_mem)
  rw [← isUnit_map_iff e, TauCeti.isUnit_iff_forall_notMem_of_height_le_one]
  intro Q _ hle
  obtain hlt | heq := hle.lt_or_eq
  · rw [Order.lt_one_iff, Ideal.height_eq_zero_iff_eq_bot] at hlt
    rw [hlt, Ideal.mem_bot]
    exact h0
  · exact hQ Q heq

end TauCeti
