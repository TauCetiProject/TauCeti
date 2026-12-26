/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.RingTheory.Derivation.Basic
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
`φ : S → κ(Q)` it says that the Jacobian lies outside the prime `Q`; this is how the
vanishing of derivations into residue fields, an unramifiedness statement, is turned into a
statement about Jacobians. If this holds at every height-one prime, the Jacobian lies in no
height-one prime of the Noetherian domain `S ≅ K[σ]`, so it is a unit by Krull's principal ideal
theorem (`TauCeti.isUnit_jacobian_of_forall_height_eq_one`).

## Main results

* `TauCeti.algebraMap_aeval_jacobian_ne_zero`: the Jacobian criterion along a ring map to a
  domain.
* `TauCeti.isUnit_jacobian_of_forall_height_eq_one`: the Jacobian is a unit when derivations into
  the residue fields of all height-one primes are detected by the `Pᵢ (c)`.

## References

* For a prior formalization of the criterion along a ring map, by the same kernel vector argument,
  see B. Braams, `lean-POLY` (Apache-2.0), <https://github.com/bjbraams/lean-POLY>, revision
  `460a073`, `POLY/Invariants/ShephardToddJacobian.lean`,
  `POLY.MvPolynomial.aeval_det_pderiv_notMem`. It is stated for ring maps to a field and additive
  maps that satisfy the Leibniz rule; here the target is a domain and the maps are Mathlib's
  `Derivation`s. The passage from height-one primes to units is there part of the proof of
  `POLY.Representation.isUnit_det_pderiv_of_aeval_eq` (`POLY/Invariants/ShephardToddConverse.lean`),
  through an irreducible factor of a Jacobian assumed to be nonzero.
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
  let δ : Derivation K S L :=
    ∑ k, v k • (Algebra.linearMap S L).compDer ((pderiv k).conjAlgEquiv e)
  have hδ (q : MvPolynomial σ K) :
      δ (aeval c q) = ∑ k, v k * algebraMap S L (aeval c (pderiv k q)) := by
    have hq : e.symm (aeval c q) = q := e.symm_apply_apply q
    simp [δ, Derivation.conjAlgEquiv_apply, hq, e]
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
every height-one prime `Q` of `S`, every `K`-derivation of `S` into the residue field of `Q`
vanishing on the `Pᵢ (c)` is zero, then the Jacobian determinant of `P` is a unit. -/
theorem isUnit_jacobian_of_forall_height_eq_one [IsDomain K] [IsNoetherianRing K] {c : σ → S}
    (hc : Function.Bijective (aeval (R := K) c)) (P : σ → MvPolynomial σ K)
    (h : ∀ (Q : Ideal S) [Q.IsPrime], Q.height = 1 → ∀ δ : Derivation K S Q.ResidueField,
      (∀ i, δ (aeval c (P i)) = 0) → δ = 0) :
    IsUnit (jacobian P) := by
  let e := AlgEquiv.ofBijective _ hc
  have : IsNoetherianRing S := isNoetherianRing_of_ringEquiv _ e.toRingEquiv
  have : IsDomain S := e.symm.toMulEquiv.isDomain
  -- The Jacobian, evaluated at `c`, lies in no height-one prime.
  have hQ (Q : Ideal S) [Q.IsPrime] (hQ : Q.height = 1) : aeval c (jacobian P) ∉ Q := fun hJ ↦
    algebraMap_aeval_jacobian_ne_zero hc P (h Q hQ) (Ideal.algebraMap_residueField_eq_zero.2 hJ)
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
