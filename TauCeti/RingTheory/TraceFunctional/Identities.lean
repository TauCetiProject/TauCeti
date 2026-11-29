/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TraceFunctional.Radical
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.IntegralNewton
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.LinearIndependent.Evaluation

/-!
# Rank bounds and Newton identities for trace quotients

Vanishing trace-pairing minors of size `d + 1` bound the rank of a tracial form's quotient by `d`.
In particular, if a linear form satisfies every polynomial identity among traces of algebra maps
to matrices of a fixed finite size, it is cyclic and its trace quotient has dimension at most the
square of the matrix size. Evaluation determinants detect independence in the quotient without
requiring the original algebra to be finite-dimensional. Over any commutative scalar ring,
an integral Newton identity on the original algebra descends to its trace quotient.

## Provenance

`LinearMap.rank_quotient_traceRadical_le_of_trace_identities`,
`LinearMap.finite_quotient_traceRadical_of_trace_identities` and
`LinearMap.eval_integralNewtonPolynomial_quotientTrace_eq_zero` adapt
`New.finite_quotient_pairingKernel` and the quotient Newton-vanishing step of
`New.exists_rep_of_trace_identities` in
`src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean` in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC). The formulation for arbitrary algebras is new here.

## References

* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*,
  Duke Math. J. 63 (1991), Theorem 1.
* R. Rouquier, *Caractérisation des caractères et pseudo-caractères*, J. Algebra 180 (1996),
  571–586. https://www.math.ucla.edu/~rouquier/papers.html
-/

public section

open Matrix LinearMap Module Submodule Ideal.Quotient MvPolynomial

namespace LinearMap

/-- A linear form satisfying every polynomial matrix trace identity is cyclic. -/
theorem map_mul_comm_of_trace_identities
    {k A n : Type*} [CommRing k] [Ring A] [Algebra k A] [Fintype n] [DecidableEq n]
    (t : A →ₗ[k] k)
    (h_alg : ∀ B : MvPolynomial A k,
      (∀ ρ : A →ₐ[k] Matrix n n k, eval (fun x ↦ (ρ x).trace) B = 0) → eval t B = 0)
    (x y : A) : t (x * y) = t (y * x) := by
  simpa [Matrix.trace_mul_comm (m := n) (n := n), sub_eq_zero] using
    h_alg (X (x * y - y * x))

private lemma linearIndependent_trace_mul_of_quotient
    {k A ι : Type*} [Field k] [Ring A] [Algebra k A]
    (t : A →ₗ[k] k) (t_comm : ∀ x y, t (x * y) = t (y * x)) (s : ι → A)
    (hs : LinearIndependent k (Ideal.Quotient.mk (t.traceRadical t_comm) ∘ s)) :
    LinearIndependent k fun i y ↦ t (s i * y) := by
  let p := (t.traceRadical t_comm).restrictScalars k
  let f := (LinearMap.mul k A).compr₂ t
  have hp : p = ker f := t.traceRadical_restrictScalars_eq_ker t_comm
  let q := (Submodule.Quotient.restrictScalarsEquiv k (t.traceRadical t_comm)).symm
  let pairing : A ⧸ t.traceRadical t_comm →ₗ[k] (A →ₗ[k] k) :=
    p.liftQ f hp.le ∘ₗ q.toLinearMap
  have pairing_mk (a : A) :
      ⇑(pairing (Ideal.Quotient.mk (t.traceRadical t_comm) a)) = (fun b ↦ t (a * b)) := by
    funext b
    simp only [pairing, q, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ← Ideal.Quotient.mk_eq_mk, Submodule.Quotient.restrictScalarsEquiv_symm_mk,
      Submodule.liftQ_apply, f, LinearMap.compr₂_apply, LinearMap.mul_apply']
  have hker : ker pairing = ⊥ :=
    LinearMap.ker_eq_bot.mpr ((LinearMap.ker_eq_bot.mp (ker_liftQ_eq_bot' p f hp)).comp
      q.injective)
  have h_ltoFun : ker (ltoFun k A k k) = ⊥ := by aesop
  simpa only [Function.comp_def, LinearMap.comp_apply, ltoFun_apply, pairing_mk] using
    (hs.map' pairing hker).map' (ltoFun k A k k) h_ltoFun

/-- Vanishing trace-pairing minors of size `d + 1` bound the rank of the trace quotient by `d`. -/
theorem rank_quotient_traceRadical_le_of_det_eq_zero
    {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (t : A →ₗ[k] k) (t_comm : ∀ x y, t (x * y) = t (y * x)) {d : ℕ}
    (hdet : ∀ s b : Fin (d + 1) → A, Matrix.det (of fun i j ↦ t (s i * b j)) = 0) :
    Module.rank k (A ⧸ t.traceRadical t_comm) ≤ (d : Cardinal) := by
  refine le_of_not_gt fun h_rank ↦ ?_
  have hN : (↑(d + 1) : Cardinal) ≤ Module.rank k (A ⧸ t.traceRadical t_comm) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      Cardinal.natCast_add_one_le_iff.mpr h_rank
  obtain ⟨s, hs⟩ : ∃ s : Fin (d + 1) → A,
      LinearIndependent k (Ideal.Quotient.mk (t.traceRadical t_comm) ∘ s) :=
    mk_surjective.comp_left.exists.mp (le_rank_iff.mp hN)
  apply TauCeti.det_eval_eq_zero_iff_not_linearIndependent.mp (fun b ↦ ?_)
    (linearIndependent_trace_mul_of_quotient t t_comm s hs)
  have htranspose : of (_root_.flip (fun (i : Fin (d + 1)) (y : A) ↦ t (s i * y)) ∘ b) =
      (of fun i j ↦ t (s i * b j))ᵀ := by
    ext i j
    simp only [of_apply, Function.comp_def, Function.flip_def, transpose_apply]
  rw [htranspose, det_transpose]
  exact hdet s b

/-- The rank of an algebra's quotient by the trace radical is at most the square of the matrix
size if the trace satisfies all polynomial trace identities of matrices of that size. -/
theorem rank_quotient_traceRadical_le_of_trace_identities
    {k A n : Type*} [Field k] [Ring A] [Algebra k A] [Fintype n] [DecidableEq n]
    (t : A →ₗ[k] k)
    (h_alg : ∀ B : MvPolynomial A k,
      (∀ ρ : A →ₐ[k] Matrix n n k, eval (fun x ↦ (ρ x).trace) B = 0) → eval t B = 0) :
    Module.rank k (A ⧸ t.traceRadical (t.map_mul_comm_of_trace_identities h_alg)) ≤
      (↑(Fintype.card n * Fintype.card n) : Cardinal) := by
  apply t.rank_quotient_traceRadical_le_of_det_eq_zero
    (t.map_mul_comm_of_trace_identities h_alg)
  intro s b
  let N := Fintype.card n * Fintype.card n + 1
  have h_dep (ρ : A →ₐ[k] Matrix n n k) :
      ¬LinearIndependent k fun (i : Fin N) (A : Matrix n n k) ↦ (ρ (s i) * A).trace := by
    intro h
    let f := pi fun A ↦ traceLinearMap n k k ∘ₗ mulRight k A
    have hf : f ∘ (fun i : Fin N ↦ ρ (s i)) = (fun i A ↦ (ρ (s i) * A).trace) := by
      ext i A
      simp only [Function.comp_def, f, pi_apply, comp_apply, traceLinearMap_apply, mulRight_apply]
    have hlin : LinearIndependent k (f ∘ fun i : Fin N ↦ ρ (s i)) := hf.symm ▸ h
    have hle := (LinearIndependent.of_comp f hlin).fintype_card_le_finrank
    simp only [finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at hle
    omega
  have h_eval (f : A → k) :
      eval f (of fun i j ↦ X (s i * b j) : Matrix (Fin N) (Fin N) _).det =
        (of fun i j ↦ f (s i * b j)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp
  -- The pairing minor is a polynomial identity for all matrix traces.
  rw [← h_eval t]
  refine h_alg _ fun ρ ↦ ?_
  rw [h_eval, ← det_transpose]
  have hminor : (of fun i j ↦ (ρ (s i * b j)).trace)ᵀ =
      of (_root_.flip (fun i (a : Matrix n n k) ↦ (ρ (s i) * a).trace) ∘ (ρ ∘ b)) := by
    ext i j
    simp only [of_apply, transpose_apply, Function.comp_def, Function.flip_def, map_mul]
  rw [hminor]
  exact TauCeti.det_eval_eq_zero_iff_not_linearIndependent.mpr (h_dep ρ) (ρ ∘ b)

/-- An algebra's quotient by the trace radical is finite-dimensional if the trace satisfies
all polynomial trace identities of matrices of a fixed finite size. -/
theorem finite_quotient_traceRadical_of_trace_identities
    {k A n : Type*} [Field k] [Ring A] [Algebra k A] [Fintype n] [DecidableEq n]
    (t : A →ₗ[k] k)
    (h_alg : ∀ B : MvPolynomial A k,
      (∀ ρ : A →ₐ[k] Matrix n n k, eval (fun x ↦ (ρ x).trace) B = 0) → eval t B = 0) :
    Module.Finite k (A ⧸ t.traceRadical (t.map_mul_comm_of_trace_identities h_alg)) :=
  rank_lt_aleph0_iff.mp ((t.rank_quotient_traceRadical_le_of_trace_identities h_alg).trans_lt
    Cardinal.natCast_lt_aleph0)

/-- An integral Newton identity satisfied by every algebra element descends to the trace
quotient. -/
theorem eval_integralNewtonPolynomial_quotientTrace_eq_zero_of_eval_eq_zero
    {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (t : A →ₗ[k] k) (t_comm : ∀ x y, t (x * y) = t (y * x)) {d : ℕ}
    (h : ∀ a : A, eval (fun i : ℕ ↦ t (a ^ i))
      (TauCeti.integralNewtonPolynomial (d + 1) 1) = 0)
    (x : A ⧸ t.traceRadical t_comm) :
    eval (fun i : ℕ ↦ t.quotientTrace t_comm (x ^ i))
      (TauCeti.integralNewtonPolynomial (d + 1) 1) = 0 := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  simpa only [← map_pow, quotientTrace_mk] using h a

/-- Every element of the trace quotient satisfies the integral Newton identity of the given
matrix size when the original trace satisfies all polynomial trace identities of that size. -/
theorem eval_integralNewtonPolynomial_quotientTrace_eq_zero
    {k A n : Type*} [CommRing k] [Ring A] [Algebra k A] [Fintype n] [DecidableEq n]
    (t : A →ₗ[k] k)
    (h_alg : ∀ B : MvPolynomial A k,
      (∀ ρ : A →ₐ[k] Matrix n n k, eval (fun x ↦ (ρ x).trace) B = 0) → eval t B = 0)
    (x : A ⧸ t.traceRadical (t.map_mul_comm_of_trace_identities h_alg)) :
    eval (fun i : ℕ ↦ t.quotientTrace (t.map_mul_comm_of_trace_identities h_alg) (x ^ i))
      (TauCeti.integralNewtonPolynomial (Fintype.card n + 1) 1) = 0 := by
  apply t.eval_integralNewtonPolynomial_quotientTrace_eq_zero_of_eval_eq_zero
    (t.map_mul_comm_of_trace_identities h_alg) (fun a ↦ ?_) x
  have hz : eval t (rename (fun i : ℕ ↦ a ^ i)
      (TauCeti.integralNewtonPolynomial (Fintype.card n + 1) 1)) = 0 := by
    refine h_alg _ fun ρ ↦ ?_
    simpa [eval_rename, Function.comp_def] using
      (ρ a).eval_integralNewtonPolynomial_trace_pow_eq_zero
  simpa only [eval_rename, Function.comp_def] using hz

end LinearMap
