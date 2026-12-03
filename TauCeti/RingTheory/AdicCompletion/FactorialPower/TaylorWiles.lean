/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.RingTheory.AdicCompletion.FactorialPower

/-!
# The Taylor–Wiles projector

Let `R` be a commutative ring with an ideal `I`, and let `S` be a commutative `R`-algebra which is
`I`-adically complete with finite quotients `S ⧸ I ^ k • S`; the typical case is a finite algebra
over a complete noetherian local ring `O` with finite residue field, such as a Hecke algebra
at Taylor–Wiles level. Fix a finite set `Q`, and for each `x ∈ Q` an element `V x : S` and a
polynomial `q x : R[X]`. The **Taylor–Wiles projector** is the `I`-adic limit

  `e_Q = lim_n (∏ x ∈ Q, q x (V x)) ^ n !`,

the factorial idempotent (`Ideal.factorialIdempotent`) of `∏ x ∈ Q, q x (V x)`.

In the application, `V x` is the Hecke operator at an auxiliary prime `x`, and the reduction of
`P_x = (X - α_x) * q x` is the characteristic polynomial of a residual Frobenius at `x` with
simple root `α_x`. When every residual eigenvalue of every `V x` is a root of `P_x`, the
projector `e_Q` cuts out the part of the Hecke algebra where `V x` has residual eigenvalue `α_x`
for every `x ∈ Q`. This file proves the ring-theoretic properties behind that:

* `Ideal.isIdempotentElem_taylorWilesProjector`: `e_Q` is idempotent;
* `Ideal.taylorWilesProjector_eq_prod`: `e_Q` is the product over `x ∈ Q` of the factorial
  idempotents of the `q x (V x)`; in particular `e_∅ = 1`;
* `Ideal.taylorWilesProjector_congr`: `e_Q` depends on the polynomials `q x` only through their
  reductions modulo `I`, so it does not depend on the choice of lifts of residual polynomials;
* `Ideal.Quotient.mk_taylorWilesProjector_eq_one_iff`,
  `Ideal.Quotient.mk_taylorWilesProjector_eq_zero_iff`: modulo a prime `𝔭` over `I`, `e_Q` is
  `1` if no `V x` is a root of `q x` modulo `𝔭`, and `0` otherwise;
* `Ideal.Quotient.mk_taylorWilesProjector_eq_one_iff_of_mem`: if moreover every `V x` is a root
  of `(X - a x) * q x` modulo `𝔭`, with `a x` not a root of `q x` modulo `𝔭`, then `e_Q` is `1`
  modulo `𝔭` exactly when `V x ≡ a x` modulo `𝔭` for every `x ∈ Q`;
* `AlgHom.map_taylorWilesProjector`: `e_Q` is natural for algebra homomorphisms between
  commutative algebras, for instance for the surjection of a Hecke algebra onto the commutative
  algebra by which it acts on a single module.

## References

* F. Calegari, D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), §7.1 and §9.3, Conjecture B(5).
* F. Calegari, D. Geraghty, M. Harris, *Bloch–Kato conjectures for automorphic motives*,
  appendix to Duke Math. J. 169 (2020), arXiv:1907.08694v1, §3.1, Theorem 3.2.
-/

public section

open Polynomial

namespace Ideal

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R)

/-- The **Taylor–Wiles projector** `e_Q = lim_n (∏ x ∈ Q, q x (V x)) ^ n !`: the factorial
idempotent of the product over `x ∈ Q` of the values `q x (V x)`. -/
noncomputable def taylorWilesProjector (Q : Finset ι) (q : ι → R[X]) (V : ι → S) : S :=
  I.factorialIdempotent (∏ x ∈ Q, aeval (V x) (q x))

theorem taylorWilesProjector_def (Q : Finset ι) (q : ι → R[X]) (V : ι → S) :
    I.taylorWilesProjector Q q V = I.factorialIdempotent (∏ x ∈ Q, aeval (V x) (q x)) := by
  rw [taylorWilesProjector]

variable {I} {Q : Finset ι} {q : ι → R[X]} {V : ι → S}

/-- The Taylor–Wiles projector of the empty set is `1`. -/
@[simp]
theorem taylorWilesProjector_empty [IsHausdorff I S] :
    I.taylorWilesProjector (∅ : Finset ι) q V = 1 := by
  simp [taylorWilesProjector_def]

variable [∀ k, Finite (S ⧸ (I ^ k • ⊤ : Submodule R S))] [IsAdicComplete I S]

/-- The Taylor–Wiles projector is idempotent. -/
theorem isIdempotentElem_taylorWilesProjector :
    IsIdempotentElem (I.taylorWilesProjector Q q V) :=
  isIdempotentElem_factorialIdempotent _

/-- The Taylor–Wiles projector is the product over `x ∈ Q` of the factorial idempotents of the
values `q x (V x)`. -/
theorem taylorWilesProjector_eq_prod :
    I.taylorWilesProjector Q q V = ∏ x ∈ Q, I.factorialIdempotent (aeval (V x) (q x)) :=
  factorialIdempotent_prod _ _

/-- Adding a point `y` to `Q` multiplies the Taylor–Wiles projector by the factorial idempotent of
`q y (V y)`. -/
theorem taylorWilesProjector_insert [DecidableEq ι] {y : ι} (hy : y ∉ Q) :
    I.taylorWilesProjector (insert y Q) q V =
      I.factorialIdempotent (aeval (V y) (q y)) * I.taylorWilesProjector Q q V := by
  rw [taylorWilesProjector_eq_prod, taylorWilesProjector_eq_prod, Finset.prod_insert hy]

/-- **The Taylor–Wiles projector does not depend on the lifts of the polynomials.** If `q x` and
`q' x` have the same reduction modulo `I` for every `x ∈ Q`, the two Taylor–Wiles projectors
agree. -/
theorem taylorWilesProjector_congr {q' : ι → R[X]}
    (h : ∀ x ∈ Q, (q x).map (Quotient.mk I) = (q' x).map (Quotient.mk I)) :
    I.taylorWilesProjector Q q V = I.taylorWilesProjector Q q' V := by
  refine factorialIdempotent_eq_of_sub_mem_radical (le_radical ?_)
  rw [← Quotient.eq, map_prod, map_prod]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  -- Modulo `I S`, the value `p (V x)` is computed from the reduction of `p` modulo `I`.
  simp only [aeval_def, hom_eval₂, ← quotientMap_comp_mk le_comap_map, ← eval₂_map, h x hx]

/-- **The Taylor–Wiles projector modulo a prime.** Modulo a prime ideal `𝔭` containing the
extension of `I`, the Taylor–Wiles projector is `1` exactly when no `V x` is a root of `q x`
modulo `𝔭`. -/
theorem Quotient.mk_taylorWilesProjector_eq_one_iff (𝔭 : Ideal S) [𝔭.IsPrime]
    (hI : I.map (algebraMap R S) ≤ 𝔭) :
    Quotient.mk 𝔭 (I.taylorWilesProjector Q q V) = 1 ↔ ∀ x ∈ Q, aeval (V x) (q x) ∉ 𝔭 := by
  classical
  rw [taylorWilesProjector_def, Quotient.mk_factorialIdempotent 𝔭 hI, IsPrime.prod_mem_iff]
  split_ifs with h
  · obtain ⟨x, hx, hmem⟩ := h
    exact iff_of_false zero_ne_one fun h' ↦ h' x hx hmem
  · exact iff_of_true rfl fun x hx hmem ↦ h ⟨x, hx, hmem⟩

/-- Modulo a prime ideal `𝔭` containing the extension of `I`, the Taylor–Wiles projector is `0`
exactly when some `V x` is a root of `q x` modulo `𝔭`. -/
theorem Quotient.mk_taylorWilesProjector_eq_zero_iff (𝔭 : Ideal S) [𝔭.IsPrime]
    (hI : I.map (algebraMap R S) ≤ 𝔭) :
    Quotient.mk 𝔭 (I.taylorWilesProjector Q q V) = 0 ↔ ∃ x ∈ Q, aeval (V x) (q x) ∈ 𝔭 := by
  have h := (isIdempotentElem_taylorWilesProjector (I := I) (Q := Q) (q := q) (V := V)).map
    (Quotient.mk 𝔭)
  refine ⟨fun h0 ↦ ?_, fun ⟨x, hx, hmem⟩ ↦ h.eq_zero_or_one.resolve_right fun h1 ↦
    (mk_taylorWilesProjector_eq_one_iff 𝔭 hI).mp h1 x hx hmem⟩
  by_contra hne
  exact zero_ne_one (h0.symm.trans ((mk_taylorWilesProjector_eq_one_iff 𝔭 hI).mpr
    fun x hx hmem ↦ hne ⟨x, hx, hmem⟩))

/-- **The Taylor–Wiles projector selects the eigenvalue `a x`.** Let `𝔭` be a prime ideal
containing the extension of `I` such that, for every `x ∈ Q`, `V x` is a root of
`P_x = (X - a x) * q x` modulo `𝔭` and `a x` is not a root of `q x` modulo `𝔭`. Then the
Taylor–Wiles projector is `1` modulo `𝔭` exactly when `V x ≡ a x` modulo `𝔭` for every `x ∈ Q`,
that is, when `𝔭` contains every `V x - a x`. -/
theorem Quotient.mk_taylorWilesProjector_eq_one_iff_of_mem (𝔭 : Ideal S) [𝔭.IsPrime]
    (hI : I.map (algebraMap R S) ≤ 𝔭) (a : ι → R)
    (hroot : ∀ x ∈ Q, aeval (V x) ((X - C (a x)) * q x) ∈ 𝔭)
    (hsimple : ∀ x ∈ Q, algebraMap R S ((q x).eval (a x)) ∉ 𝔭) :
    Quotient.mk 𝔭 (I.taylorWilesProjector Q q V) = 1 ↔
      ∀ x ∈ Q, V x - algebraMap R S (a x) ∈ 𝔭 := by
  rw [mk_taylorWilesProjector_eq_one_iff 𝔭 hI]
  refine forall₂_congr fun x hx ↦ ⟨fun hq ↦ ?_, fun hV hq ↦ hsimple x hx ?_⟩
  · have h := hroot x hx
    rw [map_mul, map_sub, aeval_X, aeval_C] at h
    exact (IsPrime.mem_or_mem ‹_› h).resolve_right hq
  · -- Modulo `𝔭`, `V x` is `a x`, so `q x (V x)` is `q x (a x)`.
    have key : Quotient.mk 𝔭 (aeval (V x) (q x)) =
        Quotient.mk 𝔭 (algebraMap R S ((q x).eval (a x))) := by
      rw [← aeval_algebraMap_apply_eq_algebraMap_eval, ← Quotient.mkₐ_eq_mk R,
        ← aeval_algHom_apply, ← aeval_algHom_apply, Quotient.mkₐ_eq_mk, Quotient.eq.mpr hV]
    rwa [← Quotient.eq_zero_iff_mem, ← key, Quotient.eq_zero_iff_mem]

/-- **Naturality of the Taylor–Wiles projector.** An algebra homomorphism into an `I`-adically
separated commutative algebra carries the Taylor–Wiles projector of `V` to that of its image. -/
@[simp]
theorem _root_.AlgHom.map_taylorWilesProjector {S' : Type*} [CommRing S'] [Algebra R S']
    [IsHausdorff I S'] (f : S →ₐ[R] S') :
    f (I.taylorWilesProjector Q q V) = I.taylorWilesProjector Q q (f ∘ V) := by
  simp [taylorWilesProjector_def, map_prod, aeval_algHom_apply]

end Ideal
