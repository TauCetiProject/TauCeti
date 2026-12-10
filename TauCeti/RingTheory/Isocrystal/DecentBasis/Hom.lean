/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.DecentBasis
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Newton slopes of internal Homs

For bijective semilinear maps `Φ` on `V` and `Ψ` on `W`, the Frobenius on the internal Hom
`V →ₗ[L] W` sends `f` to `Ψ ∘ f ∘ Φ⁻¹`. Its Newton slopes are the differences between the
slopes of `Ψ` and those of `Φ`, with multiplicity. This is the linear algebra underlying the
slope truncation in the rational Dieudonné module of an internal Hom of divisible groups.

The result uses decent bases of the two spaces, with their periods replaced by a common
multiple. The elementary maps between these bases form a decent basis of the internal Hom.
No classification theorem or valuation hypothesis is needed for this computation.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact unitary Shimura
  varieties*, Ann. of Math. 186 (2017), §4.1, Lemma 4.1.8.
-/

public section

open Function Module

namespace LinearMap

variable {L V W : Type*} [Field L] [AddCommGroup V] [Module L V]
  [AddCommGroup W] [Module L W] {σ : L →+* L}
  {Φ : V →ₛₗ[σ] V} {Ψ : W →ₛₗ[σ] W}
  {H : (V →ₗ[L] W) →ₛₗ[σ] (V →ₗ[L] W)}

/-- An elementary map from a source basis vector of exponent `a` to a target basis vector
of exponent `b` has exponent `b - a` in the internal Hom. -/
private theorem iterate_hom_basis {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {π : L} (hπ : π ≠ 0)
    (hH : ∀ f x, H f (Φ x) = Ψ (f x))
    (e : Basis ι L V) (f : Basis κ L W) {n : ℕ} {a : ι → ℤ} {b : κ → ℤ}
    (he : ∀ i, Φ^[n] (e i) = π ^ a i • e i)
    (hf : ∀ j, Ψ^[n] (f j) = π ^ b j • f j) (p : κ × ι) :
    H^[n] (e.linearMap f p) = π ^ (b p.1 - a p.2) • e.linearMap f p := by
  apply e.ext
  intro i
  apply (smul_right_injective _ (zpow_ne_zero (a i) hπ))
  dsimp only
  have hiter (k : ℕ) (g : V →ₗ[L] W) (x : V) :
      (H^[k] g) (Φ^[k] x) = Ψ^[k] (g x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', hH, ih, iterate_succ_apply']
  have h := hiter n (e.linearMap f p) (e i)
  rw [he, map_smul] at h
  rw [h, LinearMap.smul_apply, smul_smul, Basis.linearMap_apply_apply]
  by_cases hi : p.2 = i
  · subst i
    rw [ite_eq_left rfl, hf, ← zpow_add₀ hπ]
    congr 2
    omega
  · simp [hi, iterate_map_zero]

/-- **Newton slopes of an internal Hom.** If `Φ` has slopes `s` and `Ψ` has slopes `t`,
then any semilinear map on `V →ₗ[L] W` compatible with evaluation has slopes `t j - s i`.
For bijective `Φ` and `Ψ` this is the usual Frobenius `f ↦ Ψ ∘ f ∘ Φ⁻¹`.
The indices are ordered as target times source, as in `Module.Basis.linearMap`. -/
theorem HasNewtonSlopes.hom {ι κ : Type*} [Finite ι] [Finite κ] {π : L}
    (hπ : π ≠ 0) (hσπ : σ π = π)
    (hH : ∀ f x, H f (Φ x) = Ψ (f x)) {s : ι → ℚ} {t : κ → ℚ}
    (hs : Φ.HasNewtonSlopes π s) (ht : Ψ.HasNewtonSlopes π t) :
    H.HasNewtonSlopes π (fun p : κ × ι => t p.1 - s p.2) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  obtain ⟨e, r, a, hr, ha, he⟩ := hs.exists_basis_iterate_mul hπ hσπ
  obtain ⟨f, q, b, hq, hb, hf⟩ := ht.exists_basis_iterate_mul hπ hσπ
  refine hasNewtonSlopes_iff.2 ⟨e.linearMap f, r * q, fun p => b p.1 * r - a p.2 * q,
    Nat.mul_pos hr hq, fun p => ?_, fun p => ?_⟩
  · push_cast
    rw [ha, hb]
    ring
  · exact iterate_hom_basis hπ hH e f (he q) (by simpa [Nat.mul_comm q r] using hf r) p

section Equivalences

variable {σ : L ≃+* L}

local instance : RingHomInvPair (σ : L →+* L) (σ.symm : L →+* L) :=
  RingHomInvPair.of_ringEquiv σ

local instance : RingHomInvPair (σ.symm : L →+* L) (σ : L →+* L) :=
  RingHomInvPair.of_ringEquiv_symm σ

/-- The Frobenius `f ↦ Ψ ∘ f ∘ Φ⁻¹` on the internal Hom has all target-minus-source slopes,
with multiplicity. -/
theorem HasNewtonSlopes.arrowCongr {ι κ : Type*} [Finite ι] [Finite κ] {π : L}
    {Φ : V ≃ₛₗ[(σ : L →+* L)] V} {Ψ : W ≃ₛₗ[(σ : L →+* L)] W}
    (hπ : π ≠ 0) (hσπ : σ π = π) {s : ι → ℚ} {t : κ → ℚ}
    (hs : Φ.toLinearMap.HasNewtonSlopes π s) (ht : Ψ.toLinearMap.HasNewtonSlopes π t) :
    (Φ.arrowCongr Ψ : (V →ₗ[L] W) ≃ₛₗ[(σ : L →+* L)] (V →ₗ[L] W)).toLinearMap.HasNewtonSlopes
      π (fun p : κ × ι => t p.1 - s p.2) :=
  hs.hom hπ hσπ (fun f x => by simp) ht

end Equivalences

end LinearMap
