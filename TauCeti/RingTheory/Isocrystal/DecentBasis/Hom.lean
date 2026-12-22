/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.DecentBasis
import Mathlib.Tactic.ApplyAt
import TauCeti.LinearAlgebra.Basis.LinearMap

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
  apply HasNewtonSlopes.exists_basis_iterate_mul at hs <;> try assumption
  apply HasNewtonSlopes.exists_basis_iterate_mul at ht <;> try assumption
  obtain ⟨e, r, a, hr, ha, he⟩ := hs
  obtain ⟨f, q, b, hq, hb, hf⟩ := ht
  refine hasNewtonSlopes_iff.2 ⟨e.linearMap f, r * q, fun p => b p.1 * r - a p.2 * q,
    Nat.mul_pos hr hq, fun p => ?_, fun p => ?_⟩
  · push_cast
    rw [ha, hb]
    ring
  · exact iterate_basis_linearMap hπ hH e f (he q) (by simpa [Nat.mul_comm q r] using hf r) p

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
