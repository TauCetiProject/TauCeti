/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.RingTheory.Isocrystal.DecentBasis

/-!
# Newton slopes of tensor products

Let `Φ` on `V` and `Ψ` on `W` be `σ`-semilinear maps with Newton slopes `s i` and `t j`. The
semilinear map `x ⊗ y ↦ Φ x ⊗ Ψ y` on `V ⊗[L] W` has the Newton slopes `s i + t j`, with
multiplicity (`LinearMap.HasNewtonSlopes.tensorProduct`). This is used to read off the slopes of
a tensor construction from the slopes of its factors.

After the periods of two decent bases are replaced by a common multiple, the pure tensors of the
basis vectors form a decent basis of the tensor product. No classification theorem or valuation
is needed.

## References

* K. S. Kedlaya, *Slope filtrations revisited*, Doc. Math. 10 (2005), Lemma 4.1.2.
-/

public section

open Function Module TensorProduct

namespace LinearMap

variable {L V W : Type*} [Field L] [AddCommGroup V] [Module L V]
  [AddCommGroup W] [Module L W] {σ : L →+* L}
  {Φ : V →ₛₗ[σ] V} {Ψ : W →ₛₗ[σ] W} {Θ : V ⊗[L] W →ₛₗ[σ] V ⊗[L] W}

/-- **Newton slopes of a tensor product.** Let `σ` fix `π ≠ 0`. If `Φ` has slopes `s` and `Ψ` has
slopes `t`, then the semilinear map `x ⊗ y ↦ Φ x ⊗ Ψ y` has the slopes `s i + t j`. -/
theorem HasNewtonSlopes.tensorProduct {ι κ : Type*} {π : L} {s : ι → ℚ} {t : κ → ℚ}
    (hs : Φ.HasNewtonSlopes π s) (ht : Ψ.HasNewtonSlopes π t) (hπ : π ≠ 0) (hσπ : σ π = π)
    (hΘ : ∀ x y, Θ (x ⊗ₜ[L] y) = Φ x ⊗ₜ[L] Ψ y) :
    Θ.HasNewtonSlopes π (fun p : ι × κ => s p.1 + t p.2) := by
  obtain ⟨e, r, a, hr, ha, he⟩ := hs.exists_basis_iterate_mul hσπ
  obtain ⟨f, q, b, hq, hb, hf⟩ := ht.exists_basis_iterate_mul hσπ
  refine hasNewtonSlopes_iff.2 ⟨e.tensorProduct f, r * q, fun p => a p.1 * q + b p.2 * r,
    Nat.mul_pos hr hq, fun p => ?_, fun p => ?_⟩
  · push_cast
    rw [ha, hb]
    ring
  · have h : Semiconj (fun z : V × W => z.1 ⊗ₜ[L] z.2) (Prod.map Φ Ψ) Θ :=
      fun z => (hΘ z.1 z.2).symm
    have hiter := h.iterate_right (r * q) (e p.1, f p.2)
    simp only [Prod.map_iterate, Prod.map_apply] at hiter
    rw [Basis.tensorProduct_apply', ← hiter, he, Nat.mul_comm r q, hf, smul_tmul_smul,
      zpow_add₀ hπ]

end LinearMap
