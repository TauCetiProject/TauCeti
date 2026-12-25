/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Evaluation
public import TauCeti.RingTheory.Kaehler.Frobenius.Kernel

/-!
# Cartier descent in coordinates: injectivity

Let `A` be an `R`-algebra of prime characteristic `p`, with Frobenius image `A' = R[A ^ p]`. Assume
that `Ω[A⁄R]` has a basis of exact differentials `d (s i)` and that the `s i` generate `A` over
`A'`, as for a polynomial ring. For a connection on an `A`-module `M` and any `A'`-submodule `P` of
horizontal elements, the natural map `A ⊗[A'] P → M` is injective, with neither flatness nor
vanishing of the `p`-curvature assumed.

The connection-free converse (identifying `N` with the kernel of `d ⊗ 1` on `A ⊗[A'] N` and
showing `ker d = A'`) lives in `TauCeti.RingTheory.Kaehler.Frobenius.Kernel`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Theorem 5.1.
-/

public section

namespace TauCeti.ModuleConnection

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] {p : ℕ} [Fact p.Prime] [CharP A p]
  {b : Module.Basis ι A Ω[A⁄R]} {s : ι → A} (hb : ∀ i, KaehlerDifferential.D R A (s i) = b i)
  (hs : Algebra.adjoin (frobeniusImage R A p) (Set.range s) = ⊤)
include hb hs

/-- **Injectivity in Cartier descent**: for a connection on `M` and any `A'`-submodule `P` of
horizontal elements (`∀ m ∈ P, c m = 0`), the natural map `A ⊗[A'] P → M` is injective, provided
`Ω[A⁄R]` has a basis `d (s i)` and the `s i` generate `A` over `A' = frobeniusImage R A p`. The
connection is not assumed flat. In particular, `A'`-linearly independent horizontal elements remain
`A`-linearly independent. -/
theorem liftBaseChange_subtype_injective_of_forall_mem_apply_eq_zero {M : Type*} [AddCommGroup M]
    [Module A M] [Module R M] [IsScalarTower R A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (P : Submodule (frobeniusImage R A p) M) (hP : ∀ m ∈ P, c m = 0) :
    Function.Injective (P.subtype.liftBaseChange A) := by
  classical
  refine liftBaseChange_injective_of_apply_eq_zero (fun i j ↦ ?_) hs
    (E := fun i ↦ (c.evalDerivation (b.dualDerivation i)).toAddMonoidHom)
    (fun i a m ↦ c.evalDerivation_leibniz _ a m) P.injective_subtype
    fun i m ↦ by simp [evalDerivation_eq_contract, contract_apply, hP m m.property]
  rw [b.dualDerivation_apply_of_kaehlerD_eq hb]
  simp [eq_comm]

end TauCeti.ModuleConnection
