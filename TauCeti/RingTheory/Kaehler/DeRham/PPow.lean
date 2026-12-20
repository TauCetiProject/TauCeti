/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PPow
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative

/-!
# Characteristic-`p` iterates of de Rham Lie derivatives

Let `k`, `R`, and `S` be commutative rings with `S` a `k`-algebra and an `R`-algebra, and let
`δ : Derivation k S S` satisfy the Kähler lift condition
`∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0`. In exponential characteristic
`p`, `δ.pPow p` automatically inherits the Kähler lift condition (`D_pPow_algebraMap_eq_zero`),
and its de Rham Lie derivative equals the `p`-th power of `δ.deRhamLieDeriv`:

```
(δ.pPow p).deRhamLieDeriv (D_pPow_algebraMap_eq_zero p hδ) = (δ.deRhamLieDeriv hδ) ^ p
```

## Main results

* `Derivation.D_pPow_algebraMap_eq_zero`: if `δ` satisfies the Kähler lift condition, then so does
  `δ.pPow p`.
* `Derivation.deRhamLieDeriv_pPow`: `(δ.pPow p).deRhamLieDeriv _ = (δ.deRhamLieDeriv hδ) ^ p` in
  exponential characteristic `p`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (p-curvature and the Hodge
  filtration)*, (3.4.2.3).
-/

public section

open TauCeti.KaehlerDeRham

namespace Derivation

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k S] [Algebra R S]

/-- If `δ : Derivation k S S` satisfies the Kähler lift condition, then so does `δ.pPow p` in
exponential characteristic `p`. -/
theorem D_pPow_algebraMap_eq_zero (p : ℕ) [ExpChar S p] {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (r : R) :
    KaehlerDifferential.D R S (δ.pPow p (algebraMap R S r)) = 0 := by
  have hsemi : Function.Semiconj (KaehlerDifferential.D R S) δ (δ.kaehlerLieDeriv hδ) :=
    fun s ↦ (δ.kaehlerLieDeriv_D hδ s).symm
  rw [Derivation.pPow_apply, hsemi.iterate_right p (algebraMap R S r), Derivation.map_algebraMap]
  exact Function.iterate_fixed (map_zero _) p

/-- **Characteristic-`p` iterate identity for de Rham Lie derivatives (`L_{δ^[p]} = L_δ^p`)**:
in exponential characteristic `p`, the de Rham Lie derivative along `δ.pPow p` equals the `p`-th
power of `δ.deRhamLieDeriv`. -/
theorem deRhamLieDeriv_pPow (p : ℕ) [hS : ExpChar S p] {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (δ.pPow p).deRhamLieDeriv (D_pPow_algebraMap_eq_zero p hδ) = (δ.deRhamLieDeriv hδ) ^ p := by
  cases hS with
  | zero =>
    rw [pow_one]
    exact deRhamLieDeriv_congr _ hδ (pPow_one δ)
  | prime hp =>
    have : ExpChar S p := ExpChar.prime hp
    have hchar : ∀ a : ExteriorAlgebra S Ω[S⁄R], p • a = 0 := fun a ↦ by
      rw [← Nat.cast_smul_eq_nsmul S, CharP.cast_eq_zero S p, zero_smul]
    have halg : Function.Semiconj (algebraMap S (ExteriorAlgebra S Ω[S⁄R]))
        δ (δ.deRhamLieDeriv hδ) :=
      fun s ↦ (deRhamLieDeriv_algebraMap δ hδ s).symm
    have hcomm : Function.Commute (extDeriv R S) (δ.deRhamLieDeriv hδ) :=
      fun x ↦ extDeriv_deRhamLieDeriv δ hδ x
    symm
    refine deRhamLieDeriv_unique (δ.pPow p) (D_pPow_algebraMap_eq_zero p hδ)
      (TauCeti.pow_mem_derivationLieAlgebra_of_prime
        (δ.deRhamLieDeriv_mem_derivationLieAlgebra hδ) hp hchar)
      (fun s ↦ by
        rw [pow_apply_eq_iterate, ← halg.iterate_right p s, Derivation.pPow_apply])
      (fun s ↦ by
        rw [pow_apply_eq_iterate, pow_apply_eq_iterate]
        exact hcomm.iterate_right p (algebraMap S _ s))

end Derivation
