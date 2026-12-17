/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PPow
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum

/-!
# Characteristic-`p` iterates of de Rham Lie derivatives

In exponential characteristic `p`, the `p`-th iterate of a derivation on an associative algebra is
again a derivation (by the iterated Leibniz rule and vanishing of intermediate binomial
coefficients). Applied to `Derivation.deRhamLieDeriv` on `ExteriorAlgebra S Ω[S⁄R]`, this yields
the characteristic-`p` identity

```
(δ.pPow p).deRhamLieDeriv hδp = (δ.deRhamLieDeriv hδ) ^ p
```

whenever `δ.pPow p` also satisfies the Kähler lift condition, and in particular for the `p`-th power
`Derivation.Compatible.pPow p P` of any compatible derivation pair `P : Derivation.couple k R S`
when `[ExpChar R p]` and `[ExpChar S p]`.

## Main definitions

* `Derivation.Compatible.pPow`: the `p`-th power `(P.val.1.pPow p, P.val.2.pPow p)` of a
  compatible derivation pair in exponential characteristic `p`.

## Main results

* `TauCeti.derivationLieAlgebra.iterate_apply_mul`: iterated Leibniz rule for derivations of an
  associative algebra.
* `TauCeti.pow_mem_derivationLieAlgebra_of_prime`: the `p`-th power of a derivation of an
  associative algebra annihilated by a prime `p` is again a derivation.
* `Derivation.Compatible.iterate_apply`: iterates of a compatible derivation pair intertwine
  `algebraMap R S`.
* `Derivation.deRhamLieDeriv_pPow`: `(δ.pPow p).deRhamLieDeriv hδp = (δ.deRhamLieDeriv hδ) ^ p`
  in exponential characteristic `p`.
* `Derivation.Compatible.deRhamLieDeriv_pPow`: specialization to `Compatible.pPow p P`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (p-curvature and the Hodge
  filtration)*, (3.4.2.3).
-/

public section

open TauCeti.KaehlerDeRham

namespace TauCeti

/-- **Iterated Leibniz rule** for an `R`-derivation of an associative algebra `A`. -/
theorem derivationLieAlgebra.iterate_apply_mul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {D : Module.End R A} (hD : D ∈ derivationLieAlgebra R A) (n : ℕ) (x y : A) :
    D^[n] (x * y) = ∑ i ∈ Finset.range (n + 1), (n.choose i) • (D^[i] x * D^[n - i] y) := by
  have hleib := mem_derivationLieAlgebra.mp hD
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp_rw [map_nsmul, hleib, smul_add, Finset.sum_add_distrib]
    have h₁ : ∑ i ∈ Finset.range (n + 1), n.choose i • (D (D^[i] x) * D^[n - i] y) =
        ∑ i ∈ Finset.range (n + 1), n.choose i • (D^[i + 1] x * D^[n + 1 - (i + 1)] y) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Function.iterate_succ_apply' D, Nat.add_sub_add_right]
    have h₂ : ∑ i ∈ Finset.range (n + 1), n.choose i • (D^[i] x * D (D^[n - i] y)) =
        ∑ i ∈ Finset.range (n + 1), n.choose i • (D^[i] x * D^[n + 1 - i] y) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [← Function.iterate_succ_apply' D, Nat.sub_add_comm hle]
    rw [h₁, h₂, Finset.sum_range_succ (n := n), Finset.sum_range_succ']
    rw [Finset.sum_range_succ (f := fun i ↦ (n + 1).choose i • (D^[i] x * D^[n + 1 - i] y)),
      Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero, one_smul,
      Function.iterate_zero, id_eq]
    have hmid :
        (∑ i ∈ Finset.range n, n.choose i • (D^[i + 1] x * D^[n + 1 - (i + 1)] y)) +
          ∑ i ∈ Finset.range n, n.choose (i + 1) • (D^[i + 1] x * D^[n + 1 - (i + 1)] y) =
        ∑ i ∈ Finset.range n, (n + 1).choose (i + 1) • (D^[i + 1] x * D^[n + 1 - (i + 1)] y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.choose_succ_succ, add_smul, add_comm]
    rw [← hmid]
    abel

/-- The `p`-th power of an `R`-derivation of an associative algebra `A` annihilated by a prime `p`
is again an `R`-derivation. -/
theorem pow_mem_derivationLieAlgebra_of_prime {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {D : Module.End R A} (hD : D ∈ derivationLieAlgebra R A) {p : ℕ} (hp : p.Prime)
    (hchar : ∀ a : A, p • a = 0) :
    D ^ p ∈ derivationLieAlgebra R A := by
  refine mem_derivationLieAlgebra.mpr fun x y ↦ ?_
  have hpow : ∀ (n : ℕ) (a : A), (D ^ n) a = D^[n] a := fun n a ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', _root_.mul_apply_eq_comp, ih, Function.iterate_succ_apply']
  rw [hpow, hpow, hpow, derivationLieAlgebra.iterate_apply_mul hD p x y,
    Finset.sum_range_succ]
  have hmid : ∑ i ∈ Finset.range (p - 1),
      p.choose (i + 1) • (D^[i + 1] x * D^[p - (i + 1)] y) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_pos : 0 < i + 1 := Nat.succ_pos i
    have hi_lt : i + 1 < p := by
      have := Finset.mem_range.mp hi
      omega
    obtain ⟨k, hk⟩ := hp.dvd_choose_self hi_pos.ne' hi_lt
    rw [hk, mul_comm, mul_nsmul, hchar]
  have hp_pos : 0 < p := hp.pos
  have hrange : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
  have hsum : ∑ i ∈ Finset.range p, p.choose i • (D^[i] x * D^[p - i] y) =
      (∑ i ∈ Finset.range (p - 1), p.choose (i + 1) • (D^[i + 1] x * D^[p - (i + 1)] y)) +
        p.choose 0 • (D^[0] x * D^[p - 0] y) := by
    conv_lhs => arg 1; rw [← hrange]
    exact Finset.sum_range_succ' _ _
  rw [hsum, hmid, zero_add]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero, one_smul,
    Function.iterate_zero, id_eq, add_comm]

end TauCeti

namespace Derivation

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k S] [Algebra R S]

/-- Iterates of a compatible derivation pair intertwine `algebraMap R S`. -/
theorem Compatible.iterate_apply [Algebra k R] [IsScalarTower k R S]
    (P : Derivation.couple k R S) (n : ℕ) (r : R) :
    P.val.1^[n] (algebraMap R S r) = algebraMap R S (P.val.2^[n] r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact Compatible.apply P (P.val.2^[n] r)

/-- The `p`-th power of a compatible derivation pair `P : Derivation.couple k R S` in exponential
characteristic `p`. -/
def Compatible.pPow [Algebra k R] [IsScalarTower k R S] (p : ℕ) [ExpChar R p] [ExpChar S p]
    (P : Derivation.couple k R S) : Derivation.couple k R S :=
  Compatible.mk (P.val.1.pPow p) (P.val.2.pPow p) <| funext fun r ↦ by
    simpa [Derivation.pPow_apply] using Compatible.iterate_apply P p r

/-- The upper derivation of `Compatible.pPow p P` is `P.val.1.pPow p`. -/
@[simp]
theorem Compatible.pPow_fst [Algebra k R] [IsScalarTower k R S] (p : ℕ) [ExpChar R p] [ExpChar S p]
    (P : Derivation.couple k R S) :
    (Compatible.pPow p P).val.1 = P.val.1.pPow p :=
  (rfl)

/-- The base derivation of `Compatible.pPow p P` is `P.val.2.pPow p`. -/
@[simp]
theorem Compatible.pPow_snd [Algebra k R] [IsScalarTower k R S] (p : ℕ) [ExpChar R p] [ExpChar S p]
    (P : Derivation.couple k R S) :
    (Compatible.pPow p P).val.2 = P.val.2.pPow p :=
  (rfl)

private theorem deRhamLieDeriv_pow_algebraMap {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (n : ℕ) (s : S) :
    ((δ.deRhamLieDeriv hδ) ^ n) (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) =
      algebraMap S (ExteriorAlgebra S Ω[S⁄R]) (δ^[n] s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp, ih, deRhamLieDeriv_algebraMap,
      Function.iterate_succ_apply']

private theorem extDeriv_deRhamLieDeriv_pow {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (n : ℕ)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    extDeriv R S (((δ.deRhamLieDeriv hδ) ^ n) x) =
      ((δ.deRhamLieDeriv hδ) ^ n) (extDeriv R S x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, extDeriv_deRhamLieDeriv, ih]

/-- **Characteristic-`p` iterate identity for de Rham Lie derivatives (`L_{δ^[p]} = L_δ^p`)**:
in exponential characteristic `p`, if both `δ` and `δ.pPow p` satisfy the Kähler lift condition,
then the de Rham Lie derivative along `δ.pPow p` equals the `p`-th power of `δ.deRhamLieDeriv`. -/
theorem deRhamLieDeriv_pPow (p : ℕ) [hS : ExpChar S p] {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (hδp : ∀ r : R, KaehlerDifferential.D R S (δ.pPow p (algebraMap R S r)) = 0) :
    (δ.pPow p).deRhamLieDeriv hδp = (δ.deRhamLieDeriv hδ) ^ p := by
  cases hS with
  | zero =>
    rw [pow_one]
    exact deRhamLieDeriv_congr hδp hδ (pPow_one δ)
  | prime hp =>
    have : ExpChar S p := ExpChar.prime hp
    have hchar : ∀ a : ExteriorAlgebra S Ω[S⁄R], p • a = 0 := fun a ↦ by
      rw [← Nat.cast_smul_eq_nsmul S, CharP.cast_eq_zero S p, zero_smul]
    symm
    refine deRhamLieDeriv_unique (δ.pPow p) hδp
      (TauCeti.pow_mem_derivationLieAlgebra_of_prime
        (δ.deRhamLieDeriv_mem_derivationLieAlgebra hδ) hp hchar)
      (fun s ↦ by rw [deRhamLieDeriv_pow_algebraMap, Derivation.pPow_apply])
      (fun s ↦ extDeriv_deRhamLieDeriv_pow hδ p _)

/-- For a compatible derivation pair `P : Derivation.couple k R S` in exponential characteristic
`p`, the de Rham Lie derivative along `Compatible.pPow p P` equals the `p`-th power of the de Rham
Lie derivative along `P`. -/
theorem Compatible.deRhamLieDeriv_pPow [Algebra k R] [IsScalarTower k R S] (p : ℕ)
    [ExpChar R p] [ExpChar S p] (P : Derivation.couple k R S) :
    (Compatible.pPow p P).val.1.deRhamLieDeriv
        (Compatible.D_apply_algebraMap_eq_zero (Compatible.pPow p P)) =
      (P.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero P)) ^ p :=
  Derivation.deRhamLieDeriv_pPow p (Compatible.D_apply_algebraMap_eq_zero P)
    (Compatible.D_apply_algebraMap_eq_zero (Compatible.pPow p P))

end Derivation
