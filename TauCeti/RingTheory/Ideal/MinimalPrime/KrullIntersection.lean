/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite

/-!
# Adic separatedness of a reduced noetherian ring on its irreducible components

Krull's intersection theorem says that a noetherian domain is separated for the `I`-adic topology
of each proper ideal `I`. For a reduced noetherian ring the same property is tested on the
irreducible components: the ring is `I`-adically separated exactly when `V(I)` meets every
irreducible component. One component that misses `V(I)` is enough to destroy separatedness, because
it supports a nonzero element that lies in all powers of `I`. For `I = (t)` the condition says that
`t` is not a unit on any irreducible component.

## Main results

* `Ideal.isHausdorff_iff_forall_sup_ne_top`: a reduced noetherian ring `R` is `I`-adically
  separated if and only if `I ⊔ P ≠ ⊤` for each minimal prime `P`.
* `Ideal.isHausdorff_span_singleton_iff`: for `I = (t)`, the condition is that the image of `t` in
  `R ⧸ P` is not a unit for each minimal prime `P`.

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1986, Theorem 8.10.
-/

public section

namespace Ideal

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsReduced R]

/-- **Krull's intersection theorem on irreducible components.** A reduced noetherian ring is
`I`-adically separated if and only if no minimal prime is comaximal with `I`. -/
theorem isHausdorff_iff_forall_sup_ne_top (I : Ideal R) :
    IsHausdorff I R ↔ ∀ P ∈ minimalPrimes R, I ⊔ P ≠ ⊤ := by
  refine ⟨fun h P hP htop ↦ ?_, fun h ↦ ⟨fun x hx ↦ ?_⟩⟩
  · -- an element `s ∉ P` that kills `P` is fixed by an element `i` of `I`
    obtain ⟨s, hsP, hs⟩ := exists_notMem_forall_mul_eq_zero_of_mem_minimalPrimes
      (minimalPrimes.finite_of_isNoetherianRing R) hP
    obtain ⟨i, hi, p, hp, hip⟩ := Submodule.mem_sup.1 ((eq_top_iff_one _).1 htop)
    have hsi : s * i = s := by rw [← add_zero (s * i), ← hs p hp, ← mul_add, hip, mul_one]
    have hsn (n : ℕ) : s * i ^ n = s := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mul_assoc, ih, hsi]
    have hs0 : s = 0 := h.haus s fun n ↦ by
      rw [SModEq.zero, smul_eq_mul, mul_top, ← hsn n]
      exact mul_mem_left _ _ (pow_mem_pow hi n)
    exact hsP (hs0 ▸ P.zero_mem)
  · -- by Krull's theorem for the domain `R ⧸ P`, the element `x` lies in each minimal prime `P`
    suffices hx' : x ∈ sInf (minimalPrimes R) by
      rwa [minimalPrimes, sInf_minimalPrimes, radical_bot_of_isReduced] at hx'
    refine Submodule.mem_sInf.2 fun (P : Ideal R) hP ↦ ?_
    have : P.IsPrime := hP.1.1
    have hne : I.map (Quotient.mk P) ≠ ⊤ := fun htop ↦ h P hP <| by
      rw [sup_comm, ← comap_map_quotientMk, htop, comap_top]
    rw [← Quotient.eq_zero_iff_mem, ← mem_bot, ← iInf_pow_eq_bot_of_isDomain _ hne,
      Submodule.mem_iInf]
    intro n
    rw [← Ideal.map_pow]
    exact mem_map_of_mem _ (by simpa only [SModEq.zero, smul_eq_mul, mul_top] using hx n)

/-- A reduced noetherian ring is separated for the powers of `t` if and only if `t` is not a unit
modulo any minimal prime. -/
theorem isHausdorff_span_singleton_iff (t : R) :
    IsHausdorff (span {t}) R ↔ ∀ P ∈ minimalPrimes R, ¬ IsUnit (Quotient.mk P t) := by
  rw [isHausdorff_iff_forall_sup_ne_top]
  refine forall₂_congr fun P _ ↦ not_congr ?_
  rw [← span_singleton_eq_top, ← Set.image_singleton, ← map_span, sup_comm,
    ← comap_map_quotientMk, comap_eq_top_iff]

end Ideal
