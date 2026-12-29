/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import TauCeti.RingTheory.TraceFunctional.Radical
import Mathlib.RingTheory.Artinian.Module
import TauCeti.Algebra.Algebra.Pi
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import TauCeti.RingTheory.TraceFunctional.SquareNonneg

/-!
# Finite formally real algebras and positive functionals of finite rank

Let `R` be a real closed field, such as `ℝ`. A finite-dimensional commutative `R`-algebra that is
formally real is a product of copies of `R`. Consequently a functional `L` on a commutative
`R`-algebra `A` that is nonnegative on squares, and whose trace radical `N` (the ideal
`LinearMap.traceRadical` of the `a` with `L (a * b) = 0` for every `b`) has finite codimension `r`,
is a combination with positive weights of exactly `r` characters `A →ₐ[R] R`, namely of all those
that vanish on `N`.

## Main results

* `IsFormallyReal.nonempty_algEquiv_pi`: a finite-dimensional commutative formally real algebra
  over a real closed field `R` is isomorphic to `R ^ m`, with one factor for each maximal ideal.
* `LinearMap.exists_finset_algHom_eq_sum`: a functional nonnegative on squares with trace radical
  of finite codimension `r` is a positive combination of `r` characters.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Theorem 17.29 (p. 433), for polynomial algebras over `ℝ`.
-/

public section

open Module

open scoped TauCeti.RealClosure

variable {R A : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [CommRing A] [Algebra R A]

variable (R A) in
/-- A finite-dimensional commutative formally real algebra over a real closed field `R` is a
product of copies of `R`, one for each maximal ideal. -/
theorem IsFormallyReal.nonempty_algEquiv_pi [Module.Finite R A] [IsFormallyReal A] :
    Nonempty (A ≃ₐ[R] (MaximalSpectrum A → R)) := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  let e := (IsArtinianRing.equivPi A).restrictScalars R
  -- a square root of `-1` in one residue field lifts to `x` with `x ^ 2 + y ^ 2 = 0`, `y ≠ 0`
  have h (m : MaximalSpectrum A) : Nonempty ((A ⧸ m.asIdeal) ≃ₐ[R] R) := by
    let := Ideal.Quotient.field m.asIdeal
    refine (TauCeti.RealClosure.nonempty_algEquiv_or (R := R) (A ⧸ m.asIdeal)).resolve_right ?_
    rintro ⟨f⟩
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : QuadraticAlgebra R (-1) 0) two_pos
    let x := e.symm (Pi.single m (f.symm c))
    let y := e.symm (Pi.single m 1)
    have hxy : y * y + x * x = 0 := by
      rw [← map_mul, ← map_mul, ← map_add, ← Pi.single_mul, ← Pi.single_mul, ← Pi.single_add,
        ← map_mul, ← sq c, hc]
      simp
    have hy := IsFormallyReal.eq_zero_of_mul_self_add (IsSumSq.mul_self x) hxy
    simp [y] at hy
  exact ⟨e.trans (AlgEquiv.piCongrRight fun m ↦ (h m).some)⟩

/-- **Positive functionals of finite rank.** Let `L` be a functional on a commutative algebra `A`
over a real closed field `R`, nonnegative on squares, whose trace radical has finite codimension
`r`. Then exactly `r` characters of `A` vanish on the trace radical, and `L` is a combination of
them with positive weights. -/
theorem LinearMap.exists_finset_algHom_eq_sum (L : A →ₗ[R] R) (hL : ∀ a, 0 ≤ L (a ^ 2))
    [Module.Finite R (A ⧸ L.traceRadical fun x y ↦ by rw [mul_comm])] :
    ∃ s : Finset (A →ₐ[R] R), ∃ w : (A →ₐ[R] R) → R,
      s.card = finrank R (A ⧸ L.traceRadical fun x y ↦ by rw [mul_comm]) ∧ (∀ χ ∈ s, 0 < w χ) ∧
      (s : Set (A →ₐ[R] R)) = {χ | ∀ a ∈ L.traceRadical (fun x y ↦ by rw [mul_comm]), χ a = 0} ∧
      ∀ a, L a = ∑ χ ∈ s, w χ * χ a := by
  classical
  set N := L.traceRadical fun x y ↦ by rw [mul_comm]
  have : IsFormallyReal (A ⧸ N) := N.isReal_iff_isFormallyReal_quotient.1 (isReal_traceRadical hL)
  have : IsArtinianRing (A ⧸ N) := IsArtinianRing.of_finite R _
  have := Fintype.ofFinite (MaximalSpectrum (A ⧸ N))
  obtain ⟨e⟩ := IsFormallyReal.nonempty_algEquiv_pi R (A ⧸ N)
  -- `π : A → R ^ m` is onto with kernel `N`, and `u i` is a lift of the `i`-th idempotent
  let π : A →ₐ[R] (MaximalSpectrum (A ⧸ N) → R) := e.toAlgHom.comp (Ideal.Quotient.mkₐ R N)
  have hπ : Function.Surjective π := e.surjective.comp (Ideal.Quotient.mkₐ_surjective R N)
  have hker (a : A) : π a = 0 ↔ a ∈ N := by simp [π, Ideal.Quotient.eq_zero_iff_mem]
  have hLπ {a b : A} (h : π a = π b) : L a = L b := by
    rw [← sub_eq_zero, ← map_sub]
    exact L.traceRadical_le_ker _ ((hker _).1 (by rw [map_sub, h, sub_self]))
  choose u hu using fun i ↦ hπ (Pi.single i 1)
  let ev (i) : A →ₐ[R] R := (Pi.evalAlgHom R (fun _ ↦ R) i).comp π
  have hev : Function.Injective ev := fun i j h ↦
    Pi.evalAlgHom_injective R _ R ((AlgHom.cancel_right hπ).1 h)
  refine ⟨Finset.univ.map ⟨ev, hev⟩, Function.extend ev (fun i ↦ L (u i)) 0, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ, e.toLinearEquiv.finrank_eq, finrank_fintype_fun_eq_card]
  · simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      forall_exists_index, forall_apply_eq_imp_iff, hev.extend_apply]
    intro i
    rw [hLπ (show π (u i) = π (u i ^ 2) by simp [hu, sq, ← Pi.single_mul])]
    refine (hL (u i)).lt_of_ne' fun h ↦ ?_
    have := (hker _).2 ((mem_traceRadical_iff_map_sq_eq_zero hL).2 h)
    simp [hu] at this
  · ext χ
    simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Function.Embedding.coeFn_mk,
      Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨i, rfl⟩ a ha
      simp [ev, (hker a).2 ha]
    · -- `χ` factors through `A ⧸ N ≃ R ^ m`, whose characters are the coordinates
      obtain ⟨i, hi⟩ := ((Ideal.Quotient.liftₐ N χ h).comp e.symm.toAlgHom).eq_piEvalAlgHom
      refine ⟨i, AlgHom.ext fun a ↦ ?_⟩
      have h₁ : Ideal.Quotient.liftₐ N χ h (Ideal.Quotient.mk N a) = χ a :=
        DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp N χ h) a
      have h₂ := DFunLike.congr_fun hi (π a)
      simp only [π, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h₂
      simpa [ev, π, h₁] using h₂.symm
  · intro a
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk, hev.extend_apply]
    have h : π a = π (∑ i, π a i • u i) := by
      simp only [map_sum, map_smul, hu]
      ext j
      simp [Pi.single_apply]
    rw [hLπ h]
    simp [ev, mul_comm]
