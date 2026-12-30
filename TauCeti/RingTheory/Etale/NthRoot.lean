/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Etale.SimultaneousRoots
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Units
import TauCeti.RingTheory.WeilRestriction.Etale

/-!
# Étale-local `n`-th roots of integral units

Let `n` be invertible in a commutative ring `R`, and let `u` be a unit of an `R`-algebra `A`, not
necessarily commutative, such that `u` and `u⁻¹` are integral over `R`. For example `A` may be
finite over `R`, such as a matrix algebra. Then after a faithfully flat étale extension `R → S` of
the base, `u` has an `n`-th root which is a polynomial in `u`
(`TauCeti.exists_faithfullyFlat_etale_aeval_pow_eq`). Such a root commutes with everything that
commutes with `u`, and it is fixed by every involution that fixes `u`. This is what makes the
statement stronger than the existence of a root over a finite étale extension of `R[u]`.

The proof takes a monic polynomial `f` with constant term `1` that annihilates `u`, so that `u` is
the image of the root `x` of `f` in `B = R[X]/(f)`, a unit of a finite free `R`-algebra. The
equation `yⁿ = x` has a root over a finite étale faithfully flat `B`-algebra `C`. The Weil
restriction `S` of `C` along `R → B` is étale and faithfully flat over `R`, and the universal point
of `C` with values in `S ⊗[R] B` gives the root.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, §7.6, for Weil restriction.
-/

public section

open Polynomial TensorProduct

universe u

namespace TauCeti

/-- The case of the root of a monic polynomial `f` with invertible constant term. -/
private theorem exists_faithfullyFlat_etale_aeval_root_pow_eq {R : Type u} [CommRing R] {n : ℕ}
    (hn : IsUnit (n : R)) {f : R[X]} (hf : f.Monic) (hf0 : IsUnit (f.coeff 0)) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.FaithfullyFlat R S)
      (_ : Algebra.Etale R S), ∃ q : S[X],
        aeval (1 ⊗ₜ AdjoinRoot.root f : S ⊗[R] AdjoinRoot f) q ^ n = 1 ⊗ₜ AdjoinRoot.root f := by
  let B := AdjoinRoot f
  cases subsingleton_or_nontrivial B
  · exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, 0,
      (Algebra.TensorProduct.lid R B).injective (Subsingleton.elim _ _)⟩
  have : Module.Finite R B := hf.finite_adjoinRoot
  have : Module.Free R B := hf.free_adjoinRoot
  obtain ⟨x, hx⟩ := AdjoinRoot.isUnit_root_of_isUnit_coeff_zero hf0
  have hnB : IsUnit (n : B) := by simpa using hn.map (algebraMap R B)
  have hn0 : n ≠ 0 := by rintro rfl; simp at hnB
  -- `C` is a finite étale cover of `B` over which `x` has an `n`-th root `y`
  obtain ⟨C, _, _, _, _, _, y, hy⟩ := exists_faithfullyFlat_finite_etale_forall_aeval_eq_zero
    (fun _ : Unit ↦ (X ^ n - Polynomial.C (x : B))) (fun _ ↦ monic_X_pow_sub_C _ hn0)
    (fun _ ↦ separable_X_pow_sub_C_unit x hnB) (fun _ ↦ by simpa using Nat.pos_of_ne_zero hn0)
  replace hy : y () ^ n = algebraMap B C (AdjoinRoot.root f) := by
    simpa [sub_eq_zero, hx] using hy ()
  -- `c` is the image of `y` under the universal point of `C` over the Weil restriction `W`
  let W := Algebra.WeilRestriction R B C
  let c := Algebra.TensorProduct.comm R B W (Algebra.WeilRestriction.universalPoint R B C (y ()))
  have hc : c ^ n = 1 ⊗ₜ AdjoinRoot.root f := by
    rw [← map_pow, ← map_pow, hy, AlgHom.commutes]
    simp
  -- every element of `W ⊗[R] B` is a polynomial in the root of `f`
  have htop := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := W) _
    (AdjoinRoot.adjoinRoot_eq_top (f := f))
  rw [Set.image_singleton, Algebra.adjoin_singleton_eq_range_aeval] at htop
  obtain ⟨q, hq⟩ := AlgHom.range_eq_top _ |>.1 htop c
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, q, hq ▸ hc⟩

/-- Let `n` be invertible in `R`, and let `u` be a unit of an `R`-algebra `A`, not necessarily
commutative, such that `u` and `u⁻¹` are integral over `R`. There are a faithfully flat étale
`R`-algebra `S` and a polynomial `q` over `S` such that `q(1 ⊗ u)` is an `n`-th root of `1 ⊗ u` in
`S ⊗[R] A`. -/
theorem exists_faithfullyFlat_etale_aeval_pow_eq {R : Type u} {A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {n : ℕ} (hn : IsUnit (n : R)) {u : A} (hu : IsUnit u) (hu_int : IsIntegral R u)
    (hu_inv_int : IsIntegral R (↑hu.unit⁻¹ : A)) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.FaithfullyFlat R S)
      (_ : Algebra.Etale R S), ∃ q : S[X], aeval (1 ⊗ₜ u : S ⊗[R] A) q ^ n = 1 ⊗ₜ u := by
  obtain ⟨f, hf, hf0, hfu⟩ :=
    hu.exists_monic_and_coeff_zero_eq_one_and_aeval_eq_zero hu_int hu_inv_int
  obtain ⟨S, _, _, _, _, q, hq⟩ :=
    exists_faithfullyFlat_etale_aeval_root_pow_eq hn hf (hf0 ▸ isUnit_one)
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, q, ?_⟩
  -- transport the root along `R[X]/(f) → A`, `x ↦ u`; `AdjoinRoot.liftAlgHom` does not apply,
  -- since `A` need not be commutative
  let φ : AdjoinRoot f →ₐ[R] A := Ideal.Quotient.liftₐ _ (aeval u) fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [hfu]
  have hφ : φ (AdjoinRoot.root f) = u :=
    (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X u)
  let ψ := Algebra.TensorProduct.map (AlgHom.id S S) φ
  have hψ : ψ (1 ⊗ₜ AdjoinRoot.root f) = 1 ⊗ₜ u := by simp [ψ, hφ]
  rw [← hψ, aeval_algHom_apply, ← map_pow, hq]

end TauCeti
