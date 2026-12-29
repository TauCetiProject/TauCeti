/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.QuasiFinite.Basic

import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.ZariskisMainTheorem

/-!
# Quasi-finiteness at isolated points of a fibre

A finite type `R`-algebra `S` is quasi-finite at a prime `Q` lying over `p` when `Q` is isolated
in its fibre `Spec (κ(p) ⊗[R] S)`. This file gives the order-theoretic form of this criterion: if no
other prime over `p` contains `Q` or is contained in `Q`, so that `Q` is a closed and a generic
point of its fibre, then `S` is quasi-finite at `Q`
(`Algebra.QuasiFiniteAt.of_forall_eq_of_under_eq`). The fibre ring is Noetherian and Jacobson, so a
point which is closed and stable under generalization is open in it (Mathlib's
`PrimeSpectrum.isOpen_singleton_tfae_of_isNoetherian_of_isJacobsonRing`), and an open point of
the fibre is quasi-finite by Zariski's main theorem
(`Algebra.QuasiFiniteAt.of_quasiFiniteAt_residueField`).

## References

* [Stacks Project, Lemma 10.122.2](https://stacks.math.columbia.edu/tag/00PK)
-/

public section

namespace Algebra.QuasiFiniteAt

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- A finite type `R`-algebra `S` is quasi-finite at a prime `Q` which is both a closed and a
generic point of its fibre: no other prime over `Q ∩ R` contains `Q` or is contained in it. -/
theorem of_forall_eq_of_under_eq [Algebra.FiniteType R S] (Q : Ideal S) [Q.IsPrime]
    (hmax : ∀ Q' : Ideal S, Q'.IsPrime → Q ≤ Q' → Q'.under R = Q.under R → Q' = Q)
    (hmin : ∀ Q' : Ideal S, Q'.IsPrime → Q' ≤ Q → Q'.under R = Q.under R → Q' = Q) :
    Algebra.QuasiFiniteAt R Q := by
  set p := Q.under R
  let e := PrimeSpectrum.primesOverOrderIsoFiber R S p
  set x := e (Ideal.primesOver.mk p Q)
  have he (y : PrimeSpectrum (p.Fiber S)) : (e.symm y).val = y.asIdeal.comap
      (RingHomClass.toRingHom Algebra.TensorProduct.includeRight) := rfl
  have hx : x.asIdeal.comap (RingHomClass.toRingHom Algebra.TensorProduct.includeRight) = Q := by
    rw [← he, OrderIso.symm_apply_apply]
  have hmem (y : PrimeSpectrum (p.Fiber S)) (h : Q = (e.symm y).val) : y = x := by
    rw [← e.apply_symm_apply y]
    congr 1
    exact Subtype.ext h.symm
  have : IsNoetherianRing (p.Fiber S) := Algebra.FiniteType.isNoetherianRing p.ResidueField _
  have : IsJacobsonRing (p.Fiber S) := isJacobsonRing_of_finiteType (A := p.ResidueField)
  have hunder (y : PrimeSpectrum (p.Fiber S)) : (e.symm y).val.under R = p :=
    (e.symm y).property.2.over.symm
  have hopen : IsOpen {x} := by
    have htfae := PrimeSpectrum.isOpen_singleton_tfae_of_isNoetherian_of_isJacobsonRing x
    have h31 : IsClosed {x} ∧ StableUnderGeneralization {x} → IsOpen {x} := (htfae.out 3 1).mp
    refine h31 ⟨?_, ?_⟩
    · rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal, ← PrimeSpectrum.isMax_iff]
      intro y hy
      have hle : Q ≤ (e.symm y).val := by
        have := e.symm.le_iff_le.mpr hy
        rwa [OrderIso.symm_apply_apply] at this
      exact (hmem y (hmax _ (e.symm y).property.1 hle (hunder y)).symm).le
    · intro a b hba ha
      rw [Set.mem_singleton_iff] at ha ⊢
      subst ha
      have hle : (e.symm b).val ≤ Q := by
        have := e.symm.le_iff_le.mpr ((PrimeSpectrum.le_iff_specializes _ _).mpr hba)
        rwa [OrderIso.symm_apply_apply] at this
      exact hmem b (hmin _ (e.symm b).property.1 hle (hunder b)).symm
  have := Algebra.QuasiFiniteAt.of_isOpen_singleton (R := p.ResidueField) x hopen
  exact .of_quasiFiniteAt_residueField p Q x.asIdeal hx

end Algebra.QuasiFiniteAt
