/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.DaggerAlgebra.IntSubring
public import TauCeti.RingTheory.Dagger.IntegralWashnitzer.Basic

/-!
# The integral Monsky–Washnitzer algebra is the integral subring of `K⟨X⟩†`

Let `K` be a complete nontrivially normed ultrametric field and `W = K⟨X⟩†` the Monsky–Washnitzer
algebra in finitely many variables. Its integral subring `W^int = {f | |f|sup ≤ 1}`
(`TauCeti.Dagger.intSubring`) is the Gauss unit ball of `W`, which is exactly the integral
Monsky–Washnitzer algebra `K°⟨X⟩†` of overconvergent series with coefficients in `K°`.

## Main results

* `TauCeti.Dagger.intWashnitzerAlgebra.range_toWashnitzerAlgebra`: `W^int = K°⟨X⟩†` inside `W`.
* `TauCeti.Dagger.intWashnitzerAlgebra.equivIntSubring`: the induced ring isomorphism
  `K°⟨X⟩† ≃+* W^int`, with `TauCeti.Dagger.intWashnitzerAlgebra.coe_equivIntSubring` and
  `TauCeti.Dagger.intWashnitzerAlgebra.coe_equivIntSubring_symm` describing it and its inverse on
  series.
* `TauCeti.Dagger.intWashnitzerAlgebra.algEquivIntSubalgebra`: the same map as an isomorphism
  `K°⟨X⟩† ≃ₐ[K°] W^int` of `K°`-algebras onto the integral subalgebra.

## References

* K. Kedlaya, *Finiteness of rigid cohomology with coefficients*, Duke Math. J. 134 (2006),
  §3.2.
-/

public section

namespace TauCeti.Dagger.intWashnitzerAlgebra

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (σ : Type*) [Finite σ]

/-- **`W^int = K°⟨X⟩†`.** The integral subring of the Monsky–Washnitzer algebra `W = K⟨X⟩†` is the
integral Monsky–Washnitzer algebra of overconvergent series with coefficients in `K°`. -/
theorem range_toWashnitzerAlgebra :
    (toWashnitzerAlgebra σ K).range = intSubring K (washnitzerAlgebra σ K) := by
  have hle : (intWashnitzerAlgebra σ K : Set (MvPowerSeries σ K)) ⊆ washnitzerAlgebra σ K :=
    intWashnitzerAlgebra_le
  have h : ⇑(toWashnitzerAlgebra σ K) = Set.inclusion hle :=
    funext fun f ↦ Subtype.ext <| (coe_toWashnitzerAlgebra f).trans (Set.coe_inclusion hle f).symm
  rw [← SetLike.coe_set_eq, RingHom.coe_range, h, Set.range_inclusion hle]
  ext f
  exact mem_intWashnitzerAlgebra_iff_norm_le_one.trans
    washnitzerAlgebra.mem_intSubring_iff_norm_le_one.symm

/-- The ring isomorphism `K°⟨X⟩† ≃+* W^int` between the integral Monsky–Washnitzer algebra and the
integral subring of `W = K⟨X⟩†`: the injective inclusion `toWashnitzerAlgebra` is an isomorphism
onto its range, which is `W^int` by `range_toWashnitzerAlgebra`. -/
noncomputable def equivIntSubring :
    intWashnitzerAlgebra σ K ≃+* intSubring K (washnitzerAlgebra σ K) :=
  (RingEquiv.ofBijective (toWashnitzerAlgebra σ K).rangeRestrict
    ⟨RingHom.injective_codRestrict.mpr toWashnitzerAlgebra_injective,
      RingHom.rangeRestrict_surjective _⟩).trans
    (RingEquiv.subringCongr (range_toWashnitzerAlgebra σ))

/-- The isomorphism `K°⟨X⟩† ≃+* W^int` is the inclusion `toWashnitzerAlgebra` on series. -/
@[simp]
theorem coe_equivIntSubring (f : intWashnitzerAlgebra σ K) :
    (equivIntSubring σ f : washnitzerAlgebra σ K) = toWashnitzerAlgebra σ K f := by
  rw [equivIntSubring, RingEquiv.trans_apply, RingEquiv.coe_subringCongr_apply]
  -- The bijectivity proof is stored with its unfolded `∧` type, so `rw`/`simp` cannot match
  -- `RingEquiv.ofBijective_apply`; applying the lemma as a term unifies it.
  exact (congrArg Subtype.val (RingEquiv.ofBijective_apply _ _ f)).trans
    (RingHom.coe_rangeRestrict _ f)

/-- The inverse isomorphism `W^int ≃+* K°⟨X⟩†` does not change the underlying series. -/
@[simp]
theorem coe_equivIntSubring_symm (f : intSubring K (washnitzerAlgebra σ K)) :
    (((equivIntSubring σ).symm f : intWashnitzerAlgebra σ K) : MvPowerSeries σ K) =
      ((f : washnitzerAlgebra σ K) : MvPowerSeries σ K) := by
  rw [← coe_toWashnitzerAlgebra, ← coe_equivIntSubring, RingEquiv.apply_symm_apply]

/-- The `K°`-algebra isomorphism `K°⟨X⟩† ≃ₐ[K°] W^int` between the integral Monsky–Washnitzer
algebra and the integral subalgebra of `W = K⟨X⟩†`: the inclusion of `K°⟨X⟩†` into `W` is an
isomorphism onto `W^int` (`range_toWashnitzerAlgebra`). -/
noncomputable def algEquivIntSubalgebra :
    intWashnitzerAlgebra σ K ≃ₐ[Subring.unitClosedBall K]
      intSubalgebra K (washnitzerAlgebra σ K) :=
  (AlgEquiv.ofInjective (IsScalarTower.toAlgHom (Subring.unitClosedBall K)
    (intWashnitzerAlgebra σ K) (washnitzerAlgebra σ K))
    fun _ _ h ↦ toWashnitzerAlgebra_injective (by simpa using h)).trans <|
    Subalgebra.equivOfEq _ _ <| by
      ext f
      rw [AlgHom.mem_range, mem_intSubalgebra, ← range_toWashnitzerAlgebra, RingHom.mem_range]
      simp

/-- The isomorphism `K°⟨X⟩† ≃ₐ[K°] W^int` is the inclusion `toWashnitzerAlgebra` on series. -/
@[simp]
theorem coe_algEquivIntSubalgebra (f : intWashnitzerAlgebra σ K) :
    (algEquivIntSubalgebra σ f : washnitzerAlgebra σ K) = toWashnitzerAlgebra σ K f := by
  simp only [algEquivIntSubalgebra, AlgEquiv.trans_apply, Subalgebra.equivOfEq_apply]
  -- As for `coe_equivIntSubring`, the injectivity proof is stored with its unfolded type, so
  -- `rw`/`simp` cannot match `AlgEquiv.ofInjective_apply`; applying the lemma as a term unifies it.
  exact (AlgEquiv.ofInjective_apply _ _ f).trans (algebraMap_apply f)

end TauCeti.Dagger.intWashnitzerAlgebra
