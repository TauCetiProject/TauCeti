/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Straight.Classes
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.LocalField
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.Newton.IwahoriWeyl
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Straight.Existence
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.IwahoriWeyl
import TauCeti.RingTheory.Valuation.Discrete.Basic

/-!
# Straight classes and the `σ`-conjugacy classes in `GL_n`

Let `L` be a field with a rank one discrete valuation, and `σ` an endomorphism of `L` which
preserves the valuation, fixes a uniformizer `u`, and has elements of every minimal period. The
Iwahori–Weyl group `ℤ ^ n ⋊ S_n` of `GL_n` acts on itself by conjugation, and lifting its elements
to monomial matrices gives the map `TauCeti.GeneralLinear.mapIwahoriWeylLift` to the `σ`-conjugacy
classes in `GL_n(L)`. This file proves that this map is a bijection from the straight classes to
the classes which have a tuple of Newton slopes.

For the completion `Breve E` of the maximal unramified extension of a nonarchimedean local field
`E` and its Frobenius, every class has Newton slopes, by the Dieudonné–Manin classification. So the
straight classes of the Iwahori–Weyl group are in bijection with Kottwitz's set `B(GL_n)`. The
bijection is compatible with the Newton points
(`TauCeti.GeneralLinear.hasNewtonSlopes_mk_iwahoriWeylLift`) and with the Kottwitz invariants
(`MonoidHom.TwistedConjClasses.kottwitzInvariant_mk_iwahoriWeylLift`).

## Main results

* `TauCeti.GeneralLinear.bijOn_mapIwahoriWeylLift_isStraight`: the lifts give a bijection from the
  straight classes to the `σ`-conjugacy classes in `GL_n(L)` which have Newton slopes.
* `TauCeti.MaxUnramifiedCompletion.bijOn_mapIwahoriWeylLift_isStraight`: over `Breve E` they give a
  bijection from the straight classes to `B(GL_n)`.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, Theorem 3.7 (for general reductive groups).
* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220.
-/

public section

open Function Matrix MonoidHom ValuativeRel
open scoped WithZero

namespace TauCeti

universe v

namespace GeneralLinear

variable {n : ℕ} {L : Type*} [Field L] {σ : L →+* L} {u : Lˣ}

/-- **Straight classes and the `σ`-conjugacy classes in `GL_n(L)`.** Let `σ` preserve a rank one
discrete valuation, fix a uniformizer `u`, and have elements of every minimal period. Then the lifts
for `u` give a bijection from the straight classes of the Iwahori–Weyl group of `GL_n` to the
`σ`-conjugacy classes in `GL_n(L)` which have a tuple of Newton slopes. -/
theorem bijOn_mapIwahoriWeylLift_isStraight (hu : σ u = u)
    (hper : ∀ m ≠ 0, ∃ x, minimalPeriod σ x = m)
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀} [v.IsRankOneDiscrete]
    (hv : ∀ x, v (σ x) = v x) (hvu : v.IsUniformizer (u : L)) (b : (diagonalRootDatum.{v} n).Base)
    [DecidableEq (diagonalRootDatum.{v} n).rationalRootSystem.Component] :
    Set.BijOn (mapIwahoriWeylLift.{v} n σ hu)
      {c | c.IsStraight b.iwahoriWeylLength}
      {c | ∃ s : Fin n → ℚ, c.HasNewtonSlopes (u : L) s} := by
  have hvu1 : v u ≠ 1 := hvu.val_lt_one.ne
  let e := diagonalExtendedAffineWeylGroupMulEquiv.{v} n
  refine ⟨?_, ?_, ?_⟩
  · intro c _
    obtain ⟨w, rfl⟩ := TwistedConjClasses.mk_surjective _ c
    obtain ⟨w, rfl⟩ := e.surjective w
    have := (diagonalRootDatum.{v} n).finite_weylGroup_of_base b
    obtain ⟨m, x, hx⟩ := RootPairing.exists_isNormTranslation (σ := .id _) (w := e w) (by simp)
    exact ⟨_, mapIwahoriWeylLift_mk hu w ▸ hasNewtonSlopes_mk_iwahoriWeylLift hu hx⟩
  · intro c hc d hd h
    obtain ⟨w, rfl, hw⟩ := TwistedConjClasses.isStraight_iff.mp hc
    obtain ⟨w', rfl, hw'⟩ := TwistedConjClasses.isStraight_iff.mp hd
    obtain ⟨w, rfl⟩ := e.surjective w
    obtain ⟨w', rfl⟩ := e.surjective w'
    rw [mapIwahoriWeylLift_mk, mapIwahoriWeylLift_mk] at h
    exact (mk_iwahoriWeylLift_eq_mk_iwahoriWeylLift_iff_of_isStraight b hv hu hvu1 hw hw').mp h
  · rintro c ⟨s, hs⟩
    obtain ⟨w, hw⟩ := TwistedConjClasses.exists_hasNewtonSlopes_mk_iwahoriWeylLift
      (ι := Fin n) (u := u) rfl hu (s := s) (by
        obtain ⟨g, rfl⟩ := TwistedConjClasses.mk_surjective _ c
        exact (TwistedConjClasses.hasNewtonSlopes_mk.1 hs).exists_int_card_mul_eq hv hvu)
    obtain ⟨g, hg, hν⟩ := b.exists_isStraight_inclusion_affineWeylGroup_mul (σ := .id _)
      (one_mem _) .one (by simp) (e w)
    obtain ⟨w', hw'⟩ := e.surjective (Subgroup.inclusion
      (diagonalRootDatum.{v} n).affineWeylGroup_le_extendedAffineWeylGroup g * e w)
    rw [← hw'] at hg hν
    refine ⟨_, IsStraight.mk hg, ?_⟩
    rw [mapIwahoriWeylLift_mk,
      (mk_iwahoriWeylLift_eq_mk_iwahoriWeylLift_iff hu hper hv hvu1 b).mpr hν]
    exact hw.eq_of_hasNewtonSlopes hu hper hs

end GeneralLinear

namespace MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- **Straight classes and `B(GL_n)`.** Let `u` be the image in `Breve E` of a uniformizer of `E`.
Then the lifts for `u` give a bijection from the straight classes of the Iwahori–Weyl group of
`GL_n` to the `σ`-conjugacy classes in `GL_n(Breve E)`, for the Frobenius `σ`. -/
theorem bijOn_mapIwahoriWeylLift_isStraight {π : 𝒪[E]} (hπ : Irreducible π) {u : (Breve E)ˣ}
    (hu : (u : Breve E) = algebraMap E (Breve E) π) {n : ℕ}
    (b : (GeneralLinear.diagonalRootDatum.{v} n).Base)
    [DecidableEq (GeneralLinear.diagonalRootDatum.{v} n).rationalRootSystem.Component] :
    Set.BijOn (GeneralLinear.mapIwahoriWeylLift.{v} (u := u) n (frobenius E : Breve E →+* Breve E)
        (by simp [hu]))
      {c | c.IsStraight b.iwahoriWeylLength} Set.univ := by
  have hvu := hu ▸ discreteNormalization_algebraMap_of_irreducible hπ
  have hsurj := Valuation.surjective_of_map_eq_exp_neg_one _ hvu
  have := _root_.Valuation.IsRankOneDiscrete.of_surjective hsurj
  have h : {c : (GeneralLinearGroup.map (n := Fin n)
      (frobenius E : Breve E →+* Breve E)).TwistedConjClasses |
        ∃ s : Fin n → ℚ, c.HasNewtonSlopes (u : Breve E) s} = Set.univ :=
    Set.eq_univ_of_forall fun c ↦ ⟨_, hu ▸ hasNewtonSlopes_newtonVectorEquiv hπ c⟩
  exact h ▸ GeneralLinear.bijOn_mapIwahoriWeylLift_isStraight (u := u) (by simp [hu])
    (fun _ ↦ exists_minimalPeriod_frobenius_eq E) (discreteNormalization_frobenius E)
    (by rwa [Valuation.isUniformizer_iff_discreteNormalization_eq_exp_neg_one,
      Valuation.discreteNormalization_eq_self_of_surjective hsurj]) b

end MaxUnramifiedCompletion

end TauCeti
