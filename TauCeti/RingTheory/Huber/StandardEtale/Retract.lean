/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.StandardEtale.Basic
import TauCeti.RingTheory.Huber.Henselian.Basic
import TauCeti.RingTheory.Huber.OpenIdeal
import TauCeti.RingTheory.Huber.Pair.PowerBounded
import TauCeti.RingTheory.Huber.UnitGroup
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PowerBounded
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Newton.PowerBounded

/-!
# Standard étale algebras as retracts

Let `(C, C⁺)` be a standard étale algebra over a complete Hausdorff Tate pair `(A, A⁺)`, presented
by `π : A⟨T₁, …, T_N⟩ → C` with equations `F₁, …, F_N`. Here `C` is the closed locus
`F₁ = ⋯ = F_N = 0` of the polydisc, and `π` extends to the neighbourhoods `|Fᵢ| ≤ |ϖ ^ e|` of it.
This file shows that `C` is a retract of these neighbourhoods once `e` is large: if `π` factors
through a continuous homomorphism `r : E → C` from a complete Hausdorff Huber ring in which every
`Fᵢ` is a power-bounded multiple of `ϖ ^ e`, then `r` has a continuous section.

On the locus `|Fᵢ| ≤ |ϖ ^ e|` the coordinates `Tⱼ` are an approximate solution of `F = 0` with
invertible Jacobian, so Newton's method gives a solution `u` in `E` near `T`. This solution defines
a homomorphism `C → E`, and `r` sends `u` to the solution `π T` by uniqueness in `C`.

## Main results

* `TauCeti.Huber.StandardEtalePresentation.exists_forall_exists_comp_eq_id`: a standard étale
  algebra is a retract of every sufficiently small neighbourhood as above.

## References

* R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*, Vieweg (1996), §1.7.
-/

public section

open Filter Topology

namespace TauCeti.Huber

namespace StandardEtalePresentation

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T2Space A] {Aplus : Pair A} {ϖ : A}
  {C : Type*} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  [Algebra A C] {Cplus : Pair C}

/-- The Jacobian is invertible in `A⟨T⟩` modulo the equations and a topologically nilpotent
error. -/
private theorem exists_isTopologicallyNilpotent_mul_jacobian_sub
    (P : StandardEtalePresentation Aplus ϖ Cplus) :
    ∃ (g : tateSeries P.N A) (c : Fin P.N → tateSeries P.N A),
      IsTopologicallyNilpotent (g * P.jacobian - 1 - ∑ i, c i * P.F i) := by
  obtain ⟨v, hv⟩ := P.isUnit_π_jacobian.exists_left_inv
  obtain ⟨g, rfl⟩ := P.surjective_π v
  have hker : g * P.jacobian - 1 ∈ closure (Ideal.span (Set.range P.F) : Set (tateSeries P.N A)) :=
    Ideal.coe_closure (Ideal.span (Set.range P.F)) ▸ P.ker_π ▸ RingHom.mem_ker.mpr
      (by simp [hv])
  have hnil : ∀ᶠ x in 𝓝 (g * P.jacobian - 1), IsTopologicallyNilpotent (g * P.jacobian - 1 - x) :=
    (continuous_const.sub continuous_id).continuousAt.eventually_mem
      (isOpen_setOf_isTopologicallyNilpotent.mem_nhds (by simp [IsTopologicallyNilpotent.zero]))
  obtain ⟨x, hx, hxF⟩ := mem_closure_iff_nhds.mp hker _ hnil
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hxF
  exact ⟨g, c, hx⟩

/-- On a neighbourhood `|Fᵢ| ≤ |ϖ ^ e|` with `e` large, the Jacobian is invertible and the
denominator of its inverse is bounded independently of the neighbourhood. -/
private theorem exists_forall_exists_mul_jacobian_eq_one
    (P : StandardEtalePresentation Aplus ϖ Cplus) :
    ∃ m e₁ : ℕ, ∀ e ≥ e₁, ∀ {E : Type*} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
      [IsTopologicalRing E] [IsHuberRing E] [CompleteSpace E] [T0Space E]
      {h : tateSeries P.N A →+* E}, Continuous h → ∀ {s : Fin P.N → E},
      (∀ i, IsPowerBounded (s i)) →
      (∀ i, h (P.F i) = h (algebraMap A _ ϖ) ^ e * s i) →
      ∃ w, IsPowerBounded (h (algebraMap A _ ϖ) ^ m * w) ∧ w * h P.jacobian = 1 := by
  obtain ⟨g, c, hδ⟩ := P.exists_isTopologicallyNilpotent_mul_jacobian_sub
  set δ := g * P.jacobian - 1 - ∑ i, c i * P.F i with hδ_def
  have hpow (x : tateSeries P.N A) :
      ∀ᶠ n : ℕ in atTop, IsTopologicallyNilpotent (x * algebraMap A _ ϖ ^ n) :=
    eventually_mul_pow_mem_of_isTopologicallyNilpotent
      (tateSeries.isPseudoUniformizer_algebraMap P.isPseudoUniformizer).isTopologicallyNilpotent
      (isOpen_setOf_isTopologicallyNilpotent.mem_nhds .zero) x
  obtain ⟨m, hm⟩ := (hpow g).exists
  obtain ⟨e₁, he₁⟩ := eventually_atTop.mp (eventually_all.mpr fun i ↦ hpow (c i))
  refine ⟨m, e₁, ?_⟩
  intro e he E _ _ _ _ _ _ _ h hh s hs hF
  obtain ⟨ν, hν_def⟩ : ∃ ν, ν = h δ + ∑ i, h (c i * algebraMap A _ ϖ ^ e) * s i := ⟨_, rfl⟩
  have hν : IsTopologicallyNilpotent ν := hν_def ▸ isTopologicallyNilpotent_add (hδ.map hh) <|
    Finset.sum_induction _ IsTopologicallyNilpotent (fun _ _ ↦ isTopologicallyNilpotent_add) .zero
      fun i _ ↦ by
        rw [mul_comm]
        exact (hs i).isTopologicallyNilpotent_mul ((he₁ e he i).map hh)
  have hgJ : h g * h P.jacobian = 1 + ν := by
    have hsum : ∑ i, h (c i * algebraMap A _ ϖ ^ e) * s i = h (∑ i, c i * P.F i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, map_mul, hF, map_pow, mul_assoc]
    rw [← map_mul, hν_def, hsum, hδ_def, ← map_add, ← map_one h, ← map_add]
    congr 1
    ring
  -- `1 + ν` is a unit of the subring of power-bounded elements
  obtain ⟨v, hv⟩ := (hν.isUnit_one_add_powerBoundedSubring (x := ⟨ν, mem_powerBoundedSubring.mpr
    (.of_isTopologicallyNilpotent hν)⟩)).exists_left_inv
  have hv' : (v : E) * (1 + ν) = 1 := congrArg Subtype.val hv
  refine ⟨h g * v, ?_, ?_⟩
  · rw [← mul_assoc, ← map_pow, ← map_mul, mul_comm (_ ^ m)]
    exact (IsPowerBounded.of_isTopologicallyNilpotent (hm.map hh)).mul
      (mem_powerBoundedSubring.mp v.property)
  · rw [mul_right_comm, hgJ, mul_comm, hv']

/-- **Standard étale algebras are retracts of their neighbourhoods in the polydisc.** Let
`π : A⟨T₁, …, T_N⟩ → C` be a standard étale presentation with equations `F₁, …, F_N`. There is an
`e` with the following property. Let `E` be a complete Hausdorff Huber ring with continuous
homomorphisms `h : A⟨T₁, …, T_N⟩ → E` and `r : E → C` such that `r ∘ h = π`, and suppose that every
`h Fᵢ` is a power-bounded multiple of `h ϖ ^ e`. Then `r` has a continuous section `C → E`. -/
theorem exists_forall_exists_comp_eq_id (P : StandardEtalePresentation Aplus ϖ Cplus) :
    ∃ e : ℕ, ∀ {E : Type*} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
      [IsTopologicalRing E] [IsHuberRing E] [CompleteSpace E] [T0Space E]
      {h : tateSeries P.N A →+* E}, Continuous h → ∀ {r : E →+* C}, Continuous r →
      r.comp h = P.π → ∀ {s : Fin P.N → E}, (∀ i, IsPowerBounded (s i)) →
      (∀ i, h (P.F i) = h (algebraMap A _ ϖ) ^ e * s i) →
      ∃ i : C →+* E, Continuous i ∧ r.comp i = RingHom.id C := by
  obtain ⟨m, e₁, hw⟩ := P.exists_forall_exists_mul_jacobian_eq_one
  refine ⟨max (2 * m + 1) e₁, ?_⟩
  intro E _ _ _ _ _ _ _ h hh r hr hrh s hs hF
  obtain ⟨w, hwb, hwJ⟩ := hw _ (le_max_right _ _) hh hs hF
  have hrh' (f : tateSeries P.N A) : r (h f) = P.π f := RingHom.congr_fun hrh f
  let z : A →+* E := h.comp (algebraMap A _)
  have hz : Continuous z := hh.comp <| by
    rw [algebraMap_weightedRestrictedSubring]
    exact continuous_weightedC isWeightFamily_one_weight
  -- `h` is evaluation at the images of the coordinates, and factors through series over `E`
  have hX (l : Fin P.N) : IsPowerBounded (h (tateSeries.X P.N A l)) := by
    rw [tateSeries.X_eq_weightedX]
    exact (isPowerBounded_weightedX_one_weight l).map_of_isTateRing hh.continuousAt
  have heval (f : tateSeries P.N A) :
      weightedEval (RingHom.id E) (fun l ↦ h (tateSeries.X P.N A l))
        (tateSeries.mapRingHom hz f : MvPowerSeries (Fin P.N) E) = h f := by
    rw [tateSeries.coe_mapRingHom, weightedEval_map, RingHom.id_comp,
      ← tateSeries.map_eq_weightedEval hh hX]
  -- Newton's method gives a solution `u` in `E` near the images of the coordinates
  obtain ⟨u, hu, hFu, hur⟩ := exists_weightedEval_eq_zero_of_isPowerBounded
    (P.isPseudoUniformizer.map hz) (fun i ↦ tateSeries.mapRingHom hz (P.F i)) (fun i ν ↦ by
      rw [tateSeries.coe_mapRingHom, MvPowerSeries.coeff_map]
      exact (Aplus.isRingOfIntegralElements.isPowerBounded_of_mem
        (mem_tateSeriesPlus_iff.mp (P.F_mem_plus i) ν)).map_of_isTateRing hz.continuousAt)
    hX (le_max_left _ e₁) hwb
    (by rw [tateSeries.jacobian_mapRingHom, heval, ← P.jacobian_def, hwJ]) hs
    fun i ↦ (heval _).trans (hF i)
  -- `r` sends `u` to the images of the coordinates in `C`
  let _ : UniformSpace C := IsTopologicalAddGroup.rightUniformSpace C
  have _ : IsUniformAddGroup C := isUniformAddGroup_of_addCommGroup
  have _ := P.completeSpace
  have _ := P.t2Space
  have hru (l : Fin P.N) : r (u l) = P.π (tateSeries.X P.N A l) :=
    (hur hr (fun i ↦ by rw [heval, hrh', P.π_F]) l).trans (hrh' _)
  -- the solution `u` defines the section
  let zPair : Pair.Hom Aplus (Pair.powerBounded E) :=
    (Pair.powerBoundedHom z hz).comp Aplus.toPowerBounded
  have hzPair : zPair.toRingHom = z := by simp [zPair]
  let i := P.lift zPair u (fun l ↦ by
    rw [Pair.powerBounded_plus]
    exact mem_powerBoundedSubring.mpr (hu l)) fun i ↦ by
      rw [hzPair, ← RingHom.id_comp z, ← weightedEval_map, ← tateSeries.coe_mapRingHom hz, hFu]
  refine ⟨i.toRingHom, i.continuous_toRingHom, P.ringHom_ext_of_continuous
    (hr.comp i.continuous_toRingHom) continuous_id (fun a ↦ ?_) fun l ↦ ?_⟩
  · rw [RingHom.comp_apply, P.toRingHom_lift_algebraMap, hzPair, RingHom.comp_apply, hrh',
      AlgHom.commutes, RingHom.id_apply]
  · rw [RingHom.comp_apply, P.toRingHom_lift_π_X, hru, RingHom.id_apply]

end StandardEtalePresentation

end TauCeti.Huber

end
