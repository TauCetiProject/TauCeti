/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.RankZero.Basic
public import TauCeti.Topology.VectorBundle.RankZero

/-!
# Classification of oriented rank-zero bundles

Two real vector bundles of rank zero over the same base are compared by the unique homeomorphism
over the identity, `TauCeti.rankZeroHomeomorph`, which is induced by the fibre equivalences
`TauCeti.rankZeroFiberEquiv`. The comparison carries one orientation to another precisely when
their positive clopen loci agree
(`TauCeti.VectorBundleOrientation.rankZeroFiberEquiv_preserves_iff_positiveLocus`). With
coefficients in a commutative ring where `1 ≠ -1`, such as the integers, this holds exactly when
the degree-zero Euler classes agree
(`TauCeti.VectorBundleOrientation.rankZeroFiberEquiv_preserves_iff_eulerClass`). Preservation
of orientation is stable under pull-back.

## References

* Husemoller, *Fibre Bundles*, third edition, Chapter 3, Section 2, pp. 26–27.
* May, *A Concise Course in Algebraic Topology*, Chapter 18, pp. 137–138.

Author: jcguu95@gmail.com; aided by Muse Spark and Codex.
-/

public section
noncomputable section

open Bundle CategoryTheory MonoidalCategory Module

namespace TauCeti

namespace VectorBundleOrientation

section Orientation

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Subsingleton F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [Subsingleton F']
  {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  {ι : Type*} (o : VectorBundleOrientation F E ι) (o' : VectorBundleOrientation F' E' ι)

/-- The comparison of rank-zero bundles carries one orientation to another exactly when their
positive loci agree. -/
theorem rankZeroFiberEquiv_preserves_iff_positiveLocus [IsEmpty ι] :
    (∀ b, Orientation.map ι (rankZeroFiberEquiv ℝ F E F' E' b).toLinearEquiv (o b) = o' b) ↔
      {b | o b = positiveOrientation} = {b | o' b = positiveOrientation} := by
  constructor
  · intro h
    ext b
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hb
      rw [← h b, hb, Orientation.map_positiveOrientation_of_isEmpty]
    · intro hb
      apply (Orientation.map ι (rankZeroFiberEquiv ℝ F E F' E' b).toLinearEquiv).injective
      rw [h b, hb, Orientation.map_positiveOrientation_of_isEmpty]
  · intro h b
    have hb := Set.ext_iff.mp h b
    rcases o.eq_positiveOrientation_or_eq_neg b with hp | hn
    · rw [hp, Orientation.map_positiveOrientation_of_isEmpty, (hb.mp hp)]
    · have hn' : o' b = -positiveOrientation :=
        (o'.eq_positiveOrientation_or_eq_neg b).resolve_left fun hp' ↦
          Module.Ray.ne_neg_self _ ((hb.mpr hp').symm.trans hn)
      have hneg : Orientation.map ι
          (rankZeroFiberEquiv ℝ F E F' E' b).toLinearEquiv (-positiveOrientation) =
            -Orientation.map ι (rankZeroFiberEquiv ℝ F E F' E' b).toLinearEquiv
              positiveOrientation := Module.Ray.map_neg _ _
      rw [hn, hneg, Orientation.map_positiveOrientation_of_isEmpty, hn']

/-- A comparison of rank-zero bundles that preserves orientation still does after pull-back. -/
theorem rankZeroFiberEquiv_preserves_pullback {B' : Type*} [TopologicalSpace B'] (f : C(B', B))
    (h : ∀ b, Orientation.map ι (rankZeroFiberEquiv ℝ F E F' E' b).toLinearEquiv (o b) = o' b)
    (b' : B') :
    Orientation.map ι (rankZeroFiberEquiv ℝ F ((⇑f) *ᵖ E) F' ((⇑f) *ᵖ E') b').toLinearEquiv
      (o.pullback f b') = o'.pullback f b' := by
  rw [pullback_apply, pullback_apply, ← h (f b')]
  congr 2
  ext v
  -- The fibre of `f*E` over `b'` is the fibre of `E` over `f b'`, where both maps vanish.
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv, rankZeroFiberEquiv_apply]
  exact (rankZeroFiberEquiv_apply ℝ F E F' E' (f b') v).symm

end Orientation

section EulerClass

universe w

variable {B : Type w} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Subsingleton F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [Subsingleton F']
  {E' : B → Type w} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  {ι : Type*} [IsEmpty ι] (o : VectorBundleOrientation F E ι) (o' : VectorBundleOrientation F' E' ι)
  (K : Type w) [CommRing K]

/-- When `1 ≠ -1` in the coefficients, the degree-zero Euler classes of rank-zero bundles detect
their positive clopen loci. -/
theorem rankZeroEulerClass_eq_iff_positiveLocus (hK : (1 : K) ≠ -1) :
    o.rankZeroEulerClass K = o'.rankZeroEulerClass K ↔
      {b | o b = positiveOrientation} = {b | o' b = positiveOrientation} := by
  classical
  constructor
  · intro h
    ext b
    have hb := congrArg (singularCohomologyZeroEval b) h
    rw [singularCohomologyZeroEval_rankZeroEulerClass,
      singularCohomologyZeroEval_rankZeroEulerClass] at hb
    by_cases hp : o b = positiveOrientation <;>
      by_cases hp' : o' b = positiveOrientation <;> simp_all [Ne.symm hK]
  · intro h
    apply singularCohomologyZero_ext
    intro b
    rw [singularCohomologyZeroEval_rankZeroEulerClass,
      singularCohomologyZeroEval_rankZeroEulerClass]
    exact if_congr (Set.ext_iff.mp h b) rfl rfl

/-- When `1 ≠ -1` in the coefficients, the comparison of rank-zero bundles carries one orientation
to another exactly when their degree-zero Euler classes agree. -/
theorem rankZeroFiberEquiv_preserves_iff_eulerClass (hK : (1 : K) ≠ -1) :
    (∀ b, Orientation.map ι (rankZeroFiberEquiv ℝ F E F' E' b).toLinearEquiv (o b) = o' b) ↔
      o.rankZeroEulerClass K = o'.rankZeroEulerClass K :=
  (rankZeroFiberEquiv_preserves_iff_positiveLocus o o').trans
    (rankZeroEulerClass_eq_iff_positiveLocus o o' K hK).symm

/-- The comparison of rank-zero bundles carries one orientation to another exactly when their
integral degree-zero Euler classes agree. The universe lift of the integers only accommodates the
universe of the base. -/
theorem rankZeroFiberEquiv_preserves_iff_intEulerClass :
    (∀ b, Orientation.map ι (rankZeroFiberEquiv ℝ F E F' E' b).toLinearEquiv (o b) = o' b) ↔
      o.rankZeroEulerClass (ULift.{w} ℤ) = o'.rankZeroEulerClass (ULift.{w} ℤ) :=
  rankZeroFiberEquiv_preserves_iff_eulerClass o o' _ fun h ↦ by
    simpa using congrArg ULift.down h

end EulerClass

end VectorBundleOrientation

end TauCeti
