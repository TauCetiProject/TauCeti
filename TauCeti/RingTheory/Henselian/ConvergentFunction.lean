/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.RingTheory.Henselian
public import TauCeti.Topology.Algebra.Ring.ConvergentFunction
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Analytic.Inverse

/-!
# Germs of convergent functions form a Henselian local ring

Let `L` be a complete normed field and `l` a nontrivial filter on a type `T`. The
functions `T → L` with limit zero along `l` form a prime ideal of the ring of convergent functions,
and the localization at this ideal, the ring of germs along `l` of convergent functions, is a
Henselian local ring with residue field `L`
(`Filter.convergentSubring.henselianLocalRing_of_isLocalization_atPrime`).

Hensel's lemma for this ring is the continuity of simple roots: if the coefficients of polynomials
`P t` of bounded degree converge to those of `P₀`, and `a₀` is a simple root of `P₀`, then for `t`
far along the filter `P t` has a root `a t`, and these roots converge to `a₀`. This holds over every
complete normed field, archimedean or not, by the implicit function theorem.

For the filter of neighbourhoods of a point `t₀` of a topological space this is the local ring of
germs at `t₀` of functions continuous at `t₀`. It is used to compare the fibres at points near `t₀`
of a finite étale cover with the fibre at `t₀`.
-/

public section

open Filter Polynomial Topology

namespace Filter.convergentSubring

variable {T : Type*} {l : Filter T} [l.NeBot] {L : Type*} [NormedField L] [CompleteSpace L]

/-- **Simple roots of convergent polynomials converge.** Let `P` be a polynomial over the ring of
convergent functions and `a₀` a simple root of its limit. There is a convergent function with limit
`a₀` whose values are eventually roots of the values of `P`. -/
theorem exists_limRingHom_eq_and_eventually_eval_eq_zero {P : (l.convergentSubring L)[X]} {a₀ : L}
    (hroot : (P.map (limRingHom l L)).IsRoot a₀)
    (hsimple : (P.map (limRingHom l L)).derivative.eval a₀ ≠ 0) :
    ∃ a : l.convergentSubring L, limRingHom l L a = a₀ ∧
      ∀ᶠ t in l, evalRingHom l L t (P.eval a) = 0 := by
  have heval (φ : l.convergentSubring L →+* L) (z : L) :
      (P.map φ).eval z = ∑ i : Fin (P.natDegree + 1), φ (P.coeff i) * z ^ (i : ℕ) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le), Finset.sum_range]
    simp only [coeff_map]
  have hc : Tendsto (fun t (i : Fin (P.natDegree + 1)) ↦ evalRingHom l L t (P.coeff i)) l
      (𝓝 fun i ↦ limRingHom l L (P.coeff i)) :=
    tendsto_pi_nhds.mpr fun i ↦ by simpa using tendsto_limRingHom (P.coeff i)
  -- It suffices to find roots `a t` of the polynomials with values of `P` which converge to `a₀`.
  suffices ∃ a : T → L, Tendsto a l (𝓝 a₀) ∧
      ∀ᶠ t in l, (P.map (evalRingHom l L t)).eval (a t) = 0 by
    obtain ⟨a, ha, har⟩ := this
    refine ⟨⟨a, mem_convergentSubring.mpr ⟨a₀, ha⟩⟩, limRingHom_eq_iff.mpr ha, ?_⟩
    filter_upwards [har] with t ht
    rw [← eval₂_at_apply, ← eval_map, evalRingHom_apply]
    exact ht
  rw [IsRoot.def, heval] at hroot
  simp only [heval]
  rcases NormedField.discreteTopology_or_nontriviallyNormedField L with _ | ⟨⟨_, rfl⟩⟩
  · -- For the discrete topology the coefficients are eventually constant.
    rw [nhds_discrete, tendsto_pure] at hc
    exact ⟨fun _ ↦ a₀, tendsto_const_nhds, hc.mono fun t ht ↦ by
      simpa only [← congrFun ht] using hroot⟩
  · -- Otherwise `∑ i, c i * z ^ i` is analytic in `c` and `z`, and has a simple zero in `z`.
    have hana : AnalyticAt L
        (fun p : (Fin (P.natDegree + 1) → L) × L ↦ ∑ i, p.1 i * p.2 ^ (i : ℕ))
        (fun i ↦ limRingHom l L (P.coeff i), a₀) :=
      Finset.univ.analyticAt_fun_sum fun i _ ↦
        (((ContinuousLinearMap.proj (R := L) (φ := fun _ : Fin (P.natDegree + 1) ↦ L) i).analyticAt
          _).comp analyticAt_fst).mul (analyticAt_snd.pow _)
    obtain ⟨ψ, hψ, hψ₀, hψroot, -⟩ := hana.exists_analyticAt_eventually_eq_zero_iff hroot
      (by simpa only [← heval, Polynomial.deriv] using hsimple)
    have ha := hψ.continuousAt.tendsto.comp hc
    rw [hψ₀] at ha
    exact ⟨_, ha, hc.eventually hψroot⟩

/-- **The germs of convergent functions form a Henselian local ring.** Let `L` be a complete
normed field. The localization of the ring of functions converging along `l` at the ideal of
functions with limit zero is a Henselian local ring. -/
theorem henselianLocalRing_of_isLocalization_atPrime (O : Type*) [CommRing O]
    [Algebra (l.convergentSubring L) O]
    [IsLocalization.AtPrime O (RingHom.ker (limRingHom l L))] : HenselianLocalRing O := by
  have : IsLocalRing O := IsLocalization.AtPrime.isLocalRing O (RingHom.ker (limRingHom l L))
  refine ⟨fun p hp a₀ hpa hda ↦ ?_⟩
  -- Lift the polynomial and the approximate root to convergent functions.
  obtain ⟨P, rfl, -, -⟩ := lifts_and_natDegree_eq_and_monic
    (map_surjective _ (algebraMap_atPrime_surjective (l := l) (L := L) O) p) hp
  obtain ⟨b, rfl⟩ := algebraMap_atPrime_surjective (l := l) (L := L) O a₀
  rw [eval_map_apply, IsLocalization.AtPrime.to_map_mem_maximal_iff O
    (RingHom.ker (limRingHom l L)), RingHom.mem_ker, ← eval_map_apply] at hpa
  rw [derivative_map, eval_map_apply, IsLocalization.AtPrime.isUnit_to_map_iff O
    (RingHom.ker (limRingHom l L)), Ideal.mem_primeCompl_iff, RingHom.mem_ker, ← eval_map_apply,
    ← derivative_map] at hda
  obtain ⟨a, ha, haP⟩ := exists_limRingHom_eq_and_eventually_eval_eq_zero hpa hda
  refine ⟨algebraMap _ O a, ?_, ?_⟩
  · rw [IsRoot.def, eval_map_apply, ← map_zero (algebraMap (l.convergentSubring L) O),
      algebraMap_atPrime_eq_iff]
    exact haP.mono fun t ht ↦ by simpa using ht
  · rw [← map_sub, IsLocalization.AtPrime.to_map_mem_maximal_iff O (RingHom.ker (limRingHom l L)),
      RingHom.mem_ker, map_sub, ha, sub_self]

end Filter.convergentSubring
