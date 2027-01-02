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
import TauCeti.Analysis.Polynomial.SimpleRoots.Basic

/-!
# Germs of convergent functions form a Henselian local ring

Let `L` be a complete normed field and `l` a nontrivial filter on a type `T`. The
functions `T → L` with limit zero along `l` form a prime ideal of the ring of convergent functions,
and the localization at this ideal, the ring of germs along `l` of convergent functions, is a
Henselian local ring with residue field `L`
(`Filter.convergentSubring.henselianLocalRing_of_isLocalization_atPrime`).

Hensel's lemma for this ring is the continuity of simple roots: if the coefficients of monic
polynomials `P t` of fixed degree converge to those of `P₀`, and `a₀` is a simple root of `P₀`, then
for `t` far along the filter `P t` has a root `a t`, and these roots converge to `a₀`. This holds
over every complete normed field, archimedean or not
(`TauCeti.Polynomial.exists_continuousAt_isRoot_monicOfCoeff`).

For the filter of neighbourhoods of a point `t₀` of a topological space this is the local ring of
germs at `t₀` of functions continuous at `t₀`. It is used to compare the fibres at points near `t₀`
of a finite étale cover with the fibre at `t₀`.
-/

public section

open Filter Polynomial Topology

namespace Filter.convergentSubring

variable {T : Type*} {l : Filter T} [l.NeBot] {L : Type*} [NormedField L] [CompleteSpace L]

/-- **The germs of convergent functions form a Henselian local ring.** Let `L` be a complete
normed field. The localization of the ring of functions converging along `l` at the ideal of
functions with limit zero is a Henselian local ring. -/
theorem henselianLocalRing_of_isLocalization_atPrime (O : Type*) [CommRing O]
    [Algebra (l.convergentSubring L) O]
    [IsLocalization.AtPrime O (RingHom.ker (limRingHom l L))] : HenselianLocalRing O := by
  have : IsLocalRing O := IsLocalization.AtPrime.isLocalRing O (RingHom.ker (limRingHom l L))
  refine ⟨fun p hp a₀ hpa hda ↦ ?_⟩
  -- Lift the polynomial and the approximate root to convergent functions.
  obtain ⟨P, rfl, -, hP⟩ := lifts_and_natDegree_eq_and_monic
    (map_surjective _ (algebraMap_atPrime_surjective (l := l) (L := L) O) p) hp
  obtain ⟨b, rfl⟩ := algebraMap_atPrime_surjective (l := l) (L := L) O a₀
  rw [eval_map_apply, IsLocalization.AtPrime.to_map_mem_maximal_iff O
    (RingHom.ker (limRingHom l L)), RingHom.mem_ker, ← eval_map_apply] at hpa
  rw [derivative_map, eval_map_apply, IsLocalization.AtPrime.isUnit_to_map_iff O
    (RingHom.ker (limRingHom l L)), Ideal.mem_primeCompl_iff, RingHom.mem_ker, ← eval_map_apply,
    ← derivative_map] at hda
  -- The specializations of `P` are the monic polynomials with the specialized coefficients.
  have hmap (φ : l.convergentSubring L →+* L) :
      TauCeti.Polynomial.monicOfCoeff (fun i : Fin P.natDegree ↦ φ (P.coeff i)) = P.map φ := by
    simpa only [coeff_map] using
      TauCeti.Polynomial.monicOfCoeff_coeff (hP.map φ) (hP.natDegree_map φ)
  -- So the simple root of the limit of `P` continues to roots of the values of `P`, which converge.
  rw [← hmap] at hpa hda
  obtain ⟨ψ, hψ₀, hψ, hψroot⟩ :=
    TauCeti.Polynomial.exists_continuousAt_isRoot_monicOfCoeff hpa hda
  have hc : Tendsto (fun t (i : Fin P.natDegree) ↦ evalRingHom l L t (P.coeff i)) l
      (𝓝 fun i ↦ limRingHom l L (P.coeff i)) :=
    tendsto_pi_nhds.mpr fun i ↦ by simpa using tendsto_limRingHom (P.coeff i)
  have hlim := hψ.tendsto.comp hc
  rw [hψ₀] at hlim
  let a : l.convergentSubring L := ⟨_, mem_convergentSubring.mpr ⟨_, hlim⟩⟩
  have ha : limRingHom l L a = limRingHom l L b := limRingHom_eq_iff.mpr hlim
  have haP : ∀ᶠ t in l, evalRingHom l L t (P.eval a) = 0 := by
    filter_upwards [hc.eventually hψroot] with t ht
    rw [← eval₂_at_apply, ← eval_map, ← hmap, evalRingHom_apply]
    exact ht
  refine ⟨algebraMap _ O a, ?_, ?_⟩
  · rw [IsRoot.def, eval_map_apply, ← map_zero (algebraMap (l.convergentSubring L) O),
      algebraMap_atPrime_eq_iff]
    exact haP.mono fun t ht ↦ by simpa using ht
  · rw [← map_sub, IsLocalization.AtPrime.to_map_mem_maximal_iff O (RingHom.ker (limRingHom l L)),
      RingHom.mem_ker, map_sub, ha, sub_self]

end Filter.convergentSubring
