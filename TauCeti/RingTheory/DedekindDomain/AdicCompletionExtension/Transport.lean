/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport

/-!
# Transport of embeddings of adic completions

For an isomorphism between two field extensions carrying a pair of valuations to the
corresponding valuations, the isomorphisms on completions intertwine the local embeddings.
This allows both the base and the extension field to vary.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R B R' B' : Type*}
  [CommRing R] [IsDedekindDomain R] [CommRing B] [IsDedekindDomain B] [Algebra R B]
  [CommRing R'] [IsDedekindDomain R'] [CommRing B'] [IsDedekindDomain B'] [Algebra R' B']
  {K L K' L' : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra B L] [IsFractionRing B L]
  [Field K'] [Algebra R' K'] [IsFractionRing R' K']
  [Field L'] [Algebra B' L'] [IsFractionRing B' L']
  [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R B L]
  [Algebra K' L'] [Algebra R' L'] [IsScalarTower R' K' L'] [IsScalarTower R' B' L']
  {v : HeightOneSpectrum R} {w : HeightOneSpectrum B} [w.asIdeal.LiesOver v.asIdeal]
  {v' : HeightOneSpectrum R'} {w' : HeightOneSpectrum B'} [w'.asIdeal.LiesOver v'.asIdeal]

/-- The square of embeddings `K → L`, `K' → L'` and compatible field isomorphisms
still commutes after completion at corresponding primes. -/
theorem adicCompletionCongr_adicCompletionExtension (i : K ≃+* K') (j : L ≃+* L')
    (h : ∀ x, j (algebraMap K L x) = algebraMap K' L' (i x))
    (hi : ∀ x, v'.valuation K' (i x) = v.valuation K x)
    (hj : ∀ x, w'.valuation L' (j x) = w.valuation L x) (a : v.adicCompletion K) :
    adicCompletionCongr w w' j hj (adicCompletionExtension K L v w a) =
      adicCompletionExtension K' L' v' w' (adicCompletionCongr v v' i hi a) := by
  refine congrFun ((v.denseRange_algebraMap K).equalizer
    ((continuous_adicCompletionCongr hj).comp (continuous_adicCompletionExtension K L v w))
    ((continuous_adicCompletionExtension K' L' v' w').comp (continuous_adicCompletionCongr hi))
    ?_) a
  funext x
  simp only [Function.comp_apply, adicCompletionCongr_algebraMap]
  -- Express both maps on the dense subfields via the coercions in the extension formula.
  simp only [algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self_apply,
    adicCompletionExtension_coe]
  simpa only [algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self_apply,
    h] using adicCompletionCongr_algebraMap hj (algebraMap K L x)

end IsDedekindDomain.HeightOneSpectrum
