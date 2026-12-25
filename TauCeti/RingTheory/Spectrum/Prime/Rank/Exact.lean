/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.Exact
import TauCeti.RingTheory.OrzechProperty

/-!
# Rank at stalks along short exact sequences

A short exact sequence `0 → K → X → Y → 0` with `Y` projective splits
(`Function.Exact.exists_linearEquiv_prod_of_projective`), so when `X` is finite flat, `K` is a
finite flat direct summand of `X` and the rank at every prime is additive along the sequence.

Conversely, a sequence `K → X → Y → 0` that is exact in the middle and on the right is exact on the
left if at every maximal ideal the localization of `K` is finite free, that of `Y` is free and the
rank of `X` is at least the sum of the ranks of `K` and `Y`. Here `Module.rankAtStalk` is `0` where
the rank is infinite. This applies to finite flat `K` and `Y`. Flatness of `X` and projectivity of
`Y` are not assumed. The criterion for free modules is `Function.Exact.injective_of_finrank_add_le`.

## Main results

* `Function.Exact.rankAtStalk_eq_add`: rank is additive on a short exact sequence of a finite flat
  module onto a projective one.
* `Function.Exact.injective_of_free_localizedModule_of_rankAtStalk_add_le`: the first map of a right
  exact sequence `K → X → Y → 0` is injective if at every maximal ideal the localization of `K` is
  finite free, that of `Y` is free and the rank of `X` is at least the sum of those of `K` and `Y`.
* `Function.Exact.injective_of_rankAtStalk_add_le`: the case of finite flat ends.
-/

public section

namespace Function.Exact

/-- **Rank is additive on short exact sequences.** If `0 → K → X → Y → 0` is exact, `X` is finite
flat and `Y` is projective (hence finite, as a quotient of `X`), then the rank of `X` at every
prime is the sum of the ranks of `K` and `Y`. -/
theorem rankAtStalk_eq_add {R K X Y : Type*} [CommRing R] [AddCommGroup K] [Module R K]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [Module.Finite R X]
    [Module.Flat R X] [Module.Projective R Y] {f : K →ₗ[R] X}
    {g : X →ₗ[R] Y} (hfg : Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) :
    Module.rankAtStalk (R := R) X = Module.rankAtStalk K + Module.rankAtStalk Y := by
  have : Module.Finite R Y := .of_surjective g hg
  -- The sequence splits, so `K` is a direct summand of `X`, with retraction `π`.
  obtain ⟨e, -, -⟩ := hfg.exists_linearEquiv_prod_of_projective hf hg
  let π : X →ₗ[R] K := LinearMap.fst R K Y ∘ₗ e.toLinearMap
  have : Module.Finite R K := .of_surjective π (Prod.fst_surjective.comp e.surjective)
  have : Module.Flat R K := .of_retract (e.symm.toLinearMap ∘ₗ LinearMap.inl R K Y) π
    (by ext x; simp [π])
  rw [Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_prod]

/-- **Exactness on the left, by ranks at the maximal ideals.** Let `K → X → Y → 0` be exact. If at
every maximal ideal the localization of `K` is finite free, that of `Y` is free and `rankAtStalk` of
`X` is at least the sum of those of `K` and `Y`, then `K → X` is injective. The modules need not be
finitely generated. Where the localization of `Y` is not finite, its `rankAtStalk` is `0`. -/
theorem injective_of_free_localizedModule_of_rankAtStalk_add_le {R K X Y : Type*} [CommRing R]
    [AddCommGroup K] [Module R K] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    {f : K →ₗ[R] X} {g : X →ₗ[R] Y} (hfg : Exact f g) (hg : Function.Surjective g)
    (hK : ∀ (m : Ideal R) [m.IsMaximal],
      Module.Free (Localization.AtPrime m) (LocalizedModule m.primeCompl K) ∧
        Module.Finite (Localization.AtPrime m) (LocalizedModule m.primeCompl K))
    (hY : ∀ (m : Ideal R) [m.IsMaximal],
      Module.Free (Localization.AtPrime m) (LocalizedModule m.primeCompl Y))
    (h : ∀ (m : Ideal R) [m.IsMaximal], Module.rankAtStalk K ⟨m, inferInstance⟩ +
      Module.rankAtStalk Y ⟨m, inferInstance⟩ ≤ Module.rankAtStalk X ⟨m, inferInstance⟩) :
    Function.Injective f := by
  refine injective_of_localized_maximal f fun m _ ↦ ?_
  have ⟨_, _⟩ := hK m
  have := hY m
  -- `LocalizedModule.map` has the same underlying function as `IsLocalizedModule.map`.
  have hfgm : Exact (LocalizedModule.map m.primeCompl f) (LocalizedModule.map m.primeCompl g) :=
    LocalizedModule.map_exact m.primeCompl f g hfg
  exact hfgm.injective_of_finrank_add_le (LocalizedModule.map_surjective m.primeCompl g hg) <| by
    simpa only [Module.rankAtStalk] using h m

/-- **Exactness on the left, by ranks**, for finite flat ends. If `K → X → Y → 0` is exact, `K` and
`Y` are finite flat and at every maximal ideal the rank of `X` is at least the sum of the ranks of
`K` and `Y`, then `K → X` is injective. -/
theorem injective_of_rankAtStalk_add_le {R K X Y : Type*} [CommRing R] [AddCommGroup K]
    [Module R K] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [Module.Finite R K]
    [Module.Flat R K] [Module.Finite R Y] [Module.Flat R Y] {f : K →ₗ[R] X} {g : X →ₗ[R] Y}
    (hfg : Exact f g) (hg : Function.Surjective g)
    (h : ∀ (m : Ideal R) [m.IsMaximal], Module.rankAtStalk K ⟨m, inferInstance⟩ +
      Module.rankAtStalk Y ⟨m, inferInstance⟩ ≤ Module.rankAtStalk X ⟨m, inferInstance⟩) :
    Function.Injective f :=
  hfg.injective_of_free_localizedModule_of_rankAtStalk_add_le hg
    (fun _ _ ↦ ⟨Module.free_of_flat_of_isLocalRing, inferInstance⟩)
    (fun _ _ ↦ Module.free_of_flat_of_isLocalRing) h

end Function.Exact
