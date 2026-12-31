/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Norm
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Reciprocity
public import TauCeti.RepresentationTheory.Langlands.LHom.ConjClass
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.RepresentationTheory.Langlands.LHom.Unipotent
import TauCeti.Topology.Algebra.ContinuousMonoidHom.TypeTags

/-!
# An L-homomorphism over the Weil group of a number field that is not admissible

Let `K` be a number field with global Weil group `W_K`, and let `W_K` act trivially on `GL₂`. Then
`(g, w) ↦ (!![1, log ‖w‖; 0, 1], w)` is the point homomorphism of an L-homomorphism with complex
coefficients. A class over `w` has a semisimple image only if `‖w‖ = 1`. If the class of `w` in the
idele class group of `K` is that of a uniformizer at a finite place `v`, then `‖w‖ = N(v) ≠ 1`. So
the images are not semisimple at any finite place, and the L-homomorphism is not admissible.

The Satake parameters of an automorphic representation are semisimple. So no automorphic
representation of `GL₂` can have the parameters that this L-homomorphism predicts for the lift of
the trivial representation of the trivial group, at any finite place. This is why the principle of
functoriality is formulated for admissible L-homomorphisms.

The norm of `W_K` is the norm of any relative Weil group `W_{L/K}`. The first theorem is stated for
an arbitrary group with a homomorphism to `W_{L/K}`, so it applies to `W_{L/K}` as well as to `W_K`.

## Main results

* `TauCeti.Langlands.LHom.exists_isSemisimple_mapConjClass_iff_relativeGlobalWeilAbsNorm`: the
  L-homomorphism `w ↦ !![1, log ‖w‖; 0, 1]`, the classes with semisimple image, and the criterion
  for admissibility, over a group that maps to `W_{L/K}`.
* `TauCeti.Langlands.LHom.exists_not_isAdmissible_globalWeilGroup`: over `W_K` it is not admissible,
  and its values at the elements over a uniformizer are not semisimple, for every finite place.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 15.1.
* J. Arthur, *The principle of functoriality*, §4.
* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§1.4 and 2.2.
-/

public section

open CategoryTheory IsDedekindDomain NumberField SemidirectProduct TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.Langlands.LHom

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] {A : _root_.CommHopfAlgCat ℂ}

/-- **The L-homomorphism of the logarithm of the norm.** Let `W` be a topological group with a
continuous homomorphism `p` to the relative Weil group `W_{L/K}` of number fields, and let `W` act
trivially on `GL₂`. For every source there is an L-homomorphism to the L-group of `GL₂` with crossed
cocycle `w ↦ !![1, log ‖p w‖; 0, 1]`. It maps a class over `w` to a semisimple class exactly when
`‖p w‖ = 1`, and it is admissible exactly when `‖p w‖ = 1` for all `w`. -/
theorem exists_isSemisimple_mapConjClass_iff_relativeGlobalWeilAbsNorm {W : Type*} [Group W]
    [TopologicalSpace W] (p : W →ₜ* RelativeGlobalWeilGroup K L) (σ : W →* Aut A)
    {τ : W →* Aut (GeneralLinear.coordinateHopfAlgebra ℂ 2)} [Finite τ.range] (hτ : τ = 1) :
    ∃ φ : LHom σ τ,
      (∀ w, GeneralLinear.pointsMulEquiv 2 (φ.cocycle w) = transvectionUnit (zero_ne_one' (Fin 2))
        (Real.log (relativeGlobalWeilAbsNorm K L (p w) : ℝ≥0) : ℂ)) ∧
      (∀ c, (φ.mapConjClass c).IsSemisimple ↔ relativeGlobalWeilAbsNorm K L (p c.right) = 1) ∧
      (φ.IsAdmissible ↔ ∀ w, relativeGlobalWeilAbsNorm K L (p w) = 1) := by
  let ν : W →ₜ* Multiplicative ℂ :=
    Complex.ofRealCLM.toContinuousAddMonoidHom.toMultiplicative.comp <| NNReal.logUnitsHom.comp <|
      .comp ⟨relativeGlobalWeilAbsNorm K L, continuous_relativeGlobalWeilAbsNorm K L⟩ p
  have hν (w : W) : ν w = .ofAdd (Real.log (relativeGlobalWeilAbsNorm K L (p w) : ℝ≥0) : ℂ) := by
    simp [ν]
  have hν' (w : W) : ν w = 1 ↔ relativeGlobalWeilAbsNorm K L (p w) = 1 := by
    rw [hν, ofAdd_eq_one, Complex.ofReal_eq_zero, ← ofAdd_eq_one, ← NNReal.logUnitsHom_apply,
      NNReal.logUnitsHom_eq_one_iff]
  have hf := GeneralLinear.rootSubgroupCoordinateMap_surjective (R := ℂ) (zero_ne_one' (Fin 2))
  refine ⟨ofUnipotent σ hτ (GeneralLinear.rootSubgroupCoordinateMap (zero_ne_one' (Fin 2))) ν,
    fun w ↦ ?_, fun c ↦ ?_, ?_⟩
  · rw [ofUnipotent_cocycle, LGroup.pointsMulEquiv_unipotentCocycle, MonoidHom.coe_ofClass, hν,
      toAdd_ofAdd]
  · rw [isSemisimple_mapConjClass_ofUnipotent_iff σ hτ hf, hν']
  · simp_rw [isAdmissible_ofUnipotent_iff σ hτ hf, hν']

/-- **L-homomorphisms over the Weil group of a number field need not be admissible.** Let the global
Weil group `W_K` act trivially on `GL₂`. For every source there is an L-homomorphism to the L-group
of `GL₂` with crossed cocycle `w ↦ !![1, log ‖w‖; 0, 1]`, and it is not admissible. Here `‖w‖` is
the norm of the image of `w` in `W_{L/K}`, for any embedding `ι` of a finite Galois extension `L/K`
in the separable closure. The failure occurs at every finite place `v` of `K`: if `w` is over the
class of a uniformizer at `v` in the idele class group of `K`, then no class over `w` has a
semisimple image. -/
theorem exists_not_isAdmissible_globalWeilGroup (ι : L →ₐ[K] SeparableClosure K)
    (σ : GlobalWeilGroup K →* Aut A)
    {τ : GlobalWeilGroup K →* Aut (GeneralLinear.coordinateHopfAlgebra ℂ 2)} [Finite τ.range]
    (hτ : τ = 1) :
    ∃ φ : LHom σ τ, ¬ φ.IsAdmissible ∧
      (∀ w, GeneralLinear.pointsMulEquiv 2 (φ.cocycle w) = transvectionUnit (zero_ne_one' (Fin 2))
        (Real.log (relativeGlobalWeilAbsNorm K L (ι.globalWeilToRelative w) : ℝ≥0) : ℂ)) ∧
      ∀ (v : HeightOneSpectrum (𝓞 K)) (ϖ : (v.adicCompletion K)ˣ),
        Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1) → ∀ c : LGroup.ConjClass σ ℂ,
          relativeGlobalWeilToIdeleClass K L (ι.globalWeilToRelative c.right) =
            IdeleClassGroup.ofAdicCompletion (𝓞 K) K v ϖ → ¬ (φ.mapConjClass c).IsSemisimple := by
  obtain ⟨φ, hφ, hs, ha⟩ := exists_isSemisimple_mapConjClass_iff_relativeGlobalWeilAbsNorm
    ι.globalWeilToRelative σ hτ
  refine ⟨φ, fun h ↦ ?_, hφ, fun v ϖ hϖ c hc h ↦ ?_⟩
  · -- The norm is surjective, so it has values different from `1`.
    obtain ⟨u, hu⟩ := exists_ne (1 : ℝ≥0ˣ)
    obtain ⟨w, rfl⟩ := (relativeGlobalWeilAbsNorm_surjective K L).comp
      ι.isOpenQuotientMap_globalWeilToRelative.surjective u
    exact hu (ha.1 h w)
  · have hv := coe_relativeGlobalWeilAbsNorm_of_transfer_eq_ofAdicCompletion v hϖ
      ((ideleClassExtension_relativeGlobalWeilToIdeleClass _).symm.trans (congrArg _ hc))
    rw [(hs c).1 h, Units.val_one, NNReal.coe_one, eq_comm, Nat.cast_eq_one,
      Ideal.absNorm_eq_one_iff] at hv
    exact v.isPrime.ne_top hv

end TauCeti.Langlands.LHom
