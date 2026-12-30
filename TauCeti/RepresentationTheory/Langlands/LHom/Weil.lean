/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Norm
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
public import TauCeti.RepresentationTheory.Langlands.LHom.Admissible
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
import TauCeti.FieldTheory.KrullTopology
import TauCeti.GroupTheory.CrossedCocycle.Continuous
import TauCeti.RepresentationTheory.Langlands.LGroup.Profinite
import TauCeti.RepresentationTheory.Langlands.LGroup.Unipotent
import TauCeti.RepresentationTheory.Langlands.LHom.Inflation
import TauCeti.Topology.Algebra.Nonarchimedean.Basic

/-!
# L-homomorphisms over the Weil group of a local field

Let `K` be a nonarchimedean local field with absolute Galois group `G_K` and Weil group `W_K`. An
L-homomorphism over `G_K` can be inflated to `W_K`. This file shows that the L-homomorphisms over
`W_K` that arise in this way are those whose crossed cocycle takes finitely many values, if the
coefficients are real or complex. It also shows that an L-homomorphism over `W_K` is admissible as
soon as its point homomorphism takes a semisimple value at one element of nonzero degree, for
example at a Frobenius lift.

Not every L-homomorphism over `W_K` is admissible. If `W_K` acts trivially on `GL₂`, then
`(g, w) ↦ (!![1, log ‖w‖; 0, 1], w)` is the point homomorphism of an L-homomorphism that is not
admissible. Its crossed cocycle takes infinitely many values, so it is not inflated from `G_K`.

## Main results

* `TauCeti.Langlands.LHom.exists_comap_weilToAbsolute_eq_iff`: the L-homomorphisms over `W_K` that
  are inflated from `G_K`.
* `TauCeti.Langlands.LHom.isAdmissible_iff_isSemisimple_of_weilDegree_ne_one`: the test of
  admissibility on one element.
* `TauCeti.Langlands.LHom.exists_not_isAdmissible_weilGroup`: an L-homomorphism with complex
  coefficients that is not admissible.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 15.1.
* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§1.4 and 2.2.
-/

public section

open CategoryTheory SemidirectProduct WithConv TauCeti.ClassFieldTheory TauCeti.CommHopfAlgCat
  TauCeti.HopfAlgebra ValuativeRel

namespace TauCeti.Langlands.LHom

universe u

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The L-homomorphisms over the Weil group that are inflated from the Galois group.** Let the
actions of `G_K` have open kernels, and let the points of the target have no small subgroups, which
holds for a target of finite type with real or complex coefficients
(`TauCeti.PointTopology.hasNoSmallSubgroups`). An L-homomorphism over the Weil group is the
inflation of one over `G_K` exactly when its crossed cocycle takes finitely many values. -/
theorem exists_comap_weilToAbsolute_eq_iff {E : Type u} [CommRing E] [TopologicalSpace E]
    {A B : _root_.CommHopfAlgCat.{u} E} {σ : Field.absoluteGaloisGroup K →* Aut A}
    {τ : Field.absoluteGaloisGroup K →* Aut B} (hB : HasNoSmallSubgroups (WithConv (B →ₐ[E] E)))
    (hσ : IsOpen (σ.ker : Set (Field.absoluteGaloisGroup K)))
    (hτ : IsOpen (τ.ker : Set (Field.absoluteGaloisGroup K)))
    {φ : LHom (σ.comp (weilToAbsolute K)) (τ.comp (weilToAbsolute K))} :
    (∃ ψ : LHom σ τ, ψ.comap ⟨weilToAbsolute K, continuous_weilToAbsolute K⟩ = φ) ↔
      (Set.range φ.cocycle).Finite := by
  have : NonarchimedeanGroup (Field.absoluteGaloisGroup K) :=
    inferInstanceAs (NonarchimedeanGroup Gal(AlgebraicClosure K/K))
  refine ⟨?_, fun hφ ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩
    refine (isLocallyConstant_cocycle hB hτ ψ).range_finite.subset ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨weilToAbsolute K w, (comap_cocycle_apply ψ ⟨_, continuous_weilToAbsolute K⟩ w).symm⟩
  have hN : IsOpen (φ.cocycle.ker : Set (WeilGroup K)) :=
    CrossedCocycle.isLocallyConstant_iff_isOpen_ker.1 <| isLocallyConstant_cocycle hB (by
      rw [← MonoidHom.comap_ker]
      exact hτ.preimage (continuous_weilToAbsolute K)) φ
  have := CrossedCocycle.finiteIndex_ker_iff.2 hφ
  obtain ⟨V, hV, hVN⟩ := exists_isOpen_comap_weilToAbsolute_le hN
  refine (exists_comap_eq_iff hB (denseRange_weilToAbsolute K) hσ hτ).2 ?_
  exact Filter.eventually_comap.2 <| Filter.mem_of_superset (hV.mem_nhds V.one_mem) fun v hv w hw ↦
    CrossedCocycle.mem_ker.1 <| hVN <| by rwa [← hw] at hv

/-- **Admissibility over the Weil group can be tested on one element.** An L-homomorphism over the
Weil group with real or complex coefficients is admissible as soon as its point homomorphism takes a
semisimple value at one element `(1, w₀)` with `w₀` of nonzero degree, for example a Frobenius
lift. -/
theorem isAdmissible_iff_isSemisimple_of_weilDegree_ne_one {E : Type u} [NormedField E]
    [NormSMulClass ℤ E] [CharZero E] {A B : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E B]
    {σ : WeilGroup K →* Aut A} {τ : WeilGroup K →* Aut B} [Finite τ.range] (φ : LHom σ τ)
    {w₀ : WeilGroup K} (hw₀ : weilDegree K w₀ ≠ 1) :
    φ.IsAdmissible ↔ LGroup.IsSemisimple (φ.pointHom (inr w₀)) := by
  let ι : WeilGroup K →ₜ* LGroup σ E := ⟨inr, continuous_inr⟩
  exact isAdmissible_iff.trans <|
    (φ.pointHom.comp ι).forall_isSemisimple_lGroup_iff_of_isCompact_ker (weilDegree K)
      (isCompact_ker_weilDegree K) hw₀

variable (K) in
/-- **L-homomorphisms over the Weil group with complex coefficients need not be admissible.** Let
the Weil group of a nonarchimedean local field act trivially on `GL₂`. For every source there is an
L-homomorphism to the L-group of `GL₂` with crossed cocycle `w ↦ !![1, log ‖w‖; 0, 1]`, and it is
not admissible. -/
theorem exists_not_isAdmissible_weilGroup {A : _root_.CommHopfAlgCat ℂ} (σ : WeilGroup K →* Aut A)
    {τ : WeilGroup K →* Aut (GeneralLinear.coordinateHopfAlgebra ℂ 2)} [Finite τ.range]
    (hτ : τ = 1) :
    ∃ φ : LHom σ τ, ¬ φ.IsAdmissible ∧ ∀ w, GeneralLinear.pointsMulEquiv 2 (φ.cocycle w) =
      transvectionUnit (zero_ne_one' (Fin 2)) (Real.log (weilAbsNorm K w : ℝˣ) : ℂ) := by
  -- The logarithm of the norm is the multiple `log q` of the degree.
  let ν : WeilGroup K →* Multiplicative ℂ :=
    (zmultiplesHom ℂ (Real.log (Nat.card 𝓀[K]) : ℂ)).toMultiplicative.comp (weilDegree K)
  have hν : Continuous ν := by
    rw [MonoidHom.coe_comp]
    exact continuous_of_discreteTopology.comp (continuous_weilDegree K)
  let f := GeneralLinear.rootSubgroupCoordinateMap (R := ℂ) (zero_ne_one' (Fin 2))
  refine ⟨ofCocycle σ (LGroup.unipotentCocycle hτ f ν) (LGroup.continuous_unipotentCocycle hτ f hν),
    fun h ↦ ?_, fun w ↦ ?_⟩
  · -- The value at an element of degree `1` is not semisimple, because `log q ≠ 0`.
    obtain ⟨w, hw⟩ := surjective_weilDegree K (.ofAdd 1)
    have hs := h.isSemisimple_pointHom_inr w
    rw [pointHom_inr, ofCocycle_cocycle, LGroup.isSemisimple_unipotentCocycle_iff hτ
      (GeneralLinear.rootSubgroupCoordinateMap_surjective _)] at hs
    have hq := (Real.log_pos (Nat.one_lt_cast.2 (one_lt_natCard_residueField (K := K)))).ne'
    exact hq (Complex.ofReal_eq_zero.1 (by simpa [ν, hw] using hs))
  · rw [ofCocycle_cocycle, LGroup.pointsMulEquiv_unipotentCocycle]
    simp [ν]

end TauCeti.Langlands.LHom
