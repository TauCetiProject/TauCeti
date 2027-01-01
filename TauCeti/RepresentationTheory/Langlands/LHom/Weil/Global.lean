/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Norm
public import TauCeti.RepresentationTheory.Langlands.LHom.Weil.Local

/-!
# An L-homomorphism over the Weil group of a number field that is not admissible

Let `K` be a number field with global Weil group `W_K`, let `𝔾ₐ → G` be a closed immersion over `ℂ`,
for example the root group of `GL₂`, and let `W_K` act trivially on `G`. The logarithm of the norm
of `W_K` gives an L-homomorphism `TauCeti.Langlands.LHom.ofUnipotent` with complex coefficients. For
`G = GL₂` its point homomorphism is `(g, w) ↦ (!![1, log ‖w‖; 0, 1], w)`, by
`TauCeti.Langlands.LHom.pointsMulEquiv_ofUnipotent_cocycle`. A class over `w` has a semisimple image
only if `‖w‖ = 1`. If the class of `w` in the idele class group of `K` is that of a uniformizer at a
finite place `v`, then `‖w‖ = N(v) ≠ 1`. So the images are not semisimple at any finite place, and
the L-homomorphism is not admissible.

The Satake parameters of an automorphic representation are semisimple. So no automorphic
representation of `GL₂` can have the parameters that this L-homomorphism predicts for the lift of
the trivial representation of the trivial group, at any finite place. This is why the principle of
functoriality is formulated for admissible L-homomorphisms.

The norm of `w ∈ W_K` is the norm of its image in any relative Weil group `W_{L/K}`. The theorems on
the failure of admissibility and on the images of classes over uniformizers are stated for a group
`W` with a continuous homomorphism `p : W → W_{L/K}`, so they apply to `W_{L/K}` itself and, with
`p = AlgHom.globalWeilToRelative ι`, to `W_K`.

For the global Weil group the failure can be seen on the restrictions to the local Weil groups. The
local Weil maps `W_{K_v} → W_K` preserve the norm, so the restriction of this L-homomorphism to a
finite place `v` is the L-homomorphism of the logarithm of the norm of `W_{K_v}`. This is an
unramified homomorphism, and its L-homomorphism is not admissible. The theorems on the restriction
are stated for `W_K` itself, with its norm `TauCeti.ClassFieldTheory.continuousGlobalWeilAbsNorm K`.

The coefficients can be any topological field over `ℝ`. The formula for the restriction holds over
any commutative topological `ℝ`-algebra.

## Main results

* `TauCeti.Langlands.LHom.not_isAdmissible_ofUnipotent_relativeGlobalWeilAbsNorm`: if `p` is
  surjective, the L-homomorphism of `log ‖p ·‖` is not admissible.
* `TauCeti.Langlands.LHom.not_isSemisimple_mapConjClass_ofUnipotent_relativeGlobalWeilAbsNorm`: it
  maps no class over a uniformizer at a finite place to a semisimple class.
* `TauCeti.Langlands.LHom.ofUnipotent_globalWeilAbsNorm_comap_localWeilMap` and
  `TauCeti.Langlands.LHom.not_isAdmissible_ofUnipotent_globalWeilAbsNorm_comap_localWeilMap`: its
  restriction to a finite place, which is not admissible.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 15.1.
* J. Arthur, *The principle of functoriality*, §4.
* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§1.4 and 2.2.
-/

public section

open CategoryTheory IsDedekindDomain NumberField SemidirectProduct TauCeti.ClassFieldTheory
  TauCeti.CommHopfAlgCat TauCeti.GlobalNumberFields
open scoped NNReal ValuativeRel

namespace TauCeti.Langlands.LHom

universe u

section Relative

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalSemiring E]
  [Algebra ℝ E] [ContinuousSMul ℝ E] {A B : _root_.CommHopfAlgCat.{u} E}
  {φ : B ⟶ AdditiveGroup.coordinateHopfAlgebra E} {W : Type*} [Group W] [TopologicalSpace W]
  (σ : W →* Aut A) {τ : W →* Aut B} [Finite τ.range] (hτ : τ = 1)
  (hφ : Function.Surjective φ.hom) (p : W →ₜ* RelativeGlobalWeilGroup K L)

include hφ

/-- **L-homomorphisms over the Weil group of a number field need not be admissible.** Let `p` be a
continuous surjective homomorphism from `W` to the relative Weil group `W_{L/K}` of number fields,
for example the projection of the global Weil group `W_K`. The L-homomorphism of `ν = log ‖p ·‖` and
a closed immersion `𝔾ₐ → G` is not admissible. -/
theorem not_isAdmissible_ofUnipotent_relativeGlobalWeilAbsNorm [CharZero E]
    (hp : Function.Surjective p) : ¬ (ofUnipotent σ hτ φ ((nnrealLogUnitsHom E).comp
      ((continuousRelativeGlobalWeilAbsNorm K L).comp p))).IsAdmissible := by
  rw [isAdmissible_ofUnipotent_nnrealLogUnitsHom_iff σ hτ hφ]
  intro h
  -- The norm is surjective, so it has values different from `1`.
  obtain ⟨u, hu⟩ := exists_ne (1 : ℝ≥0ˣ)
  obtain ⟨w, rfl⟩ := (relativeGlobalWeilAbsNorm_surjective K L).comp hp u
  exact hu (by simpa using h w)

/-- **The failure at every finite place.** Let `p` be a continuous homomorphism from `W` to the
relative Weil group `W_{L/K}` of number fields, and let `c` be a class over an element `w` of `W`
such that `p w` is over the class of a uniformizer at a finite place `v` in the idele class group of
`K`. The L-homomorphism of `ν = log ‖p ·‖` and a closed immersion `𝔾ₐ → G` does not map `c` to a
semisimple class. -/
theorem not_isSemisimple_mapConjClass_ofUnipotent_relativeGlobalWeilAbsNorm
    (v : HeightOneSpectrum (𝓞 K)) {ϖ : (v.adicCompletion K)ˣ}
    (hϖ : Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1)) {c : LGroup.ConjClass σ E}
    (hc : relativeGlobalWeilToIdeleClass K L (p c.right) =
      IdeleClassGroup.ofAdicCompletion (𝓞 K) K v ϖ) :
    ¬ ((ofUnipotent σ hτ φ ((nnrealLogUnitsHom E).comp
      ((continuousRelativeGlobalWeilAbsNorm K L).comp p))).mapConjClass c).IsSemisimple := by
  rw [isSemisimple_mapConjClass_ofUnipotent_nnrealLogUnitsHom_iff σ hτ hφ,
    ContinuousMonoidHom.comp_toFun, continuousRelativeGlobalWeilAbsNorm_apply]
  intro h
  have hv := coe_relativeGlobalWeilAbsNorm_of_transfer_eq_ofAdicCompletion v hϖ
    ((ideleClassExtension_relativeGlobalWeilToIdeleClass _).symm.trans (congrArg _ hc))
  rw [h, Units.val_one, NNReal.coe_one, eq_comm, Nat.cast_eq_one, Ideal.absNorm_eq_one_iff] at hv
  exact v.isPrime.ne_top hv

end Relative

/-! ### The restriction to a finite place -/

section Restriction

variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
  (j : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))

/-- **The restriction to a finite place.** The pull-back along a local Weil map `W_{K_v} → W_K` of
the L-homomorphism of `log ‖·‖` and a homomorphism `𝔾ₐ → G` is the L-homomorphism of the logarithm
of the norm of `W_{K_v}`, that is, of the unramified homomorphism with value `log q` at Frobenius
lifts, where `q` is the cardinality of the residue field at `v`. -/
theorem ofUnipotent_globalWeilAbsNorm_comap_localWeilMap {E : Type u} [CommRing E]
    [TopologicalSpace E] [IsTopologicalSemiring E] [Algebra ℝ E] [ContinuousSMul ℝ E]
    {A B : _root_.CommHopfAlgCat.{u} E} {φ : B ⟶ AdditiveGroup.coordinateHopfAlgebra E}
    {σ : GlobalWeilGroup K →* Aut A} {τ : GlobalWeilGroup K →* Aut B} (hτ : τ = 1) :
    (ofUnipotent σ hτ φ ((nnrealLogUnitsHom E).comp (continuousGlobalWeilAbsNorm K))).comap
        j.localWeilMap =
      ofUnipotent (σ.comp (j.localWeilMap : _ →* GlobalWeilGroup K))
        (by rw [hτ, MonoidHom.one_comp]) φ (GaloisRep.weilUnramifiedCharacter (v.adicCompletion K)
          (.ofAdd (algebraMap ℝ E (Real.log (Nat.card 𝓀[v.adicCompletion K]))))) := by
  rw [ofUnipotent_comap]
  congr 1
  ext g
  rw [weilUnramifiedCharacter_log_natCard_apply]
  simp

/-- **The restriction to a finite place is not admissible.** The L-homomorphism of `log ‖·‖` over
the global Weil group and a closed immersion `𝔾ₐ → G` is not admissible after restriction to any
finite place. -/
theorem not_isAdmissible_ofUnipotent_globalWeilAbsNorm_comap_localWeilMap {E : Type u} [Field E]
    [CharZero E] [TopologicalSpace E] [IsTopologicalSemiring E] [Algebra ℝ E] [ContinuousSMul ℝ E]
    {A B : _root_.CommHopfAlgCat.{u} E} {φ : B ⟶ AdditiveGroup.coordinateHopfAlgebra E}
    {σ : GlobalWeilGroup K →* Aut A} {τ : GlobalWeilGroup K →* Aut B} [Finite τ.range] (hτ : τ = 1)
    (hφ : Function.Surjective φ.hom) :
    ¬ ((ofUnipotent σ hτ φ ((nnrealLogUnitsHom E).comp (continuousGlobalWeilAbsNorm K))).comap
        j.localWeilMap).IsAdmissible := by
  rw [ofUnipotent_globalWeilAbsNorm_comap_localWeilMap]
  exact not_isAdmissible_ofUnipotent_weilUnramifiedCharacter_log_natCard _ _ hφ

end Restriction

end TauCeti.Langlands.LHom
