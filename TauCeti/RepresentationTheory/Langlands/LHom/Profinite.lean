/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.Profinite
public import TauCeti.RepresentationTheory.Langlands.LHom.Admissible
import TauCeti.Topology.Algebra.PointTopology.NoSmallSubgroups

/-!
# L-homomorphisms over a profinite group with complex coefficients

Let `W` be a profinite group, for example the absolute Galois group of a field, and let `E` be `ℂ`,
or more generally a normed field with `‖n • x‖ = |n| * ‖x‖` for integers `n`. This file shows that
every L-homomorphism between L-groups over `W` with coefficients in `E` is admissible, if the target
group is of finite type and `W` acts on it through a finite quotient.

By `TauCeti.Langlands.LHom.IsAdmissible.comap` the pull-back along a continuous homomorphism
`W' → W` is then admissible too. For the homomorphism from the Weil group of a field to its Galois
group this is the inflation of an L-homomorphism of Galois forms. An L-homomorphism over the Weil
group itself need not be admissible, and neither need one over the Galois group with `p`-adic
coefficients: see
`TauCeti.Langlands.LHom.not_isAdmissible_ofUnipotent_weilUnramifiedCharacter_log_natCard`,
`TauCeti.Langlands.LHom.not_isAdmissible_ofUnipotent_relativeGlobalWeilAbsNorm` and
`TauCeti.Langlands.LHom.not_isAdmissible_ofUnipotent_localCyclotomicCharacter_of_numberField`.

The crossed cocycle of an L-homomorphism with these coefficients is locally constant if `W` is only
nonarchimedean, for example a Weil group.

## Main results

* `TauCeti.Langlands.LHom.isLocallyConstant_cocycle`: the cocycle of an L-homomorphism with complex
  coefficients is locally constant, if the target group is of finite type and `W` acts on it through
  a finite quotient.
* `TauCeti.Langlands.LHom.isAdmissible_of_compactSpace`: L-homomorphisms over a profinite group with
  complex coefficients are admissible.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 15.1.
-/

public section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

/-- **The cocycle of an L-homomorphism with complex coefficients is locally constant.** Here `W` is
a nonarchimedean group, for example the Galois group or the Weil group of a field, the target group
is of finite type and `W` acts on it through a finite quotient. The coefficients can be any normed
commutative ring with `‖n • x‖ = |n| * ‖x‖` for integers `n`. -/
theorem isLocallyConstant_cocycle {E : Type u} [NormedCommRing E] [NormSMulClass ℤ E]
    {A B : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E B] {W : Type*} [Group W]
    [TopologicalSpace W] [NonarchimedeanGroup W] {σ : W →* Aut A} {τ : W →* Aut B}
    [Finite τ.range] (φ : LHom σ τ) : IsLocallyConstant φ.cocycle := by
  have : (pointsAction τ E).ker.FiniteIndex :=
    Subgroup.finiteIndex_of_le (ker_le_ker_pointsAction τ E)
  exact CrossedCocycle.isLocallyConstant_of_hasNoSmallSubgroups φ.continuous_cocycle
    PointTopology.hasNoSmallSubgroups

/-- **L-homomorphisms over a profinite group with complex coefficients are admissible.** -/
theorem isAdmissible_of_compactSpace {E : Type u} [NormedField E] [NormSMulClass ℤ E] [CharZero E]
    {A B : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E B] {W : Type*} [Group W]
    [TopologicalSpace W] [NonarchimedeanGroup W] [CompactSpace W] {σ : W →* Aut A}
    {τ : W →* Aut B} [Finite τ.range] (φ : LHom σ τ) : φ.IsAdmissible :=
  isAdmissible_iff.mpr fun w ↦ by
    rw [pointHom_inr]
    exact CrossedCocycle.isSemisimple_lGroup_mk φ.continuous_cocycle w

end TauCeti.Langlands.LHom
