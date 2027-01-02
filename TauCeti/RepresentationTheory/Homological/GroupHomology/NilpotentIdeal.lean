/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Coinflation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.PGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal.Nilpotent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Nilpotent
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.RingTheory.LocalRing.RingHom.Basic
import TauCeti.RingTheory.LocalRing.RingHom.Matrix

/-!
# Nilpotent ideals and the homology of linear groups away from `p`

Let `f : R → S` be a surjective homomorphism of associative unital rings with nilpotent kernel, and
let `p` be nilpotent in `R`. Let `k` be a commutative ring in which `p` is invertible, such as `ℚ`
or `ℤ[1/p]`. Then `f` induces isomorphisms on the homology with coefficients over `k` of the general
linear groups `GLₘ` and `GL_∞`, of the stable elementary group `E_∞` and of the Steinberg group
`St`.

In each case the homomorphism of groups is surjective, and its kernel is a locally finite
`p`-group. The positive-degree homology of such a kernel over `k` vanishes, so coinflation is an
isomorphism (`TauCeti.groupHomology.isIso_map_of_surjective_of_isPGroup_ker`).

The coefficients are arbitrary representations of the group over `S`; they need not be trivial.
This is the form needed to compare `BGL_∞(R)` and `BGL_∞(S)`, and the spaces obtained from them by
the plus construction, away from `p`.

## Main results

* `TauCeti.groupHomology.isIso_map_generalLinearGroup`: the isomorphism for `GLₘ`.
* `TauCeti.groupHomology.isIso_map_stableGeneralLinearGroup`: the isomorphism for `GL_∞`.
* `TauCeti.groupHomology.isIso_map_stableElementarySubgroup`: the isomorphism for `E_∞`.
* `TauCeti.groupHomology.isIso_map_steinbergGroup`: the isomorphism for `St`.

## References

* C. A. Weibel, *Mayer–Vietoris sequences and module structures on `NK_*`*, Algebraic K-theory,
  Evanston 1980, Lecture Notes in Mathematics 854, Springer, 1981, 466–493.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapters III and VII.
-/

public section

open CategoryTheory Rep TwoSidedIdeal

universe u v

namespace TauCeti.groupHomology

open _root_.groupHomology

/-- The common argument: a surjective homomorphism whose kernel is a `p`-group, locally finite
unless `p = 0`, induces isomorphisms on homology away from `p`. If `p = 0` is invertible in `k`,
then `k` is the zero ring and all homology vanishes. -/
private theorem isIso_map_of_isPGroup_ker {k G Q : Type u} [CommRing k] [Group G]
    [Group Q] {p : ℕ} (hpk : IsUnit (p : k))
    (φ : G →* Q) (hφ : Function.Surjective φ) (hker : IsPGroup p φ.ker)
    (hfin : p ≠ 0 → Group.IsLocallyFinite φ.ker) (A : Rep k Q) (n : ℕ) :
    IsIso (map φ (𝟙 (res φ A)) n) := by
  obtain rfl | hp₀ := eq_or_ne p 0
  · have : Subsingleton k := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (by simpa using hpk))
    have (M : ModuleCat k) : Subsingleton M := Module.subsingleton k M
    exact (ConcreteCategory.isIso_iff_bijective _).2
      ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  · have := hfin hp₀
    exact isIso_map_of_surjective_of_isPGroup_ker hpk φ hφ hker A n

/-- **The homology of `GLₘ` away from `p` is invariant under nilpotent ideals.** Let `f : R →+* S`
be a surjective ring homomorphism with nilpotent kernel, and let `p` be nilpotent in `R` and
invertible in `k`. Then `Hₙ(GLₘ(R), A) ⟶ Hₙ(GLₘ(S), A)` is an isomorphism for every representation
`A` of `GLₘ(S)` over `k`. -/
theorem isIso_map_generalLinearGroup {k : Type max u v} {R S : Type u} [CommRing k] [Ring R]
    [Ring S] {p : ℕ} (hpk : IsUnit (p : k)) (hpR : IsNilpotent (p : R)) {f : R →+* S}
    (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f))
    {m : Type v} [Fintype m] [DecidableEq m] (A : Rep k (GL m S)) (n : ℕ) :
    IsIso (map _ (𝟙 (res (Units.map (f.mapMatrix (m := m)).toMonoidHom) A)) n) := by
  have : IsLocalHom f := f.isLocalHom_of_surjective_of_isNilpotent_ker' hf hker
  rw [← asIdeal_ker] at hker
  refine isIso_map_of_isPGroup_ker hpk _ (IsLocalRing.surjective_units_map_of_local_ringHom _
    (Matrix.map_surjective hf) (f.isLocalHom_mapMatrix_of_surjective hf)) ?_ (fun hp₀ ↦ ?_) A n
  · rw [f.ker_unitsMap_mapMatrix]
    exact isPGroup_congruenceSubgroupGL hker hpR
  · rw [f.ker_unitsMap_mapMatrix]
    exact isLocallyFinite_congruenceSubgroupGL hker hp₀ hpR

variable {k R S : Type u} [CommRing k] [Ring R] [Ring S] {p : ℕ}
  (hpk : IsUnit (p : k)) (hpR : IsNilpotent (p : R)) {f : R →+* S}
  (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f))
include hpk hpR hf hker

/-- **The homology of `GL_∞` away from `p` is invariant under nilpotent ideals.** Let `f : R →+* S`
be a surjective ring homomorphism with nilpotent kernel, and let `p` be nilpotent in `R` and
invertible in `k`. Then `Hₙ(GL_∞(R), A) ⟶ Hₙ(GL_∞(S), A)` is an isomorphism for every
representation `A` of `GL_∞(S)` over `k`. -/
theorem isIso_map_stableGeneralLinearGroup (A : Rep k (StableGeneralLinearGroup S)) (n : ℕ) :
    IsIso (map _ (𝟙 (res (StableGeneralLinearGroup.map f) A)) n) := by
  have : IsLocalHom f := f.isLocalHom_of_surjective_of_isNilpotent_ker' hf hker
  rw [← asIdeal_ker] at hker
  refine isIso_map_of_isPGroup_ker hpk _ (StableGeneralLinearGroup.map_surjective f hf) ?_
    (fun hp₀ ↦ ?_) A n
  · rw [StableGeneralLinearGroup.ker_map]
    exact StableGeneralLinearGroup.isPGroup_congruenceSubgroup hker hpR
  · rw [StableGeneralLinearGroup.ker_map]
    exact StableGeneralLinearGroup.isLocallyFinite_congruenceSubgroup hker hp₀ hpR

/-- **The homology of the stable elementary group away from `p` is invariant under nilpotent
ideals**, under the same hypotheses as for `GL_∞`. -/
theorem isIso_map_stableElementarySubgroup
    (A : Rep k (StableGeneralLinearGroup.elementarySubgroup S)) (n : ℕ) :
    IsIso (map _ (𝟙 (res (StableGeneralLinearGroup.elementarySubgroupMap f) A)) n) := by
  rw [← asIdeal_ker] at hker
  -- The kernel embeds into the stable congruence subgroup of `ker f`.
  let j : (StableGeneralLinearGroup.elementarySubgroupMap f).ker →*
      StableGeneralLinearGroup.congruenceSubgroup (TwoSidedIdeal.ker f) :=
    ((Subgroup.subtype _).comp (Subgroup.subtype _)).codRestrict _ fun x ↦ by
      rw [← StableGeneralLinearGroup.ker_map, MonoidHom.mem_ker]
      exact (StableGeneralLinearGroup.coe_elementarySubgroupMap f x).symm.trans
        (congrArg Subtype.val (MonoidHom.mem_ker.1 x.property))
  have hj : Function.Injective j := (MonoidHom.injective_codRestrict _ _ _).2
    (Subtype.val_injective.comp Subtype.val_injective)
  refine isIso_map_of_isPGroup_ker hpk _
    (StableGeneralLinearGroup.elementarySubgroupMap_surjective f hf)
    ((StableGeneralLinearGroup.isPGroup_congruenceSubgroup hker hpR).of_injective j hj)
    (fun hp₀ ↦ ?_) A n
  have := StableGeneralLinearGroup.isLocallyFinite_congruenceSubgroup hker hp₀ hpR
  exact .of_injective j hj

/-- **The homology of the Steinberg group away from `p` is invariant under nilpotent ideals**,
under the same hypotheses as for `GL_∞`. -/
theorem isIso_map_steinbergGroup (A : Rep k (SteinbergGroup S)) (n : ℕ) :
    IsIso (map _ (𝟙 (res (IndexedSteinbergGroup.map (ι := ℕ) f) A)) n) :=
  isIso_map_of_isPGroup_ker hpk _ (IndexedSteinbergGroup.map_surjective hf)
    (SteinbergGroup.isPGroup_ker_map hf hker hpR)
    (SteinbergGroup.isLocallyFinite_ker_map hf hker · hpR) A n

end TauCeti.groupHomology
