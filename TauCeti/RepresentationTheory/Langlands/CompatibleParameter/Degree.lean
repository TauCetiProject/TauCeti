/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
public import TauCeti.RepresentationTheory.Langlands.CompatibleParameter.Basic
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Semisimple
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Coroot.Simple
import TauCeti.Algebra.Group.Conj
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Compatible parameters that factor through the degree

Let `F` be a function field over a finite field `𝔽`, let `W_F` be its Weil group, formed in a normal
extension `E` of `F` in which the algebraic closure of `𝔽` is infinite, and let a finite group `Q`
act on an affine group `G` over a commutative ring `k`, usually a field. An element `x` of
`G(k) ⋊ Q` gives the homomorphism `w ↦ x ^ deg w` from `W_F` to `G(K) ⋊ Q`, for every commutative
algebra `K` over `k` (`TauCeti.Langlands.degreeParameter`). Here `deg w` is an integer; in Lean it
is `(TauCeti.WeilGroup.degree 𝔽 F E w).toAdd`. If `K` is a field and `x` is semisimple over `K`,
this is a compatible global parameter, unramified at all places, whose class at a place `P` is that
of `x ^ deg P`.

For example, let `G` be `SL₂`, the dual group of `PGL₂`, and let `v` be a unit of `k`. The element
`x = diag(v, v⁻¹)` gives a parameter with the class of `diag(v ^ deg P, v ^ (- deg P))` at `P`. Let
`k` be an algebraic closure of `ℚ`, and let `v` be a square root of the number `q` of elements of
`𝔽`. The residue field at `P` has `q_P = q ^ deg P` elements, by
`TauCeti.Place.natCard_residueField`, so `v ^ deg P` is a square root of `q_P`. The Satake
isomorphism of `PGL₂` at `P` depends on the choice of such a square root. If it is normalized by
`v ^ deg P` at each `P`, then the class above is the Satake class at `P` of the trivial
representation of `PGL₂`. With the normalization fixed, the other square root `-v` of `q` gives
instead the Satake classes of the character `χ ∘ det`, where `χ` is the unramified quadratic
character with value `(-1) ^ deg P` at the uniformizers of `F_P`.

## Main definitions

* `TauCeti.Langlands.degreeParameter`: the homomorphism `w ↦ x ^ deg w`.

## Main results

* `TauCeti.Langlands.isCompatibleParameter_degreeParameter`: it is a compatible parameter if `x` is
  semisimple over `K`.
* `TauCeti.Langlands.isCompatibleParameter_degreeParameter_specialLinear`: the example of `SL₂`.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §9.1.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct WithConv TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra
open TauCeti.Langlands.LGroup

namespace TauCeti.Langlands

universe u

variable {𝔽 F E : Type*} [Field 𝔽] [Fintype 𝔽] [Field F] [Field E] [Algebra F E]
  [Algebra 𝔽 E] [Infinite (algebraicClosure 𝔽 E)] {k Q K : Type u} [Group Q]

section Definition

variable [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {ρ : Q →* Aut H} [CommRing K] [Algebra k K]

variable (𝔽 F E K) in
/-- **The parameter of an element `x` of `G(k) ⋊ Q`**, which sends an element `w` of the Weil group
to the image of `x ^ n` in `G(K) ⋊ Q`, where `n` is the integer `(WeilGroup.degree 𝔽 F E w).toAdd`.
-/
def degreeParameter (x : LGroup ρ k) : WeilGroup 𝔽 F E →* LGroup ρ K :=
  (zpowersHom _ (mapValue ρ (Algebra.ofId k K) x)).comp (WeilGroup.degree 𝔽 F E)

/-- The value of the parameter of `x` at `w` is the image of `x ^ n`, where `n` is the degree of `w`
as an integer. -/
@[simp]
theorem degreeParameter_apply (x : LGroup ρ k) (w : WeilGroup 𝔽 F E) :
    degreeParameter 𝔽 F E K x w =
      mapValue ρ (Algebra.ofId k K) (x ^ (WeilGroup.degree 𝔽 F E w).toAdd) := by
  rw [degreeParameter, MonoidHom.comp_apply, zpowersHom_apply, map_zpow]

/-- The parameter of the identity is trivial. -/
@[simp]
theorem degreeParameter_one : degreeParameter 𝔽 F E K (1 : LGroup ρ k) = 1 :=
  MonoidHom.ext fun w ↦ by simp

end Definition

variable [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {ρ : Q →* Aut H} [Field K] [Algebra k K]
  [Algebra 𝔽 F] [Normal F E] [∀ P : Place 𝔽 F, Finite P.ResidueField] [Finite Q]
  [TopologicalSpace Q]

/-- **The parameter of an element `x` which is semisimple over `K` is a compatible global
parameter**, unramified at all places, for the classes of the elements `x ^ deg P`. The
homomorphism `η : W_F → Q` is determined by the component of `x` in `Q`. -/
theorem isCompatibleParameter_degreeParameter (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [Algebra R K] {η : WeilGroup 𝔽 F E →ₜ* Q} {x : LGroup ρ k}
    (hx : IsSemisimplePoint (ConstantGroup.semidirectPoint ρ K (mapValue ρ (Algebra.ofId k K) x)))
    (hη : ∀ w, η w = x.right ^ (WeilGroup.degree 𝔽 F E w).toAdd) :
    IsCompatibleParameter R η ∅ (fun P ↦ ConjClasses.mk (x ^ P.degree))
      (degreeParameter 𝔽 F E K x) where
  right_apply w := by rw [degreeParameter_apply, mapValue_right, zpow_right, hη]
  fgContinuousOnCompacts_left a := by
    have h : IsLocallyConstant (WeilGroup.degree 𝔽 F E) :=
      (IsLocallyConstant.iff_continuous _).2 (WeilGroup.continuous_degree 𝔽 F E)
    simp only [degreeParameter_apply]
    exact .of_isLocallyConstant (h.comp fun n ↦
      (mapValue ρ (Algebra.ofId k K) (x ^ n.toAdd)).left.ofConv a)
  isSemisimpleHom := by
    -- The degrees form a cyclic group, generated by the degree of an element `w₀`.
    obtain ⟨⟨_, w₀, rfl⟩, hw₀⟩ :=
      IsCyclic.exists_generator (α := (WeilGroup.degree 𝔽 F E).range)
    refine isSemisimpleHom_of_forall_exists_zpow (γ₀ := w₀) (fun w ↦ ?_) ?_
    · obtain ⟨n, hn⟩ := hw₀ ⟨_, w, rfl⟩
      refine ⟨n, ?_⟩
      have hn : WeilGroup.degree 𝔽 F E w = WeilGroup.degree 𝔽 F E (w₀ ^ n) := by
        simpa using (congrArg Subtype.val hn).symm
      rw [degreeParameter_apply, degreeParameter_apply, hn]
    · rw [degreeParameter_apply, map_zpow, map_zpow]
      exact hx.zpow _
  apply_eq_one _ i hi := by rw [degreeParameter_apply, hi.degree_eq]; simp
  isSemisimplePoint_apply _ _ _ := by
    rw [degreeParameter_apply, map_zpow, map_zpow]
    exact hx.zpow _
  map_eq_mk _ Φ hΦ := by
    rw [degreeParameter_apply, hΦ.degree_eq]
    simp [ConjClasses.map_mk]

/-- **The parameter of `diag(v, v⁻¹)` in `SL₂`** is a compatible global parameter for the classes of
`diag(v ^ deg P, v ^ (- deg P))`. Here `Q` acts trivially on `SL₂`. If `v` is the square root of the
number of elements of `𝔽` that normalizes the Satake isomorphisms, these are the Satake classes of
the trivial representation of `PGL₂`; see the introduction to this file for the other square
root. -/
theorem isCompatibleParameter_degreeParameter_specialLinear (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [Algebra R K] (v : kˣ) :
    IsCompatibleParameter (ρ := (1 : Q →* Aut (SpecialLinear.coordinateHopfAlgebra k 2))) R
      (1 : WeilGroup 𝔽 F E →ₜ* Q) ∅
      (fun P ↦ ConjClasses.mk (inl ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm
        (Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one (v ^ P.degree)))))
      (degreeParameter 𝔽 F E K (inl ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm
        (Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one v)))) := by
  have hx : IsSemisimplePoint (ConstantGroup.semidirectPoint
      (1 : Q →* Aut (SpecialLinear.coordinateHopfAlgebra k 2)) K
      (mapValue _ (Algebra.ofId k K) (inl ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm
        (Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one v))))) := by
    -- The matrix is a value of the coroot, which is a cocharacter.
    rw [← SpecialLinear.pointsMulEquiv_pointsHom_simpleCorootCocharacter_zero (R := k),
      MulEquiv.symm_apply_apply, mapValue_inl, Cocharacter.mapValue_pointsHom,
      ConstantGroup.semidirectPoint_inl]
    refine .mapDomain ?_ _
    simpa using (isSemisimplePoint_mul_pointsHom_iff
      (SpecialLinear.simpleCorootCocharacter 1 k 0) _ (.one_left _)).2 isSemisimplePoint_one
  simpa only [← map_pow, Matrix.SpecialLinearGroup.diag2nUnit_pow] using
    isCompatibleParameter_degreeParameter (𝔽 := 𝔽) (F := F) (E := E) (K := K) R hx
      (η := 1) (by simp)

end TauCeti.Langlands
