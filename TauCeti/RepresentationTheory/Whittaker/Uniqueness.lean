/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Dual.SesquilinearForm
public import TauCeti.RepresentationTheory.Whittaker.Model
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Commutator
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.EquivariantDistribution.GelfandKazhdan
import TauCeti.RepresentationTheory.Whittaker.GelfandKazhdan
import TauCeti.Topology.Algebra.AddChar

/-!
# Uniqueness of Whittaker functionals

Let `F` be a nonarchimedean local field, `ψ` a nontrivial additive character of `F`, and `ρ` an
irreducible admissible representation of `GLₙ₊₁(F)` over an algebraically closed field of
characteristic zero. This file deduces from the theorem of Gelfand and Kazhdan on bi-equivariant
distributions that the Whittaker functionals of `ρ` form a space of dimension at most one, in two
cases:

* the smooth dual of `ρ` is generic;
* `ψ` is unitary and `ρ` has a nonzero invariant sesquilinear form, as every unitary representation
  does.

Each of the two conditions gives, if `ρ` is generic, a Whittaker functional on the smooth dual,
which the criterion of Gelfand and Kazhdan needs. In general it comes from the isomorphism of the
smooth dual with `g ↦ ρ(ᵗg⁻¹)`, which is not proved here. Since twists by characters of the
determinant do not change the Whittaker functionals
(`Representation.whittakerFunctionals_charTwist_det`), the second case also covers the
representations which are unitary up to such a twist, among them the local components of cuspidal
automorphic representations.

The character has to be nontrivial: for `ψ = 1` the functionals are the linear forms on the Jacquet
module of the Borel subgroup, which has dimension `(n + 1)!` for an irreducible unramified principal
series.

## Main results

* `Representation.IsInvariantSesqForm.isWhittakerGeneric_smoothDual_iff`: if `v ↦ B v` is a
  bijection onto the smooth dual for an invariant sesquilinear form `B`, the smooth dual is generic
  for the conjugate of `ψ` if and only if `ρ` is generic for `ψ`.
* `Representation.rank_whittakerFunctionals_le_one_of_isWhittakerGeneric_smoothDual`: uniqueness if
  the smooth dual is generic.
* `Representation.rank_whittakerFunctionals_le_one_of_isInvariantSesqForm`: uniqueness for
  representations with a nonzero invariant sesquilinear form.
* `Representation.whittakerModel_eq_of_isInvariantSesqForm`: such a complex representation has at
  most one Whittaker model.

## References

* I. M. Gelfand and D. A. Kazhdan, *Representations of the group `GL(n,K)` where `K` is a local
  field*, in: Lie groups and their representations (Budapest, 1971), Halsted, 1975, 95–118.
* J. A. Shalika, *The multiplicity one theorem for `GL_n`*, Ann. of Math. 100 (1974), 171–193.
* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GL_n`*, in:
  Lectures on automorphic L-functions, Fields Inst. Monogr. 20, Amer. Math. Soc., 2004, Lecture 4.
-/

public section

open Matrix Module TauCeti TauCeti.HaarMeasureWithValues TauCeti.UpperUnitriangularGroup

namespace Representation

/-- **Genericity of the smooth dual of a unitary representation.** Let `ρ` be a smooth
representation of `GLₙ₊₁(R)` with an invariant sesquilinear form `B` for which `v ↦ B v` is a
bijection onto the smooth dual, as for a nonzero form on an irreducible admissible representation
(`Representation.IsInvariantSesqForm.toSmoothDual_bijective`). Then the smooth dual is generic for
the conjugate `ψ'` of a character `ψ` if and only if `ρ` is generic for `ψ`. -/
theorem IsInvariantSesqForm.isWhittakerGeneric_smoothDual_iff {k R V : Type*} [CommRing k]
    [StarRing k] [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [AddCommGroup V] [Module k V]
    {n : ℕ} {ρ : Representation k (GL (Fin (n + 1)) R) V} [IsSmooth ρ] {B : V →ₗ⋆[k] V →ₗ[k] k}
    (hB : IsInvariantSesqForm ρ B) (hbij : Function.Bijective hB.toSmoothDual)
    {ψ ψ' : AddChar R kˣ} (hψ : ∀ x, star (ψ x : k) = ψ' x) :
    IsWhittakerGeneric (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual ψ' ↔
      ρ.IsWhittakerGeneric ψ := by
  rw [isWhittakerGeneric_iff_ne_bot, isWhittakerGeneric_iff_ne_bot, whittakerFunctionals_def,
    whittakerFunctionals_def, ← adjacentChar_inv, ← adjacentChar_inv]
  refine (hB.charEigenspace_dual_smoothDual_eq_bot_iff hbij _ fun u ↦ ?_).not
  rw [adjacentChar_apply, adjacentChar_apply, AddChar.inv_apply, AddChar.inv_apply, hψ]

section Field

variable {k F V : Type*} [Field k] [CharZero k] [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module k V] {n : ℕ}
  {ρ : Representation k (GL (Fin (n + 1)) F) V} {ψ : AddChar F kˣ}

/-- **Uniqueness of Whittaker functionals, if the smooth dual is generic.** Let `ρ` be an
irreducible admissible representation of `GLₙ₊₁(F)` over an algebraically closed field of
characteristic zero, for a nonarchimedean local field `F`, and let `ψ ≠ 1` be an additive character
of `F`. If the smooth dual of `ρ` has a nonzero Whittaker functional, then the Whittaker functionals
of `ρ` form a space of dimension at most one. -/
theorem rank_whittakerFunctionals_le_one_of_isWhittakerGeneric_smoothDual [IsAlgClosed k]
    [IsAdmissible ρ] (hρ : ρ.IsIrreducible) (hψ : ψ ≠ 1)
    (h : IsWhittakerGeneric (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual ψ) :
    Module.rank k (ρ.whittakerFunctionals ψ) ≤ 1 := by
  rw [← isWhittakerGeneric_inv_iff, isWhittakerGeneric_iff_ne_bot, whittakerFunctionals_def,
    adjacentChar_inv, inv_inv (adjacentChar ψ 1)] at h
  have hG := GeneralLinear.hasCofinalUnitProOrder_of_charZero (A := k) F (Fin (n + 1))
  obtain ⟨U₀, hU₀, h₀, -⟩ := hG.exists_openSubgroup_subset Filter.univ_mem
  rw [whittakerFunctionals_def]
  exact rank_charEigenspace_dual_le_one_of_forall_congrLeftₗ_eq hG hρ
    (fun u ↦ rightTranslation_apply_of_mem_commutator hU₀ h₀
      (upperUnitriangularGroup_le_commutator (by simp) u.property))
    (τ := GeneralLinearGroup.antitransposeHomeomorph F (n + 1))
    (by simp [GeneralLinearGroup.antitranspose_mul])
    (fun T hl hr f ↦ apply_congrLeftₗ_antitransposeHomeomorph_eq hψ hl hr f) h

/-- **Uniqueness of Whittaker functionals for unitary representations.** Let `ρ` be an irreducible
admissible representation of `GLₙ₊₁(F)` with a nonzero invariant sesquilinear form, over an
algebraically closed field of characteristic zero, for a nonarchimedean local field `F`. For a
unitary additive character `ψ ≠ 1` of `F` the Whittaker functionals of `ρ` form a space of dimension
at most one. -/
theorem rank_whittakerFunctionals_le_one_of_isInvariantSesqForm [IsAlgClosed k] [StarRing k]
    [IsAdmissible ρ] (hρ : ρ.IsIrreducible) {B : V →ₗ⋆[k] V →ₗ[k] k}
    (hB : IsInvariantSesqForm ρ B) (hB0 : B ≠ 0) (hψ : ψ ≠ 1)
    (hψ' : ∀ x, star (ψ x : k) = ((ψ x)⁻¹ : kˣ)) :
    Module.rank k (ρ.whittakerFunctionals ψ) ≤ 1 := by
  by_cases h : ρ.IsWhittakerGeneric ψ
  · have hG := GeneralLinear.hasCofinalUnitProOrder_of_charZero (A := k) F (Fin (n + 1))
    refine rank_whittakerFunctionals_le_one_of_isWhittakerGeneric_smoothDual hρ hψ
      ((hB.isWhittakerGeneric_smoothDual_iff (hB.toSmoothDual_bijective hρ hG hB0) (ψ := ψ⁻¹)
        (ψ' := ψ) fun x ↦ ?_).2 (isWhittakerGeneric_inv_iff.2 h))
    rw [AddChar.inv_apply, AddChar.map_neg_eq_inv, ← hψ', star_star]
  · rw [isWhittakerGeneric_iff_ne_bot, not_not] at h
    rw [h, rank_bot]
    exact zero_le_one

end Field

/-- **Uniqueness of the Whittaker model of a unitary representation.** Let `ρ` be an irreducible
admissible complex representation of `GLₙ₊₁(F)` with a nonzero invariant sesquilinear form, for a
nonarchimedean local field `F`, and let `ψ ≠ 1` be a unitary additive character of `F`. Then all
nonzero Whittaker functionals of `ρ` have the same Whittaker model. -/
theorem whittakerModel_eq_of_isInvariantSesqForm {F V : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V] {n : ℕ}
    {ρ : Representation ℂ (GL (Fin (n + 1)) F) V} [IsAdmissible ρ] (hρ : ρ.IsIrreducible)
    {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : IsInvariantSesqForm ρ B) (hB0 : B ≠ 0)
    {ψ : AddChar F Circle} (hψ : ψ ≠ 1)
    {ℓ ℓ' : ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ)} (hℓ : ℓ ≠ 0) (hℓ' : ℓ' ≠ 0) :
    whittakerModel ℓ = whittakerModel ℓ' := by
  refine whittakerModel_eq_of_rank_le_one
    (rank_whittakerFunctionals_le_one_of_isInvariantSesqForm hρ hB hB0
      (mt AddChar.circleToUnits_compAddChar_eq_one_iff.1 hψ) fun x ↦ ?_) hℓ hℓ'
  simp [← Circle.coe_inv_eq_conj]

end Representation
