/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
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

section Field

variable {k F V : Type*} [Field k] [CharZero k] [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module k V] {n : ℕ}
  {ρ : Representation k (GL (Fin (n + 1)) F) V} {ψ : AddChar F kˣ}

private theorem hasCofinalUnitProOrder_GL : HasCofinalUnitProOrder k (GL (Fin (n + 1)) F) :=
  GeneralLinear.hasCofinalUnitProOrder F _ (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit

/-- Unitriangular matrices preserve the Haar measures of `GLₙ₊₁(F)` under right translation, because
they are products of commutators. -/
private theorem rightTranslation_unitriangular (u : upperUnitriangularGroup (Fin (n + 1)) F)
    (μ : HaarMeasureWithValues k (GL (Fin (n + 1)) F)) :
    rightTranslation k k _ (u : GL (Fin (n + 1)) F) μ = μ := by
  obtain ⟨U₀, hU₀, h₀, -⟩ :=
    (hasCofinalUnitProOrder_GL (k := k) (F := F) (n := n)).exists_openSubgroup_subset
      Filter.univ_mem
  obtain ⟨a, -, ha⟩ := (Set.infinite_univ (α := F)).exists_notMem_finite (Set.toFinite {0, 1})
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
  have hu := elementarySubgroup_le_commutator_of_isUnit_sub_one (Units.mk0 a ha.1)
    (IsUnit.mk0 _ (sub_ne_zero.2 ha.2))
    (upperUnitriangularGroup_le_elementarySubgroup u.property)
  rw [rightTranslation_apply_eq_smul hU₀ h₀,
    MonoidHom.mem_ker.1 (Group.Abelianization.commutator_le_ker _ hu), Units.val_one, one_smul]

/-- **Uniqueness of Whittaker functionals, if the smooth dual is generic.** Let `ρ` be an
irreducible admissible representation of `GLₙ₊₁(F)` over an algebraically closed field of
characteristic zero, for a nonarchimedean local field `F`, and let `ψ ≠ 1` be an additive character
of `F`. If the smooth dual of `ρ` has a nonzero Whittaker functional, then the Whittaker functionals
of `ρ` form a space of dimension at most one. -/
theorem rank_whittakerFunctionals_le_one_of_isWhittakerGeneric_smoothDual [IsAlgClosed k]
    [IsAdmissible ρ] (hρ : ρ.IsIrreducible) (hψ : ψ ≠ 1)
    (h : IsWhittakerGeneric (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual ψ) :
    Module.rank k (ρ.whittakerFunctionals ψ) ≤ 1 := by
  have hinv : (adjacentChar ψ⁻¹ 1)⁻¹ = adjacentChar ψ (1 : Fin n → F) :=
    MonoidHom.ext fun u ↦ inv_eq_of_mul_eq_one_left (adjacentChar_mul_adjacentChar_inv ψ 1 u)
  rw [← isWhittakerGeneric_inv_iff, isWhittakerGeneric_iff_ne_bot, whittakerFunctionals_def,
    hinv] at h
  rw [whittakerFunctionals_def]
  exact rank_charEigenspace_dual_le_one_of_forall_congrLeftₗ_eq hasCofinalUnitProOrder_GL hρ
    rightTranslation_unitriangular (τ := GeneralLinearGroup.antitransposeHomeomorph F (n + 1))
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
  rw [whittakerFunctionals_def]
  exact rank_charEigenspace_dual_le_one_of_isInvariantSesqForm hasCofinalUnitProOrder_GL hρ hB hB0
    (fun u ↦ by simpa [adjacentChar_apply] using hψ' _) rightTranslation_unitriangular
    (τ := GeneralLinearGroup.antitransposeHomeomorph F (n + 1))
    (by simp [GeneralLinearGroup.antitranspose_mul])
    fun T hl hr f ↦ apply_congrLeftₗ_antitransposeHomeomorph_eq hψ hl hr f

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
