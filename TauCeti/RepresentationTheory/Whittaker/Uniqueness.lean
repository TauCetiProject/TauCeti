/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Dual.SesquilinearForm
public import TauCeti.RepresentationTheory.Whittaker.InverseTranspose
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Commutator
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.Dual.Annihilator
import TauCeti.RepresentationTheory.Smooth.Dual.Biduality
import TauCeti.RepresentationTheory.Smooth.Dual.InverseTranspose
import TauCeti.RepresentationTheory.Smooth.EquivariantDistribution.GelfandKazhdan
import TauCeti.RepresentationTheory.Whittaker.GelfandKazhdan

/-!
# Uniqueness of Whittaker functionals

Let `F` be a nonarchimedean local field, `ψ` a nontrivial additive character of `F`, and `ρ` an
irreducible admissible representation of `GLₙ₊₁(F)` over an algebraically closed field of
characteristic zero. This file proves that the Whittaker functionals of `ρ` form a space of
dimension at most one. So `ρ` has at most one Whittaker model. If it has one, then `ρ` is determined
by it.

The proof combines two theorems of Gelfand and Kazhdan. The theorem on bi-equivariant distributions
(`TauCeti.apply_congrLeftₗ_antitransposeHomeomorph_eq`) gives the bound if the smooth dual of `ρ`
has a nonzero Whittaker functional. The smooth dual is equivalent to `g ↦ ρ(ᵗg⁻¹)`
(`Representation.IsIrreducible.nonempty_smoothDual_equiv_comp_inverseTranspose`), and a Whittaker
functional `ℓ` of `ρ` gives the functional `ℓ ∘ ρ(w)` of this representation, where `w` is the
permutation matrix of `i ↦ n - i`. So the smooth dual is generic if `ρ` is. If `ρ` is not generic,
there is nothing to prove.

The character has to be nontrivial: for `ψ = 1` the functionals are the linear forms on the Jacquet
module of the Borel subgroup, which has dimension `(n + 1)!` for an irreducible unramified principal
series. The coefficient field has to be algebraically closed: a character of `GL₁(F)` with values in
an extension `L` of `k`, which generate `L`, is an irreducible representation over `k` on `L`, and
its Whittaker functionals are all `k`-linear forms on `L`.

## Main results

* `Representation.IsIrreducible.isWhittakerGeneric_smoothDual_iff`: the smooth dual is generic if
  and only if `ρ` is.
* `Representation.IsIrreducible.rank_whittakerFunctionals_le_one`: uniqueness of Whittaker
  functionals.
* `Representation.IsIrreducible.whittakerModel_eq`: uniqueness of the Whittaker model.
* `Representation.IsIrreducible.nonempty_equiv_iff_whittakerModel_eq`: two generic representations
  are equivalent if and only if they have the same Whittaker model.
* `Representation.IsIrreducible.mem_whittakerModel_smoothDual_iff`: the Whittaker model of the
  smooth dual consists of the functions `g ↦ W(w ᵗg⁻¹)`.
* `Representation.IsInvariantSesqForm.isWhittakerGeneric_smoothDual_iff`: for a smooth
  representation over any topological ring, if `v ↦ B v` is a bijection onto the smooth dual for an
  invariant sesquilinear form `B`, the smooth dual is generic for the conjugate of `ψ` if and only
  if the representation is generic for `ψ`.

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

/-- **The smooth dual of a generic representation is generic**, for the same additive character:
for an irreducible admissible representation `ρ` of `GLₙ₊₁(F)` over a field of characteristic zero,
the smooth dual is generic if and only if `ρ` is. The coefficient field need not be algebraically
closed. -/
theorem IsIrreducible.isWhittakerGeneric_smoothDual_iff [IsAdmissible ρ] (hρ : ρ.IsIrreducible) :
    IsWhittakerGeneric (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual ψ ↔
      ρ.IsWhittakerGeneric ψ :=
  have ⟨e⟩ := hρ.nonempty_smoothDual_equiv_comp_inverseTranspose
  e.isWhittakerGeneric_iff.trans isWhittakerGeneric_comp_inverseTranspose_iff

variable [IsAlgClosed k]

/-- **Uniqueness of Whittaker functionals** (Gelfand and Kazhdan). Let `ρ` be an irreducible
admissible representation of `GLₙ₊₁(F)` over an algebraically closed field of characteristic zero,
for a nonarchimedean local field `F`, and let `ψ ≠ 1` be an additive character of `F`. Then the
Whittaker functionals of `ρ` form a space of dimension at most one. The bound is stated for the
rank, since `Module.finrank` is zero for spaces of infinite dimension. -/
theorem IsIrreducible.rank_whittakerFunctionals_le_one [IsAdmissible ρ] (hρ : ρ.IsIrreducible)
    (hψ : ψ ≠ 1) : Module.rank k (ρ.whittakerFunctionals ψ) ≤ 1 := by
  by_cases h : ρ.IsWhittakerGeneric ψ
  · -- the criterion of Gelfand and Kazhdan needs a functional on the smooth dual for `ψ⁻¹`
    rw [← hρ.isWhittakerGeneric_smoothDual_iff, ← isWhittakerGeneric_inv_iff,
      isWhittakerGeneric_iff_ne_bot, whittakerFunctionals_def, adjacentChar_inv,
      inv_inv (adjacentChar ψ 1)] at h
    have hG := GeneralLinear.hasCofinalUnitProOrder_of_charZero (A := k) F (Fin (n + 1))
    obtain ⟨U₀, hU₀, h₀, -⟩ := hG.exists_openSubgroup_subset Filter.univ_mem
    rw [whittakerFunctionals_def]
    exact rank_charEigenspace_dual_le_one_of_forall_congrLeftₗ_eq hG hρ
      (fun u ↦ rightTranslation_apply_of_mem_commutator hU₀ h₀
        (upperUnitriangularGroup_le_commutator (by simp) u.property))
      (τ := GeneralLinearGroup.antitransposeHomeomorph F (n + 1))
      (by simp [GeneralLinearGroup.antitranspose_mul])
      (fun T hl hr f ↦ apply_congrLeftₗ_antitransposeHomeomorph_eq hψ hl hr f) h
  · rw [isWhittakerGeneric_iff_ne_bot, not_not] at h
    rw [h, rank_bot]
    exact zero_le_one

/-- An irreducible admissible representation of `GLₙ₊₁(F)` is generic if and only if its Whittaker
functionals form a line. -/
theorem IsIrreducible.rank_whittakerFunctionals_eq_one_iff [IsAdmissible ρ] (hρ : ρ.IsIrreducible)
    (hψ : ψ ≠ 1) : Module.rank k (ρ.whittakerFunctionals ψ) = 1 ↔ ρ.IsWhittakerGeneric ψ := by
  rw [isWhittakerGeneric_iff_ne_bot, ne_eq, ← Submodule.rank_eq_zero, ← ne_eq,
    ← Cardinal.one_le_iff_ne_zero]
  exact ⟨fun h ↦ h.ge, (hρ.rank_whittakerFunctionals_le_one hψ).antisymm⟩

/-- **Uniqueness of the Whittaker model.** All nonzero Whittaker functionals of an irreducible
admissible representation of `GLₙ₊₁(F)` have the same Whittaker model. -/
theorem IsIrreducible.whittakerModel_eq [IsAdmissible ρ] (hρ : ρ.IsIrreducible) (hψ : ψ ≠ 1)
    {ℓ ℓ' : ρ.whittakerFunctionals ψ} (hℓ : ℓ ≠ 0) (hℓ' : ℓ' ≠ 0) :
    whittakerModel ℓ = whittakerModel ℓ' :=
  whittakerModel_eq_of_rank_le_one (hρ.rank_whittakerFunctionals_le_one hψ) hℓ hℓ'

/-- **A generic representation is determined by its Whittaker model.** Two irreducible admissible
representations of `GLₙ₊₁(F)` with nonzero Whittaker functionals for the same `ψ ≠ 1` are equivalent
if and only if their Whittaker models are equal. -/
theorem IsIrreducible.nonempty_equiv_iff_whittakerModel_eq {V' : Type*} [AddCommGroup V']
    [Module k V'] {ρ' : Representation k (GL (Fin (n + 1)) F) V'} [IsAdmissible ρ]
    (hρ : ρ.IsIrreducible) (hρ' : ρ'.IsIrreducible) (hψ : ψ ≠ 1) {ℓ : ρ.whittakerFunctionals ψ}
    {ℓ' : ρ'.whittakerFunctionals ψ} (hℓ : ℓ ≠ 0) (hℓ' : ℓ' ≠ 0) :
    Nonempty (ρ.Equiv ρ') ↔ whittakerModel ℓ = whittakerModel ℓ' := by
  refine ⟨fun ⟨e⟩ ↦ ?_, nonempty_equiv_of_whittakerModel_eq hℓ hℓ'⟩
  have hmod := whittakerModel_whittakerFunctionalsComap e.toIntertwiningMap
    e.toLinearEquiv.surjective ℓ'
  rw [← hmod]
  refine hρ.whittakerModel_eq hψ hℓ fun h0 ↦ hℓ' ?_
  rwa [← whittakerModel_eq_bot_iff, hmod, whittakerModel_eq_bot_iff] at h0

/-- **The Whittaker model of the smooth dual.** Let `ρ` be an irreducible admissible representation
of `GLₙ₊₁(F)`, and let `ℓ` and `ℓ'` be nonzero Whittaker functionals of `ρ` for `ψ` and of the
smooth dual for `ψ⁻¹`. Then the Whittaker model of the smooth dual consists of the functions
`g ↦ W(w ᵗg⁻¹)` for `W` in the Whittaker model of `ρ`, where `w` is the permutation matrix of
`i ↦ n - i`. -/
theorem IsIrreducible.mem_whittakerModel_smoothDual_iff [IsAdmissible ρ] (hρ : ρ.IsIrreducible)
    (hψ : ψ ≠ 1) {ℓ : ρ.whittakerFunctionals ψ} (hℓ : ℓ ≠ 0)
    {ℓ' : whittakerFunctionals (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual ψ⁻¹}
    (hℓ' : ℓ' ≠ 0) {W : (ofLinearCharacter (adjacentChar ψ⁻¹ 1)).coindV
      (upperUnitriangularGroup (Fin (n + 1)) F).subtype} :
    W ∈ whittakerModel (V := ρ.dual.smoothVectors.toSubmodule) ℓ' ↔ ∃ W' ∈ whittakerModel ℓ, ∀ g,
      W.val g = W'.val (permutationGL Fin.revPerm * GeneralLinearGroup.inverseTranspose g) := by
  have hG := GeneralLinear.hasCofinalUnitProOrder_of_charZero (A := k) F (Fin (n + 1))
  have : IsAdmissible (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual := .smoothDual hG
  have hθ := (MulEquiv.isIrreducible_comp_equiv_iff
    (GeneralLinearGroup.inverseTranspose : GL (Fin (n + 1)) F ≃* GL (Fin (n + 1)) F) ρ).2 hρ
  rw [← mem_whittakerModel_whittakerFunctionalsCompInverseTransposeEquiv_iff,
    ((hρ.smoothDual hG).nonempty_equiv_iff_whittakerModel_eq
      (V := ρ.dual.smoothVectors.toSubmodule) hθ (inv_ne_one.2 hψ) hℓ'
      ((whittakerFunctionalsCompInverseTransposeEquiv ρ ψ).map_ne_zero_iff.2 hℓ)).1
      hρ.nonempty_smoothDual_equiv_comp_inverseTranspose]

end Field

end Representation
