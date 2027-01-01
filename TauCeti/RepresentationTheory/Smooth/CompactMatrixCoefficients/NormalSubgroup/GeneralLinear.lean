/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.GeneralLinear
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.NormalSubgroup.Basic
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.FixedCentralCharacter
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Restriction

/-!
# Splitting off representations of `GL_n(F)` that are compact modulo the centre

Let `F` be a nonarchimedean local field, `𝕜` a star-ordered field, for instance `ℚ`, `ℝ` or `ℂ`, and
`σ` an irreducible representation of `GL_n(F)` over `𝕜` that is compact modulo the centre. Let
`GL_n(F)°` be the open normal subgroup of the matrices whose determinant is a unit
(`TauCeti.unitDetSubgroup`). The characters of `GL_n(F)` that are trivial on `GL_n(F)°` are the
unramified ones.

The restriction of `σ` to `GL_n(F)°` is compact and admissible. So every smooth representation of
`GL_n(F)` is the direct sum of its isotypic component for this restriction and a complement. If `𝕜`
is algebraically closed and uncountable, such as `ℂ`, then the irreducible representations in the
component are the twists of `σ` by unramified characters
(`isotypicComponentSubrepOfNormal_unitDetSubgroup_eq_top_iff_exists_equiv_charTwist`, in the
namespace `Representation`). Moreover `σ` is projective and injective among the smooth
representations with the same central character, if the centre acts on `σ` by scalars.

The admissibility of the restriction holds over every field in which the cardinality of the residue
field of `F` is not zero.

## Main results

* `hasCompactMatrixCoefficients_comp_unitDetSubgroup` and `isAdmissible_comp_unitDetSubgroup`, in
  the namespace `Representation.HasCompactMatrixCoefficientsModCenter`: the restriction to
  `GL_n(F)°` is compact and admissible.
* `Representation.isCompl_isotypicComponentSubrepOfNormal_rejectOfNormal_generalLinear`: the
  splitting of the smooth representations of `GL_n(F)`.
* `Representation.HasCompactMatrixCoefficientsModCenter.exists_comp_eq_of_surjective_generalLinear`,
  `Representation.HasCompactMatrixCoefficientsModCenter.exists_comp_eq_of_injective_generalLinear`:
  projectivity and injectivity for a fixed central character.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter II, §3.
* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, Theorem 5.4.1.
-/

public section

open TauCeti Matrix
open scoped MonoidAlgebra ValuativeRel

variable {F ι : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype ι] [DecidableEq ι]

namespace Representation

/-- The restriction to `GL_n(F)°` of a representation of `GL_n(F)` that is compact modulo the centre
is compact. -/
instance HasCompactMatrixCoefficientsModCenter.hasCompactMatrixCoefficients_comp_unitDetSubgroup
    {A V : Type*} [CommSemiring A] [AddCommMonoid V] [Module A V] (ρ : Representation A (GL ι F) V)
    [HasCompactMatrixCoefficientsModCenter ρ] :
    HasCompactMatrixCoefficients (ρ.comp (unitDetSubgroup F ι).subtype) :=
  hasCompactMatrixCoefficients_comp_subtype (isOpen_unitDetSubgroup F ι)
    (isCompact_unitDetSubgroup_inf_center F ι)

/-- The restriction to `GL_n(F)°` of an irreducible representation of `GL_n(F)` that is compact
modulo the centre is admissible, over every field in which the cardinality of the residue field of
`F` is not zero. -/
theorem HasCompactMatrixCoefficientsModCenter.isAdmissible_comp_unitDetSubgroup {k W : Type*}
    [Field k] [AddCommGroup W] [Module k W] (hq : IsUnit (Nat.card 𝓀[F] : k))
    (σ : Representation k (GL ι F) W) [HasCompactMatrixCoefficientsModCenter σ]
    [σ.IsIrreducible] : IsAdmissible (σ.comp (unitDetSubgroup F ι).subtype) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  have := finiteIndex_unitDetSubgroup_sup_zpowers_scalar (ι := ι) hϖ
  exact isAdmissible_comp_subtype_of_isIrreducible (GeneralLinear.hasCofinalUnitProOrder F ι hq)
    (isOpen_unitDetSubgroup F ι) (isCompact_unitDetSubgroup_inf_center F ι)
    (Z := Subgroup.zpowers (GeneralLinearGroup.scalar ι ϖ))
    (Subgroup.zpowers_le.2 (scalar_mem_center ϖ))

variable {𝕜 V W : Type*} [Field 𝕜] [StarRing 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- **The component of an irreducible representation `σ` of `GL_n(F)` that is compact modulo the
centre splits off every smooth representation**: over a star-ordered field, every smooth
representation of `GL_n(F)` is the direct sum of the isotypic component and the reject of the
restriction of `σ` to `GL_n(F)°`. -/
theorem isCompl_isotypicComponentSubrepOfNormal_rejectOfNormal_generalLinear
    (ρ : Representation 𝕜 (GL ι F) V) [IsSmooth ρ] (σ : Representation 𝕜 (GL ι F) W)
    [HasCompactMatrixCoefficientsModCenter σ] [σ.IsIrreducible] :
    IsCompl (ρ.isotypicComponentSubrepOfNormal σ (unitDetSubgroup F ι))
      (ρ.rejectOfNormal σ (unitDetSubgroup F ι)) := by
  have : CharZero 𝕜 := AddMonoidWithOne.toCharZero
  have hq : IsUnit (Nat.card 𝓀[F] : 𝕜) := isUnit_natCast_of_ne_zero 𝕜 Nat.card_pos.ne'
  have := HasCompactMatrixCoefficientsModCenter.isAdmissible_comp_unitDetSubgroup hq σ
  exact isCompl_isotypicComponentSubrepOfNormal_rejectOfNormal ρ σ
    (hasCofinalUnitProOrder_unitDetSubgroup F ι hq)

variable {U U' : Type*} [AddCommGroup U] [Module 𝕜 U] [AddCommGroup U'] [Module 𝕜 U']
  {τ : Representation 𝕜 (GL ι F) U} {τ' : Representation 𝕜 (GL ι F) U'} [IsSmooth τ]
  {σ : Representation 𝕜 (GL ι F) W} [HasCompactMatrixCoefficientsModCenter σ]
  {ω : Subgroup.center (GL ι F) → 𝕜}

/-- **Representations of `GL_n(F)` that are compact modulo the centre are projective for a fixed
central character.** If the centre acts on `σ` and on the smooth representation `τ` through `ω`,
then maps from `σ` to a quotient of `τ` lift to `τ`. -/
theorem HasCompactMatrixCoefficientsModCenter.exists_comp_eq_of_surjective_generalLinear
    (hσ : ∀ (z : Subgroup.center (GL ι F)) w, σ z w = ω z • w)
    (hτ : ∀ (z : Subgroup.center (GL ι F)) v, τ z v = ω z • v)
    (p : IntertwiningMap τ τ') (hp : Function.Surjective p) (f : IntertwiningMap σ τ') :
    ∃ g : IntertwiningMap σ τ, p.comp g = f := by
  have : CharZero 𝕜 := AddMonoidWithOne.toCharZero
  exact HasCompactMatrixCoefficients.exists_comp_eq_of_surjective_of_apply_eq_smul
    (hasCofinalUnitProOrder_unitDetSubgroup F ι (isUnit_natCast_of_ne_zero 𝕜 Nat.card_pos.ne'))
    hσ hτ p hp f

/-- **Finitely generated representations of `GL_n(F)` that are compact modulo the centre are
injective for a fixed central character.** This applies to irreducible representations. If the
centre acts on `σ` and on the smooth representation `τ` through `ω`, then maps from a
subrepresentation of `τ` to `σ` extend to `τ`. -/
theorem HasCompactMatrixCoefficientsModCenter.exists_comp_eq_of_injective_generalLinear
    [Module.Finite 𝕜[GL ι F] σ.asModule] (hσ : ∀ (z : Subgroup.center (GL ι F)) w, σ z w = ω z • w)
    (hτ : ∀ (z : Subgroup.center (GL ι F)) v, τ z v = ω z • v)
    (i : IntertwiningMap τ' τ) (hi : Function.Injective i) (f : IntertwiningMap τ' σ) :
    ∃ g : IntertwiningMap τ σ, g.comp i = f := by
  have : CharZero 𝕜 := AddMonoidWithOne.toCharZero
  have hq : IsUnit (Nat.card 𝓀[F] : 𝕜) := isUnit_natCast_of_ne_zero 𝕜 Nat.card_pos.ne'
  have : IsAdmissible (σ.comp (unitDetSubgroup F ι).subtype) :=
    isAdmissible_comp_subtype (GeneralLinear.hasCofinalUnitProOrder F ι hq)
      (isOpen_unitDetSubgroup F ι) (isCompact_unitDetSubgroup_inf_center F ι)
      fun z hz ↦ ⟨ω ⟨z, hz⟩, hσ ⟨z, hz⟩⟩
  exact HasCompactMatrixCoefficients.exists_comp_eq_of_injective_of_apply_eq_smul
    (hasCofinalUnitProOrder_unitDetSubgroup F ι hq) hσ hτ i hi f

end Representation
