/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.GeneralLinear
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.NormalSubgroup.Basic
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.CentralCharacter
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.FixedCentralCharacter
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Restriction
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix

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
component are the twists of `σ` by unramified characters. Moreover `σ` is projective and injective
among the smooth representations with the same central character, if the centre acts on `σ` by
scalars.

The admissibility of the restriction holds over every field in which the cardinality of the residue
field of `F` is not zero.

## Main results

* `TauCeti.hasCofinalUnitProOrder_unitDetSubgroup`: the compact open subgroups of `GL_n(F)°` form a
  neighbourhood basis of `1`, and their pro-orders are invertible wherever the cardinality of the
  residue field is.
* `Representation.HasCompactMatrixCoefficientsModCenter.comp_unitDetSubgroup`,
  `Representation.HasCompactMatrixCoefficientsModCenter.isAdmissible_comp_unitDetSubgroup`: the
  restriction to `GL_n(F)°` is compact and admissible.
* `isCompl_isotypicComponentSubrepOfNormal_rejectOfNormal_generalLinear`, in the namespace
  `Representation.HasCompactMatrixCoefficientsModCenter`: the splitting of the smooth
  representations of `GL_n(F)`.
* `Representation.isotypicComponentSubrepOfNormal_unitDetSubgroup_eq_top_iff`: the irreducible
  representations in the component of `σ` are its unramified twists.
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

variable (F ι) in
/-- If the cardinality of the residue field of `F` is invertible in `A`, then the compact open
subgroups of `GL_n(F)°` whose pro-order is invertible in `A` form a neighbourhood basis of `1`. -/
theorem TauCeti.hasCofinalUnitProOrder_unitDetSubgroup {A : Type*} [Semiring A]
    (hq : IsUnit (Nat.card 𝓀[F] : A)) : HasCofinalUnitProOrder A (unitDetSubgroup F ι) :=
  (GeneralLinear.hasCofinalUnitProOrder F ι hq).openSubgroup ⟨_, isOpen_unitDetSubgroup F ι⟩

namespace Representation

/-- The centre of `GL_n(F)` acts by scalars on every irreducible smooth representation over an
uncountable algebraically closed field. -/
private theorem exists_forall_apply_eq_smul_of_mem_center {k V : Type*} [Field k] [IsAlgClosed k]
    [Uncountable k] [AddCommGroup V] [Module k V] (ρ : Representation k (GL ι F) V)
    [ρ.IsIrreducible] [IsSmooth ρ] :
    ∀ z ∈ Subgroup.center (GL ι F), ∃ c : k, ∀ v, ρ z v = c • v := by
  obtain ⟨ω, ⟨-, hω⟩, -⟩ := IsIrreducible.existsUnique_centralCharacter_of_isSmooth (ρ := ρ)
    fun _ ↦ QuotientGroup.countable_of_isOpen
  exact fun z hz ↦ ⟨ω ⟨z, hz⟩, hω ⟨z, hz⟩⟩

/-- The restriction to `GL_n(F)°` of a representation of `GL_n(F)` that is compact modulo the centre
is compact. -/
instance HasCompactMatrixCoefficientsModCenter.comp_unitDetSubgroup {A V : Type*} [CommSemiring A]
    [AddCommMonoid V] [Module A V] (ρ : Representation A (GL ι F) V)
    [HasCompactMatrixCoefficientsModCenter ρ] :
    HasCompactMatrixCoefficients (ρ.comp (unitDetSubgroup F ι).subtype) :=
  comp_subtype (isOpen_unitDetSubgroup F ι) (isCompact_unitDetSubgroup_inf_center F ι)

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

variable (F 𝕜) in
/-- A star-ordered field has characteristic zero, so the cardinality of the residue field of `F` is
invertible in it. -/
private theorem isUnit_natCard_residueField : IsUnit (Nat.card 𝓀[F] : 𝕜) := by
  have : CharZero 𝕜 := AddMonoidWithOne.toCharZero
  exact (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit

namespace HasCompactMatrixCoefficientsModCenter

/-- **The component of an irreducible representation `σ` of `GL_n(F)` that is compact modulo the
centre splits off every smooth representation**: over a star-ordered field, every smooth
representation of `GL_n(F)` is the direct sum of the isotypic component and the reject of the
restriction of `σ` to `GL_n(F)°`. -/
theorem isCompl_isotypicComponentSubrepOfNormal_rejectOfNormal_generalLinear
    (ρ : Representation 𝕜 (GL ι F) V) [IsSmooth ρ] (σ : Representation 𝕜 (GL ι F) W)
    [HasCompactMatrixCoefficientsModCenter σ] [σ.IsIrreducible] :
    IsCompl (ρ.isotypicComponentSubrepOfNormal σ (unitDetSubgroup F ι))
      (ρ.rejectOfNormal σ (unitDetSubgroup F ι)) :=
  have hq := isUnit_natCard_residueField F 𝕜
  have := isAdmissible_comp_unitDetSubgroup hq σ
  isCompl_isotypicComponentSubrepOfNormal_rejectOfNormal ρ σ
    (hasCofinalUnitProOrder_unitDetSubgroup F ι hq)

end HasCompactMatrixCoefficientsModCenter

/-- **The irreducible representations in the component of `σ` are its unramified twists.** Let `ρ`
and `σ` be irreducible smooth representations of `GL_n(F)` over an uncountable algebraically closed
field. Then `ρ` is its own isotypic component for the restriction of `σ` to `GL_n(F)°` exactly when
it is equivalent to the twist of `σ` by a character that is trivial on `GL_n(F)°`. -/
theorem isotypicComponentSubrepOfNormal_unitDetSubgroup_eq_top_iff {k V W : Type*} [Field k]
    [IsAlgClosed k] [Uncountable k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k (GL ι F) V} [ρ.IsIrreducible] [IsSmooth ρ]
    {σ : Representation k (GL ι F) W} [σ.IsIrreducible] [IsSmooth σ] :
    ρ.isotypicComponentSubrepOfNormal σ (unitDetSubgroup F ι) = ⊤ ↔
      ∃ χ : GL ι F →* kˣ, unitDetSubgroup F ι ≤ χ.ker ∧ Nonempty ((charTwist χ σ).Equiv ρ) :=
  isotypicComponentSubrepOfNormal_eq_top_iff_exists_equiv_charTwist
    σ.exists_forall_apply_eq_smul_of_mem_center ρ.exists_forall_apply_eq_smul_of_mem_center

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
    ∃ g : IntertwiningMap σ τ, p.comp g = f :=
  HasCompactMatrixCoefficients.exists_comp_eq_of_surjective_of_apply_eq_smul
    (hasCofinalUnitProOrder_unitDetSubgroup F ι (isUnit_natCard_residueField F 𝕜)) hσ hτ p hp f

/-- **Finitely generated representations of `GL_n(F)` that are compact modulo the centre are
injective for a fixed central character.** This applies to irreducible representations. If the
centre acts on `σ` and on the smooth representation `τ` through `ω`, then maps from a
subrepresentation of `τ` to `σ` extend to `τ`. -/
theorem HasCompactMatrixCoefficientsModCenter.exists_comp_eq_of_injective_generalLinear
    [Module.Finite 𝕜[GL ι F] σ.asModule] (hσ : ∀ (z : Subgroup.center (GL ι F)) w, σ z w = ω z • w)
    (hτ : ∀ (z : Subgroup.center (GL ι F)) v, τ z v = ω z • v)
    (i : IntertwiningMap τ' τ) (hi : Function.Injective i) (f : IntertwiningMap τ' σ) :
    ∃ g : IntertwiningMap τ σ, g.comp i = f :=
  have : IsAdmissible (σ.comp (unitDetSubgroup F ι).subtype) :=
    isAdmissible_comp_subtype
      (GeneralLinear.hasCofinalUnitProOrder F ι (isUnit_natCard_residueField F 𝕜))
      (isOpen_unitDetSubgroup F ι) (isCompact_unitDetSubgroup_inf_center F ι)
      fun z hz ↦ ⟨ω ⟨z, hz⟩, hσ ⟨z, hz⟩⟩
  HasCompactMatrixCoefficients.exists_comp_eq_of_injective_of_apply_eq_smul
    (hasCofinalUnitProOrder_unitDetSubgroup F ι (isUnit_natCard_residueField F 𝕜)) hσ hτ i hi f

end Representation
