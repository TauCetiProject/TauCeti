/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Clifford.Decomposition
import TauCeti.LinearAlgebra.Trace.Pi
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.RingTheory.SimpleModule.Isotypic

/-!
# The representation decomposition in Clifford's theorem

Let `N` be a normal subgroup of a group `G`, and let `W` be an irreducible
finite-dimensional representation of `G` over an arbitrary field. The isotypic components of the
restriction of `W` to `N` are indexed by the inertia cosets of any one constituent `V`, and every
component is a power of its constituent with one common positive exponent `e`. Combining these
two statements gives the classical decomposition

`Res_N W ≅ ⨁ (g : G / inertia V), e · {}^g V`.

No hypothesis is made on the order of `G`, on the characteristic, or on the endomorphisms of `V`.
The exponent `e` counts copies of `V`. It is the dimension of the space of `N`-maps from `V` to
`Res_N W` only when `V` has scalar endomorphisms, for example over an algebraically closed field:
in general each copy of `V` contributes the dimension of the endomorphism algebra of `V`. For this
reason the common exponent is found by comparing dimensions of isotypic components, which `G`
permutes transitively, and not by comparing dimensions of Hom spaces.

The quotient index is preferable to a chosen transversal: `Quotient.out g` supplies the conjugate
representative, while changing that representative changes the summand only up to isomorphism.

## Main definitions

* `FDRep.cliffordSum`: the finite sum of `e` copies of the conjugate of `V` attached to every
  inertia coset.

## Main properties

* `FDRep.finrank_cliffordSum` and `FDRep.character_cliffordSum`: its dimension and character.

## Main results

* `Representation.exists_forall_nonempty_linearEquiv_isotypicComponent`: every isotypic component
  of the restriction is the same positive number of copies of its constituent.
* `FDRep.clifford_restrict_iso_of_isAtom`: **Clifford's theorem for a specified constituent**.
* `FDRep.exists_resFDRep_iso_cliffordSum`: **Clifford's theorem, representation form**. It supplies
  a simple constituent, finiteness of its inertia quotient, a positive common multiplicity, and an
  isomorphism from the restriction to `cliffordSum`. `FDRep.clifford_restrict_iso` is another name
  for it.

## References

* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 6.
* C. W. Curtis and I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  §49.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra

universe u v

namespace FDRep

open TauCeti

/-- The finite sum of `e` copies of every conjugate of `V` indexed by the left cosets of its
inertia group. A finite product of modules is their direct sum; `FDRep.ofShrink` only returns its
possibly larger carrier to the universe in which `FDRep k N` lives. -/
noncomputable def cliffordSum {k : Type u} {G : Type v} [Field k] [Group G]
    {N : Subgroup G} [N.Normal] (V : FDRep k N) [Finite (G ⧸ inertia V)]
    (e : ℕ) : FDRep k N :=
  FDRep.ofShrink <| Representation.ofModule' (k := k) (G := N)
    ((q : G ⧸ inertia V) → Fin e →
      _root_.Representation.asModule (conjNormalFDRep (Quotient.out q) V).ρ)

/-- The dimension of `V.cliffordSum e` is the number of inertia cosets times `e` times the
dimension of `V`. -/
@[simp]
theorem finrank_cliffordSum {k : Type u} {G : Type v} [Field k] [Group G]
    {N : Subgroup G} [N.Normal] (V : FDRep k N) [Finite (G ⧸ inertia V)] (e : ℕ) :
    Module.finrank k (V.cliffordSum e) =
      Nat.card (G ⧸ inertia V) * e * Module.finrank k V := by
  classical
  let _ : Fintype (G ⧸ inertia V) := Fintype.ofFinite _
  rw [cliffordSum, finrank_ofShrink, Module.finrank_pi_fintype]
  simp_rw [Module.finrank_pi_fintype,
    (_root_.Representation.asModuleEquiv _).finrank_eq]
  simp [Nat.card_eq_fintype_card, mul_assoc]

/-- The character of `V.cliffordSum e` is `e` times the sum of the characters of its conjugate
summands. -/
@[simp]
theorem character_cliffordSum {k : Type u} {G : Type v} [Field k] [Group G]
    {N : Subgroup G} [N.Normal] (V : FDRep k N) [Finite (G ⧸ inertia V)]
    (e : ℕ) (x : N) :
    (V.cliffordSum e).character x =
      (e : k) * ∑ᶠ q : G ⧸ inertia V,
        (conjNormalFDRep (Quotient.out q) V).character x := by
  let _ : Fintype (G ⧸ inertia V) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, cliffordSum, character_ofShrink, Finset.mul_sum]
  simp only [Representation.char_ofModule'_pi, Representation.char_ofModule'_asModule,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- `FDRep.character V` and `V.ρ.character` both unfold to the trace of `V.ρ x`.
  simp only [FDRep.character, _root_.Representation.character]

end FDRep

namespace Representation

/-- **Clifford's theorem, the common number of copies.** For a finite-dimensional irreducible `ρ`
over any field there is a positive natural number `e` such that, for every irreducible
`N`-constituent `σ` of the restriction, the `σ`-isotypic component is isomorphic to `e` copies
of `σ`.

Compare `Representation.exists_forall_finrank_linearMap_eq`, which gives the common dimension of
the Hom spaces; that dimension is `e` times the dimension of the endomorphism algebra of `σ`. -/
theorem exists_forall_nonempty_linearEquiv_isotypicComponent {k : Type u} {G : Type v} [Field k]
    [Group G] {V : Type u} [AddCommGroup V] [Module k V] {N : Subgroup G} [N.Normal]
    (ρ : Representation k G V) [ρ.IsIrreducible] [FiniteDimensional k V] :
    ∃ e : ℕ, 0 < e ∧ ∀ σ : Subrepresentation (ρ.comp N.subtype), IsAtom σ →
      Nonempty (isotypicComponent k[N] (asModule (ρ.comp N.subtype)) σ.asSubmodule ≃ₗ[k[N]]
        (Fin e → σ.asSubmodule)) := by
  have hfin (S : Submodule k[N] (asModule (ρ.comp N.subtype))) : Module.Finite k S :=
    .of_injective (S.subtype.restrictScalars k) Subtype.val_injective
  -- Each component is a finite power of its constituent, and dimensions determine the exponent.
  have hpow (σ : Subrepresentation (ρ.comp N.subtype)) (hσ : IsAtom σ) :
      ∃ n : ℕ, Nonempty (isotypicComponent k[N] (asModule (ρ.comp N.subtype)) σ.asSubmodule
        ≃ₗ[k[N]] (Fin n → σ.asSubmodule)) := by
    have := Subrepresentation.isSimpleModule_asSubmodule_iff.mpr hσ
    have : Module.Finite k[N]
        (isotypicComponent k[N] (asModule (ρ.comp N.subtype)) σ.asSubmodule) :=
      .of_restrictScalars_finite k k[N] _
    exact (IsIsotypicOfType.isotypicComponent k[N] _ σ.asSubmodule).linearEquiv_fun
  have hdim (σ : Subrepresentation (ρ.comp N.subtype)) (n : ℕ)
      (f : isotypicComponent k[N] (asModule (ρ.comp N.subtype)) σ.asSubmodule ≃ₗ[k[N]]
        (Fin n → σ.asSubmodule)) :
      Module.finrank k (isotypicComponent k[N] (asModule (ρ.comp N.subtype)) σ.asSubmodule) =
        n * Module.finrank k σ.asSubmodule := by
    rw [(f.restrictScalars k).finrank_eq, Module.finrank_pi_fintype]
    simp
  obtain ⟨σ, hσ, -⟩ := exists_isAtom_forall_nonempty_linearEquiv_conjSubrep ρ (N := N)
  have := Subrepresentation.isSimpleModule_asSubmodule_iff.mpr hσ
  have : Nontrivial σ.asSubmodule := IsSimpleModule.nontrivial k[N] _
  obtain ⟨e, ⟨f⟩⟩ := hpow σ hσ
  refine ⟨e, Nat.pos_of_ne_zero ?_, fun τ hτ ↦ ?_⟩
  · rintro rfl
    exact (bot_lt_isotypicComponent σ.asSubmodule).ne'
      ((Submodule.subsingleton_iff_eq_bot).mp f.toEquiv.subsingleton)
  · -- `τ` is a translate of `σ`, so the two components are translates of each other.
    obtain ⟨n, ⟨f'⟩⟩ := hpow τ hτ
    obtain ⟨g, ⟨i⟩⟩ := exists_nonempty_linearEquiv_conjSubrep ρ hσ hτ
    have hcomp := finrank_conjSubmoduleHom ρ g
      (isotypicComponent k[N] (asModule (ρ.comp N.subtype)) σ.asSubmodule)
    rw [conjSubmoduleHom_isotypicComponent, ← i.isotypicComponent_eq, hdim τ n f', hdim σ e f,
      finrank_asSubmodule_eq_of_isAtom_of_isAtom ρ hσ hτ] at hcomp
    have hpos : 0 < Module.finrank k τ.asSubmodule :=
      finrank_asSubmodule_eq_of_isAtom_of_isAtom ρ hσ hτ ▸ Module.finrank_pos
    obtain rfl : n = e := Nat.eq_of_mul_eq_mul_right hpos hcomp
    exact ⟨f'⟩

end Representation

namespace TauCeti

/-- The module carried by an isotypic component is `e` copies of the translated constituent that
defines it, where `e` is the common Clifford multiplicity. -/
private noncomputable def componentLinearEquiv
    {k : Type u} {G : Type v} [Field k] [Group G]
    {X : Type u} [AddCommGroup X] [Module k X] {N : Subgroup G} [N.Normal]
    (ρ : Representation k G X) [FiniteDimensional k X] [ρ.IsIrreducible]
    (σ : Subrepresentation (ρ.comp N.subtype)) (hσ : IsAtom σ) (e : ℕ)
    (hcommon : ∀ τ : Subrepresentation (ρ.comp N.subtype), IsAtom τ →
      Nonempty (isotypicComponent k[N] (_root_.Representation.asModule (ρ.comp N.subtype))
        τ.asSubmodule ≃ₗ[k[N]] (Fin e → τ.asSubmodule)))
    (q : G ⧸ inertia (FDRep.of σ.toRepresentation)) :
    ((ρ.isotypicComponentsEquivQuotientInertia σ hσ).symm q).val ≃ₗ[k[N]]
      Fin e → _root_.Representation.asModule
        (conjNormalFDRep (Quotient.out q) (FDRep.of σ.toRepresentation)).ρ := by
  let g : G := Quotient.out q
  have hq : QuotientGroup.mk g = q := Quotient.out_eq' q
  have hc : (ρ.isotypicComponentsEquivQuotientInertia σ hσ).symm q =
      ρ.conjSubrepIsotypicComponent σ hσ g := by
    rw [← hq]
    exact ρ.isotypicComponentsEquivQuotientInertia_symm_mk σ hσ g
  let τ := Representation.conjSubrep ρ g σ
  have hτ : IsAtom τ := Representation.isAtom_conjSubrep_iff.mpr hσ
  let eComponent := (hcommon τ hτ).some
  let i := Representation.fdRepIsoConjSubrep ρ g σ
  let iRep := (nonempty_fdRepIso_iff.mp ⟨i⟩).some
  let eConj : τ.asSubmodule ≃ₗ[k[N]] _root_.Representation.asModule
      (conjNormalFDRep g (FDRep.of σ.toRepresentation)).ρ :=
    (_root_.Subrepresentation.asModuleEquivAsSubmodule τ).symm.trans
      (Representation.asModuleLinearEquivOfEquiv iRep)
  rw [hc, Representation.coe_conjSubrepIsotypicComponent]
  simpa only [τ, g] using
    eComponent.trans (LinearEquiv.piCongrRight fun _ ↦ eConj)

/-- The inertia group of a simple constituent of the restriction to `N` of a finite-dimensional
irreducible representation has finite index. -/
private theorem finite_quotient_inertia {k : Type u} {G : Type v} [Field k] [Group G] {X : Type u}
    [AddCommGroup X] [Module k X] {N : Subgroup G} [N.Normal] (ρ : Representation k G X)
    [FiniteDimensional k X] [ρ.IsIrreducible] (σ : Subrepresentation (ρ.comp N.subtype))
    (hσ : IsAtom σ) : Finite (G ⧸ inertia (FDRep.of σ.toRepresentation)) :=
  -- The restriction is a Noetherian `k[N]`-module, so it has finitely many isotypic components,
  -- and these are indexed by the inertia cosets.
  .of_equiv _ (ρ.isotypicComponentsEquivQuotientInertia σ hσ)

/-- **Clifford's decomposition of the module of the restriction.**  The `k[N]`-module carried by
the restriction to `N` is the product, over the inertia cosets of a simple constituent `σ`, of `e`
copies of the translate of `σ`, where `e` is the common Clifford multiplicity. -/
private noncomputable def restrictLinearEquivPi {k : Type u} {G : Type v} [Field k]
    [Group G] {X : Type u} [AddCommGroup X] [Module k X] {N : Subgroup G} [N.Normal]
    (ρ : Representation k G X) [FiniteDimensional k X] [ρ.IsIrreducible]
    (σ : Subrepresentation (ρ.comp N.subtype)) (hσ : IsAtom σ) (e : ℕ)
    (hcommon : ∀ τ : Subrepresentation (ρ.comp N.subtype), IsAtom τ →
      Nonempty (isotypicComponent k[N] (_root_.Representation.asModule (ρ.comp N.subtype))
        τ.asSubmodule ≃ₗ[k[N]] (Fin e → τ.asSubmodule))) :
    _root_.Representation.asModule (ρ.comp N.subtype) ≃ₗ[k[N]]
      ((q : G ⧸ inertia (FDRep.of σ.toRepresentation)) → Fin e → _root_.Representation.asModule
        (conjNormalFDRep (Quotient.out q) (FDRep.of σ.toRepresentation)).ρ) :=
  let M := _root_.Representation.asModule (ρ.comp N.subtype)
  have : IsSemisimpleModule k[N] M :=
    (_root_.Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
      (Representation.isSemisimpleRepresentation_comp_subtype_of_isIrreducible ρ)
  let _ : Fintype (isotypicComponents k[N] M) := Fintype.ofFinite _
  -- `M` is the internal direct sum of its finitely many isotypic components, which
  -- `isotypicComponentsEquivQuotientInertia` indexes by the inertia cosets; each component is `e`
  -- copies of its translated constituent.
  IsSemisimpleModule.linearEquivIsotypicComponents k[N] M ≪≫ₗ DFinsupp.linearEquivFunOnFintype ≪≫ₗ
    .piCongrLeft' k[N] (fun c ↦ c.val) (ρ.isotypicComponentsEquivQuotientInertia σ hσ) ≪≫ₗ
    .piCongrRight (componentLinearEquiv ρ σ hσ e hcommon)

end TauCeti

namespace FDRep

open TauCeti

/-- **Clifford's theorem for a specified constituent.** Given a simple constituent `σ` of the
restriction of an irreducible representation to a normal subgroup, the restriction is isomorphic
to `e` copies of every conjugate of `σ`, with the distinct conjugates indexed by the left cosets
of its inertia group.

The field is arbitrary, and `e` is the number of copies of `σ`, not the dimension of a Hom space.
Finite dimensionality makes the set of isotypic components, and hence the inertia quotient indexing
the sum, finite. -/
theorem clifford_restrict_iso_of_isAtom {k : Type u} {G : Type v} [Field k] [Group G]
    {N : Subgroup G} [N.Normal]
    (W : FDRep k G) [Simple W] (σ : Subrepresentation (W.ρ.comp N.subtype))
    (hσ : IsAtom σ) :
    ∃ hfinite : Finite (G ⧸ inertia (FDRep.of σ.toRepresentation)),
      let _ := hfinite
      ∃ e : ℕ, e ≠ 0 ∧
        Nonempty (Subgroup.resFDRep N W ≅ (FDRep.of σ.toRepresentation).cliffordSum e) := by
  have : Representation.IsIrreducible W.ρ := FDRep.isIrreducible_of_simple W
  obtain ⟨e, he, hcommon⟩ :=
    Representation.exists_forall_nonempty_linearEquiv_isotypicComponent (N := N) W.ρ
  have hfinite := finite_quotient_inertia W.ρ σ hσ
  refine ⟨hfinite, e, he.ne', nonempty_fdRepIso_iff.mpr ⟨?_⟩⟩
  -- The one definitional step: `Subgroup.resFDRep` is `Action.res` along `N.subtype`, which keeps
  -- the
  -- carrier (`Action.res_obj_V`) and precomposes the action (`Action.res_obj_ρ`).  The equation
  -- only typechecks up to that carrier identification, so it is recorded by `rfl`.
  have hres : (Subgroup.resFDRep N W).ρ = W.ρ.comp N.subtype := rfl
  rw [hres, cliffordSum]
  exact (Representation.equivOfAsModuleLinearEquiv (restrictLinearEquivPi W.ρ σ hσ e hcommon ≪≫ₗ
    (Representation.ofModule'AsModuleEquiv _).symm)).trans (FDRep.ofShrinkEquiv _).symm

/-- **Clifford's theorem, representation form.** The restriction of an irreducible
representation to a normal subgroup is isomorphic to `e` copies of every conjugate of one simple
constituent, with the distinct conjugates indexed by the left cosets of its inertia group.

The field is arbitrary, and nothing is assumed about the order of `G`: the conjugates are finitely
many because `W` is finite-dimensional. The conclusion includes the finite inertia quotient that
indexes the sum. -/
theorem exists_resFDRep_iso_cliffordSum {k : Type u} {G : Type v} [Field k] [Group G]
    {N : Subgroup G} [N.Normal]
    (W : FDRep k G) [Simple W] :
    ∃ (V : FDRep k N) (_ : Simple V) (hfinite : Finite (G ⧸ inertia V)),
      let _ := hfinite
      ∃ e : ℕ, e ≠ 0 ∧ Nonempty (Subgroup.resFDRep N W ≅ V.cliffordSum e) := by
  classical
  let _ : Representation.IsIrreducible W.ρ := FDRep.isIrreducible_of_simple W
  obtain ⟨σ, hσ, -⟩ :=
    Representation.exists_isAtom_forall_nonempty_linearEquiv_conjSubrep (N := N) W.ρ
  let V : FDRep k N := FDRep.of σ.toRepresentation
  let _ : Representation.IsIrreducible V.ρ :=
    Representation.isIrreducible_toRepresentation_of_isAtom hσ
  let _ : Simple V := FDRep.simple_of_isIrreducible V
  obtain ⟨hfinite, e, he, h⟩ := W.clifford_restrict_iso_of_isAtom σ hσ
  exact ⟨V, inferInstance, hfinite, e, he, h⟩

/-- **Clifford's theorem, representation form**, under its name beside
`FDRep.clifford_restrict_iso_of_isAtom` and `FDRep.clifford_restrict_finrank`. -/
alias clifford_restrict_iso := exists_resFDRep_iso_cliffordSum

end FDRep
