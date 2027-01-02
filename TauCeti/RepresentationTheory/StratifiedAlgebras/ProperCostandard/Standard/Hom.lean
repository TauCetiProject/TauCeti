/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Support
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Head
import TauCeti.CategoryTheory.Abelian.Projective.Cover.Basic

/-!
# Maps from standards to proper costandards

For distinct labels `i` and `j`, all maps from the standard at `i` to the proper
costandard at `j` vanish, even for arbitrary marks. If `j ≤ i`, it suffices that
`E i` be injective and contain a copy of `D.L i`. Otherwise it suffices that
`D.L j` embed essentially in `E j`.

For a monic mark at `i` with `E i` injective, composing with the head projection
and the marked map identifies the diagonal Hom group with the additive group of
endomorphisms of the simple. This identification is linear whenever composition
is bilinear over the chosen scalars. No finite length or flag condition is required.

## References

* I. Ágoston, D. Happel, E. Lukács and L. Unger, *Standardly Stratified
  Algebras and Tilting*, [preprint](https://agostoni.web.elte.hu/papers/tilting.pdf),
  Lemma 1.2(v), for off-diagonal vanishing in the totally ordered case.
* A. Frisk, *Dlab's theorem and tilting modules for stratified algebras*,
  J. Algebra 314 (2007), 507–537, Lemma 4(v), for preorders.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i} {i j : I}

variable [Preorder I]

/-- At distinct labels the Hom group vanishes for arbitrary marks. If `j ≤ i`,
the source simple must embed in its ambient injective. Otherwise the target
simple must embed essentially in its ambient module. -/
theorem hom_standardQuotient_properCostandard_eq_zero
    (hu : j ≤ i → ∃ u : D.L i ⟶ E i, Mono u) (hE : j ≤ i → Injective (E i))
    (ht : ¬ j ≤ i → ∃ t : D.L j ⟶ E j, IsEssentialMono t) (hne : i ≠ j)
    (f : standardQuotient D.P i ⟶ properCostandard ι j) : f = 0 := by
  by_cases h : j ≤ i
  · obtain ⟨u, hmono⟩ := hu h
    have := hE h
    obtain ⟨a, rfl⟩ := exists_comp_properCostandardSocle u (not_lt_of_ge h)
      (standardQuotientπ D.P i) f
    rw [hom_standardQuotient_simple_eq_zero D i hne a, zero_comp]
  · exact zero_of_comp_mono (properCostandardι ι j)
      (D.hom_eq_zero_of_supportedOn (ht h).choose_spec (supportedOn_standardQuotient D i) h _)

variable (ι i) [Injective (E i)] [Mono (ι i)]

/-- With a monic mark in an injective module, the diagonal Hom group from the standard
to the proper costandard is the additive group of endomorphisms of the labelled simple. -/
noncomputable def standardProperCostandardHomEquiv :
    (standardQuotient D.P i ⟶ properCostandard ι i) ≃+ (D.L i ⟶ D.L i) := by
  let e : (D.L i ⟶ D.L i) →+ (standardQuotient D.P i ⟶ properCostandard ι i) :=
    { toFun := fun a ↦ standardHead D i le_rfl ≫ a ≫ properCostandardSocle ι i
      map_zero' := by simp
      map_add' := by intros; simp only [Preadditive.add_comp, Preadditive.comp_add] }
  refine (AddEquiv.ofBijective e ⟨?_, ?_⟩).symm
  · intro a b hab
    exact (cancel_mono (properCostandardSocle ι i)).mp
      ((cancel_epi (standardHead D i le_rfl)).mp hab)
  · intro f
    obtain ⟨a, ha⟩ := exists_comp_properCostandardSocle (ι i) (lt_irrefl i)
      (standardQuotientπ D.P i) f
    have hk := (isEssentialEpi_standardHead D i le_rfl).kernel_ι_comp_eq_zero_of_simple a
    refine ⟨Abelian.epiDesc _ _ hk, ?_⟩
    -- Unfold the local additive map before rewriting the head composite.
    change standardHead D i le_rfl ≫ Abelian.epiDesc _ _ hk ≫ properCostandardSocle ι i = f
    rw [← Category.assoc, Abelian.comp_epiDesc, ha]

/-- The inverse sends an endomorphism to its composite with the head projection
and the socle inclusion. -/
@[simp]
theorem standardProperCostandardHomEquiv_symm_apply (a : D.L i ⟶ D.L i) :
    (standardProperCostandardHomEquiv ι i).symm a =
      standardHead D i le_rfl ≫ a ≫ properCostandardSocle ι i :=
  by rfl

/-- The diagonal equivalence recovers the endomorphism between the head and socle maps. -/
@[simp]
theorem standardProperCostandardHomEquiv_apply_standardHead_comp (a : D.L i ⟶ D.L i) :
    standardProperCostandardHomEquiv ι i
      (standardHead D i le_rfl ≫ a ≫ properCostandardSocle ι i) = a := by
  rw [← standardProperCostandardHomEquiv_symm_apply ι i, AddEquiv.apply_symm_apply]

/-- The induced simple endomorphism recovers the original map via the head and socle. -/
@[reassoc (attr := simp)]
theorem standardHead_comp_standardProperCostandardHomEquiv_comp
    (f : standardQuotient D.P i ⟶ properCostandard ι i) :
    standardHead D i le_rfl ≫ standardProperCostandardHomEquiv ι i f ≫
      properCostandardSocle ι i = f := by
  rw [← standardProperCostandardHomEquiv_symm_apply ι i, AddEquiv.symm_apply_apply]

variable (k : Type*) [Semiring k] [Linear k (ModuleCat.{v} R)]

/-- For a monic mark in an injective module, the diagonal Hom from a standard to
its proper costandard is linearly equivalent to the endomorphism space of the simple. -/
noncomputable def standardProperCostandardHomLinearEquiv :
    (standardQuotient D.P i ⟶ properCostandard ι i) ≃ₗ[k] (D.L i ⟶ D.L i) := by
  refine LinearEquiv.symm ((standardProperCostandardHomEquiv ι i).symm.toLinearEquiv ?_)
  intro r a
  simp

@[simp]
theorem standardProperCostandardHomLinearEquiv_apply
    (f : standardQuotient D.P i ⟶ properCostandard ι i) :
    standardProperCostandardHomLinearEquiv ι i k f = standardProperCostandardHomEquiv ι i f :=
  by rfl

@[simp]
theorem standardProperCostandardHomLinearEquiv_symm_apply (a : D.L i ⟶ D.L i) :
    (standardProperCostandardHomLinearEquiv ι i k).symm a =
      standardHead D i le_rfl ≫ a ≫ properCostandardSocle ι i :=
  standardProperCostandardHomEquiv_symm_apply ι i a

end TauCeti.StratifiedAlgebras
