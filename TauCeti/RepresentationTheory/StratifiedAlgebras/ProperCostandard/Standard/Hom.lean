/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Support
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Head
import TauCeti.CategoryTheory.Abelian.Projective.Cover

/-!
# Maps from standards to proper costandards

The cokernel of the socle inclusion has support strictly below the target label.
A map from the standard at a weakly higher label therefore lands in the socle.
In the remaining case the standard has no map to the ambient envelope.

Consequently maps vanish off the diagonal, even between distinct labels in the same
stratum. On the diagonal, composing with the head projection and the socle inclusion
identifies the Hom group with the additive group of endomorphisms of the simple.
This identification is linear whenever composition is bilinear over the chosen scalars.
Neither finite length nor a flag condition on the projectives is required.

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

variable [Preorder I] (hι : ∀ i, IsEssentialMono (ι i))

include hι in
/-- Distinct labels give zero Hom, including distinct labels in one stratum. -/
theorem hom_standardQuotient_properCostandard_eq_zero [Injective (E i)] (hne : i ≠ j)
    (f : standardQuotient D.P i ⟶ properCostandard ι j) : f = 0 := by
  by_cases h : j ≤ i
  · have := (hι j).mono
    obtain ⟨a, rfl⟩ := exists_comp_properCostandardSocle (hι i) (not_lt_of_ge h)
      (standardQuotientπ D.P i) f
    rw [hom_standardQuotient_simple_eq_zero D i hne a, zero_comp]
  · exact zero_of_comp_mono (properCostandardι ι j)
      (D.hom_eq_zero_of_supportedOn (hι j) (supportedOn_standardQuotient D i) h _)

variable [Injective (E i)] (hi : IsEssentialMono (ι i))

/-- On the diagonal, the Hom group from the standard to the proper costandard
is the additive group of the endomorphism division ring of the labelled simple. -/
noncomputable def standardProperCostandardHomEquiv :
    (standardQuotient D.P i ⟶ properCostandard ι i) ≃+ (D.L i ⟶ D.L i) := by
  have := hi.mono
  let e : (D.L i ⟶ D.L i) →+ (standardQuotient D.P i ⟶ properCostandard ι i) :=
    { toFun := fun a ↦ standardHead D i le_rfl ≫ a ≫ properCostandardSocle ι i
      map_zero' := by simp
      map_add' := by intros; simp only [Preadditive.add_comp, Preadditive.comp_add] }
  refine (AddEquiv.ofBijective e ⟨?_, ?_⟩).symm
  · intro a b hab
    exact (cancel_mono (properCostandardSocle ι i)).mp
      ((cancel_epi (standardHead D i le_rfl)).mp hab)
  · intro f
    obtain ⟨a, ha⟩ := exists_comp_properCostandardSocle hi (lt_irrefl i)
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
    (standardProperCostandardHomEquiv hi).symm a =
      standardHead D i le_rfl ≫ a ≫ properCostandardSocle ι i :=
  by rfl

/-- The diagonal equivalence recovers the endomorphism between the head and socle maps. -/
@[simp]
theorem standardProperCostandardHomEquiv_apply_standardHead_comp (a : D.L i ⟶ D.L i) :
    standardProperCostandardHomEquiv hi
      (standardHead D i le_rfl ≫ a ≫ properCostandardSocle ι i) = a := by
  rw [← standardProperCostandardHomEquiv_symm_apply hi, AddEquiv.apply_symm_apply]

/-- The induced simple endomorphism recovers the original map via the head and socle. -/
@[reassoc (attr := simp)]
theorem standardHead_comp_standardProperCostandardHomEquiv_comp
    (f : standardQuotient D.P i ⟶ properCostandard ι i) :
    standardHead D i le_rfl ≫ standardProperCostandardHomEquiv hi f ≫
      properCostandardSocle ι i = f := by
  rw [← standardProperCostandardHomEquiv_symm_apply hi, AddEquiv.symm_apply_apply]

variable (k : Type*) [Semiring k] [Linear k (ModuleCat.{v} R)]

/-- The diagonal Hom from a standard to its proper costandard is linearly equivalent
to the endomorphism space of the simple. -/
noncomputable def standardProperCostandardHomLinearEquiv :
    (standardQuotient D.P i ⟶ properCostandard ι i) ≃ₗ[k] (D.L i ⟶ D.L i) := by
  refine LinearEquiv.symm ((standardProperCostandardHomEquiv hi).symm.toLinearEquiv ?_)
  intro r a
  simp

@[simp]
theorem standardProperCostandardHomLinearEquiv_apply
    (f : standardQuotient D.P i ⟶ properCostandard ι i) :
    standardProperCostandardHomLinearEquiv hi k f = standardProperCostandardHomEquiv hi f :=
  by rfl

@[simp]
theorem standardProperCostandardHomLinearEquiv_symm_apply (a : D.L i ⟶ D.L i) :
    (standardProperCostandardHomLinearEquiv hi k).symm a =
      standardHead D i le_rfl ≫ a ≫ properCostandardSocle ι i :=
  standardProperCostandardHomEquiv_symm_apply hi a

end TauCeti.StratifiedAlgebras
