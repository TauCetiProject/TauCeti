/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Support
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Head
import TauCeti.CategoryTheory.Abelian.SimpleDetection

/-!
# Maps from standards to proper costandards

The cokernel of the socle inclusion has support strictly below the target label.
A map from the standard at a weakly higher label therefore lands in the socle.
In the remaining case the standard has no map to the ambient envelope.

Consequently maps vanish off the diagonal, even between distinct labels in the same
stratum. On the diagonal, composing with the head projection and the socle inclusion
identifies the Hom group with the additive group of endomorphisms of the simple.
Neither finite length nor a flag condition on the projectives is required.

## References

* I. Ágoston, D. Happel, E. Lukács and L. Unger, *Standardly Stratified
  Algebras and Tilting*, [preprint](https://agostoni.web.elte.hu/papers/tilting.pdf),
  Lemma 1.2(v), for off-diagonal vanishing in the totally ordered case.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i} {i j : I}

/-- The cokernel of the socle inclusion in a proper costandard has strict lower
support, tested on an individual projective cover. -/
theorem hom_cokernel_properCostandardSocle_eq_zero [LT I] [Injective (E i)]
    (hi : IsEssentialMono (ι i)) (hij : ¬ i < j)
    (f : D.P i ⟶ cokernel (properCostandardSocle ι j)) : f = 0 := by
  by_contra hf
  obtain ⟨g, hg⟩ :=
    ((D.cover i).isEssentialEpi.exists_ne_zero_iff_of_isEssentialMono hi).mp ⟨f, hf⟩
  apply hg
  apply (comp_eq_zero_iff_of_epi (cokernel.π (properCostandardSocle ι j))).mp
  exact properCostandard_hom_eq_zero ι j hij _ ((cokernel.condition_assoc _ _).trans zero_comp)

/-- Every map from a quotient of the covering projective at a label outside
the strict lower set factors through the marked simple of the target. -/
theorem exists_comp_properCostandardSocle [LT I] [Injective (E i)]
    (hi : IsEssentialMono (ι i)) [Mono (ι j)] (hij : ¬ i < j)
    {M : ModuleCat.{v} R} (π : D.P i ⟶ M) [Epi π] (f : M ⟶ properCostandard ι j) :
    ∃ a : M ⟶ D.L j, a ≫ properCostandardSocle ι j = f := by
  have hf : f ≫ cokernel.π (properCostandardSocle ι j) = 0 := by
    apply (comp_eq_zero_iff_of_epi π).mp
    exact hom_cokernel_properCostandardSocle_eq_zero hi hij _
  exact ⟨Abelian.monoLift _ _ hf, Abelian.monoLift_comp _ _ hf⟩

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

end TauCeti.StratifiedAlgebras
