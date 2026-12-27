/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Basic

import Mathlib.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Relative group homology as the homology of a quotient complex

For a group homomorphism `f : G →* H` and a coefficient map `φ : A ⟶ Res_f B`, both injective,
Mathlib's chain map `groupHomology.chainsMap f φ` is injective, and the relative group homology
`H_n(H, G; B, A)`, defined in `TauCeti.relativeGroupHomology` by the mapping cone of this chain map,
is the homology of the quotient complex `C_*(H; B) / C_*(G; A)`. For a subgroup and a restricted
representation this is the usual definition of relative homology by relative chains.

The quotient complex is often easier to compute with than the mapping cone. If `φ` is onto it
vanishes in degree zero, so that every `1`-chain of `H` is a relative cycle.

Under the comparison with the cone, the maps from `H_n(H; B)` correspond, and the connecting maps to
`H_n(G; A)` correspond up to sign.

## Main definitions

* `TauCeti.relativeGroupHomology.quotientChains f φ`: the complex `C_*(H; B) / C_*(G; A)`, with its
  projection `quotientπ` and the short exact sequence `quotientShortComplex`.
* `TauCeti.relativeGroupHomology.quotientδ`: the connecting map of that short exact sequence.
* `TauCeti.relativeGroupHomology.quotientHomologyIso`: the isomorphism of the homology of the
  quotient complex with `H_n(H, G; B, A)`.
* `TauCeti.relativeGroupHomology.quotientMap`: the map of quotient complexes induced by a
  commutative square of groups and coefficients.

## Main results

* `TauCeti.relativeGroupHomology.quasiIso_toQuotientChains`: the comparison from the mapping cone is
  a quasi-isomorphism.
* `TauCeti.relativeGroupHomology.homologyMap_quotientπ_comp_quotientHomologyIso_hom`,
  `TauCeti.relativeGroupHomology.quotientHomologyIso_hom_comp_δ`: the two long exact sequences
  correspond, with a sign on the connecting map.
* `TauCeti.relativeGroupHomology.quotientδ_naturality`: the connecting map is natural in the pair.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Chapter III.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex groupHomology Finsupp

universe u

namespace TauCeti

variable {k G H : Type u} [CommRing k] [Group G] [Group H] {A : Rep.{u} k G} {B : Rep.{u} k H}
  (f : G →* H) (φ : A ⟶ Rep.res f B)

namespace relativeGroupHomology

/-- The quotient complex `C_*(H; B) / C_*(G; A)` of a group homomorphism `f : G →* H` and a
coefficient map `φ : A ⟶ Res_f B`: the cokernel of `groupHomology.chainsMap f φ`. -/
def quotientChains : ChainComplex (ModuleCat k) ℕ :=
  cokernel (chainsMap f φ)

/-- The projection `C_*(H; B) ⟶ C_*(H; B) / C_*(G; A)`. -/
def quotientπ : inhomogeneousChains B ⟶ quotientChains f φ :=
  cokernel.π (chainsMap f φ)

instance : Epi (quotientπ f φ) :=
  inferInstanceAs (Epi (cokernel.π _))

@[reassoc (attr := simp)]
lemma chainsMap_comp_quotientπ : chainsMap f φ ≫ quotientπ f φ = 0 :=
  cokernel.condition _

/-- The projection `quotientπ` is the cokernel of `groupHomology.chainsMap f φ`. -/
def quotientπIsCokernel :
    IsColimit (CokernelCofork.ofπ (quotientπ f φ) (chainsMap_comp_quotientπ f φ)) :=
  cokernelIsCokernel _

-- The body is exposed because the statement of `quotientδ_eq` identifies the terms of this short
-- complex with the three chain complexes. For the same reason it is not defined as
-- `ShortComplex.cokernelSequence`: its last term would be the cokernel itself, which the statement
-- cannot identify with `quotientChains`, whose body is not exposed.
/-- The short complex `C_*(G; A) ⟶ C_*(H; B) ⟶ C_*(H; B) / C_*(G; A)`. -/
@[expose, simps]
def quotientShortComplex : ShortComplex (ChainComplex (ModuleCat k) ℕ) where
  f := chainsMap f φ
  g := quotientπ f φ
  zero := chainsMap_comp_quotientπ f φ

variable {f} in
/-- If `f` and `φ` are injective, `C_*(G; A) ⟶ C_*(H; B) ⟶ C_*(H; B) / C_*(G; A)` is a short exact
sequence of complexes. -/
theorem quotientShortComplex_shortExact (hf : Function.Injective f) [Mono φ] :
    (quotientShortComplex f φ).ShortExact :=
  have := mono_of_mono_f _ (chainsMap_f_map_mono f φ hf)
  -- `quotientChains f φ` and `quotientπ f φ` are the cokernel and its projection by definition.
  cokernelSequence_shortExact (chainsMap f φ)

variable {f} in
/-- The connecting map `H_(n+1)(C_*(H; B) / C_*(G; A)) ⟶ H_n(G; A)` of the short exact sequence
`C_*(G; A) ⟶ C_*(H; B) ⟶ C_*(H; B) / C_*(G; A)`. -/
def quotientδ (hf : Function.Injective f) [Mono φ] (n : ℕ) :
    (quotientChains f φ).homology (n + 1) ⟶ groupHomology A n :=
  (quotientShortComplex_shortExact φ hf).δ (n + 1) n rfl

variable {f} in
/-- `quotientδ` is the connecting map of the short exact sequence `quotientShortComplex`, to which
Mathlib's results on homology sequences apply. -/
lemma quotientδ_eq (hf : Function.Injective f) [Mono φ] (n : ℕ) :
    quotientδ φ hf n = (quotientShortComplex_shortExact φ hf).δ (n + 1) n rfl := (rfl)

/-! ### Comparison with the mapping cone -/

/-- The comparison `(x, y) ↦ [y]` from the mapping cone of `C_*(G; A) ⟶ C_*(H; B)` to the quotient
complex. -/
def toQuotientChains : chains f φ ⟶ quotientChains f φ :=
  homotopyCofiber.desc (chainsMap f φ) (quotientπ f φ)
    (Homotopy.ofEq (chainsMap_comp_quotientπ f φ))

@[reassoc (attr := simp)]
lemma inr_comp_toQuotientChains :
    homotopyCofiber.inr (chainsMap f φ) ≫ toQuotientChains f φ = quotientπ f φ :=
  homotopyCofiber.inr_desc ..

/-- In each degree the comparison `toQuotientChains` is `(x, y) ↦ [y]`: the projection of the
mapping cone onto the chains of `H`, followed by the projection onto the quotient complex. -/
lemma toQuotientChains_f (n : ℕ) :
    (toQuotientChains f φ).f n =
      homotopyCofiber.sndX (chainsMap f φ) n ≫ (quotientπ f φ).f n := by
  rw [toQuotientChains, homotopyCofiber.desc_ofEq_f]

variable {f} in
/-- If `f` and `φ` are injective, the comparison from the mapping cone to the quotient complex is a
quasi-isomorphism. -/
theorem quasiIso_toQuotientChains (hf : Function.Injective f) [Mono φ] :
    QuasiIso (toQuotientChains f φ) :=
  (quotientShortComplex_shortExact φ hf).quasiIso_homotopyCofiberDesc
    ComplexShape.down_nat_exists_rel

variable {f} in
/-- **Relative group homology is the homology of the quotient complex**: if `f : G →* H` and
`φ : A ⟶ Res_f B` are injective, then the homology of `C_*(H; B) / C_*(G; A)` is
`H_n(H, G; B, A)`. -/
def quotientHomologyIso (hf : Function.Injective f) [Mono φ] (n : ℕ) :
    (quotientChains f φ).homology n ≅ relativeGroupHomology f φ n :=
  have := quasiIso_toQuotientChains φ hf
  (isoOfQuasiIsoAt (toQuotientChains f φ) n).symm

variable {f} in
/-- The inverse of `quotientHomologyIso` is induced by the comparison `toQuotientChains` from the
mapping cone. -/
lemma quotientHomologyIso_inv (hf : Function.Injective f) [Mono φ] (n : ℕ) :
    (quotientHomologyIso φ hf n).inv = homologyMap (toQuotientChains f φ) n := (rfl)

variable {f} in
/-- Under `quotientHomologyIso`, the projection onto the quotient complex induces the map
`H_n(H; B) ⟶ H_n(H, G; B, A)` of relative group homology. -/
@[reassoc (attr := simp)]
lemma homologyMap_quotientπ_comp_quotientHomologyIso_hom (hf : Function.Injective f) [Mono φ]
    (n : ℕ) :
    homologyMap (quotientπ f φ) n ≫ (quotientHomologyIso φ hf n).hom = ι f φ n := by
  rw [← Iso.eq_comp_inv, ι_eq, quotientHomologyIso_inv, ← homologyMap_comp,
    inr_comp_toQuotientChains]

variable {f} in
/-- Under `quotientHomologyIso`, the connecting map of the quotient complex is the negative of the
connecting map `TauCeti.relativeGroupHomology.δ` of the mapping cone. -/
@[reassoc (attr := simp)]
theorem quotientHomologyIso_hom_comp_δ (hf : Function.Injective f) [Mono φ] (n : ℕ) :
    (quotientHomologyIso φ hf (n + 1)).hom ≫ δ f φ n = -quotientδ φ hf n := by
  rw [← Iso.eq_inv_comp, Preadditive.comp_neg, δ_eq, quotientHomologyIso_inv, eq_comm,
    neg_eq_iff_eq_neg]
  exact (quotientShortComplex_shortExact φ hf).homologyMap_homotopyCofiberDesc_comp_δ
    ComplexShape.down_nat_exists_rel (n + 1) n rfl

/-! ### Vanishing -/

/-- The quotient complex vanishes in every degree in which `C_n(G; A) ⟶ C_n(H; B)` is onto. -/
lemma isZero_quotientChains_X (n : ℕ) [Epi ((chainsMap f φ).f n)] :
    IsZero ((quotientChains f φ).X n) := by
  have : Epi ((eval _ _ n).map (chainsMap f φ)) := by rwa [eval_map]
  exact CokernelCofork.IsColimit.isZero_of_epi
    (CokernelCofork.mapIsColimit _ (quotientπIsCokernel f φ) (eval _ _ n))

/-- If `φ` is onto, the quotient complex vanishes in degree zero. -/
lemma isZero_quotientChains_X_zero_of_surjective (hφ : Function.Surjective φ.hom) :
    IsZero ((quotientChains f φ).X 0) :=
  have : Epi ((chainsMap f φ).f 0) := by
    have : Epi φ.toModuleCatHom := (ModuleCat.epi_iff_surjective _).2 hφ
    have : Epi ((chainsMap f φ).f 0 ≫ (chainsIso₀ B).hom) := by
      rw [chainsMap_f_0_comp_chainsIso₀]
      infer_instance
    exact (epi_comp_iff_of_isIso _ (chainsIso₀ B).hom).1 this
  isZero_quotientChains_X f φ 0

/-- If `f` and `φ` are onto, the quotient complex vanishes in every degree. -/
lemma isZero_quotientChains_X_of_surjective (hf : Function.Surjective f)
    (hφ : Function.Surjective φ.hom) (n : ℕ) : IsZero ((quotientChains f φ).X n) :=
  have := (Rep.epi_iff_surjective φ).2 hφ
  have := chainsMap_f_map_epi f φ hf n
  isZero_quotientChains_X f φ n

/-! ### Functoriality -/

section Functoriality

variable {G' H' : Type u} [Group G'] [Group H'] {A' : Rep.{u} k G'} {B' : Rep.{u} k H'}
  {f' : G' →* H'} {φ' : A' ⟶ Rep.res f' B'} {f φ}
  {a : G →* G'} {α : A ⟶ Rep.res a A'} {b : H →* H'} {β : B ⟶ Rep.res b B'}

/-- The map of quotient complexes induced by a commutative square of groups and coefficients. -/
def quotientMap (hab : f'.comp a = b.comp f) (hαβ : ∀ x, φ'.hom (α.hom x) = β.hom (φ.hom x)) :
    quotientChains f φ ⟶ quotientChains f' φ' :=
  cokernel.map _ _ (chainsMap a α) (chainsMap b β)
    (TauCeti.groupHomology.chainsMap_comp_chainsMap_of_comm hab hαβ)

@[reassoc (attr := simp)]
lemma quotientπ_comp_quotientMap (hab : f'.comp a = b.comp f)
    (hαβ : ∀ x, φ'.hom (α.hom x) = β.hom (φ.hom x)) :
    quotientπ f φ ≫ quotientMap hab hαβ = chainsMap b β ≫ quotientπ f' φ' :=
  cokernel.π_desc ..

@[simp]
lemma quotientMap_id :
    quotientMap (f := f) (f' := f) (φ := φ) (φ' := φ) (a := .id G) (b := .id H) (α := 𝟙 A)
      (β := 𝟙 B) rfl (fun _ ↦ rfl) = 𝟙 (quotientChains f φ) := by
  rw [← cancel_epi (quotientπ f φ), Category.comp_id]
  exact (quotientπ_comp_quotientMap _ _).trans (by rw [chainsMap_id, Category.id_comp])

/-- Maps of quotient complexes compose along pasted squares. -/
@[reassoc]
lemma quotientMap_comp_quotientMap {G'' H'' : Type u} [Group G''] [Group H''] {A'' : Rep.{u} k G''}
    {B'' : Rep.{u} k H''} {f'' : G'' →* H''} {φ'' : A'' ⟶ Rep.res f'' B''}
    {a' : G' →* G''} {α' : A' ⟶ Rep.res a' A''} {b' : H' →* H''} {β' : B' ⟶ Rep.res b' B''}
    (hab : f'.comp a = b.comp f) (hαβ : ∀ x, φ'.hom (α.hom x) = β.hom (φ.hom x))
    (hab' : f''.comp a' = b'.comp f') (hαβ' : ∀ x, φ''.hom (α'.hom x) = β'.hom (φ'.hom x)) :
    quotientMap hab hαβ ≫ quotientMap hab' hαβ' =
      quotientMap (a := a'.comp a) (b := b'.comp b) (α := α ≫ (Rep.resFunctor a).map α')
        (β := β ≫ (Rep.resFunctor b).map β')
        (by rw [← MonoidHom.comp_assoc, hab', MonoidHom.comp_assoc, hab, MonoidHom.comp_assoc])
        (fun x ↦ by simp [hαβ, hαβ']) := by
  rw [← cancel_epi (quotientπ f φ), quotientπ_comp_quotientMap_assoc, quotientπ_comp_quotientMap,
    quotientπ_comp_quotientMap, chainsMap_comp, Category.assoc]

/-- The connecting maps `quotientδ` are natural in the pair. -/
@[reassoc]
lemma quotientδ_naturality (hf : Function.Injective f) [Mono φ]
    (hf' : Function.Injective f') [Mono φ'] (hab : f'.comp a = b.comp f)
    (hαβ : ∀ x, φ'.hom (α.hom x) = β.hom (φ.hom x)) (n : ℕ) :
    quotientδ φ hf n ≫ map a α n =
      homologyMap (quotientMap hab hαβ) (n + 1) ≫ quotientδ φ' hf' n :=
  HomologySequence.δ_naturality
    (S₁ := quotientShortComplex f φ) (S₂ := quotientShortComplex f' φ')
    { τ₁ := chainsMap a α
      τ₂ := chainsMap b β
      τ₃ := quotientMap hab hαβ
      comm₁₂ := TauCeti.groupHomology.chainsMap_comp_chainsMap_of_comm hab hαβ
      comm₂₃ := (quotientπ_comp_quotientMap hab hαβ).symm } _ _ _ _ _

end Functoriality

end relativeGroupHomology

end TauCeti
