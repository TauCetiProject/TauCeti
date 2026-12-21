/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.CategoryTheory.Abelian.Injective.SimpleSocle
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Support

/-!
# Maps between proper costandards

Restriction along the distinguished source map detects morphisms to a weakly higher label.
Its image is the socle when the map is an essential embedding of a simple.
For `i ≤ j`, every map between the marked objects extends to the proper costandards
when the source inclusion is monic and the target ambient object is injective.
For a simple source mark and an injective envelope at the target, restriction gives
the additive equivalence `properCostandardHomEquiv`
and, on endomorphisms, the ring isomorphism `properCostandardSocleEndEquiv`.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] {L E : I → ModuleCat.{v} R}
  {ι : ∀ j, L j ⟶ E j} {i j : I}

/-- Maps into a proper costandard are detected on the marked image if the target
label is not strictly lower. -/
theorem properCostandardSocle_comp_eq_zero_iff [Injective (E j)] (hj : ¬j < i)
    (f : properCostandard ι i ⟶ properCostandard ι j) :
    properCostandardSocle ι i ≫ f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply Limits.zero_of_comp_mono (properCostandardι ι j)
    exact properCostandard_hom_eq_zero ι i hj _ (by rw [← Category.assoc, h, Limits.zero_comp])
  · rintro rfl
    exact Limits.comp_zero

/-- An ambient map preserving the marked images carries the proper costandard
into the proper costandard at a weakly higher label. -/
theorem properCostandardι_comp_comp_eq_zero {k : I} {g : E i ⟶ E j} {a : L i ⟶ L j}
    (hij : i ≤ j) (hg : ι i ≫ g = a ≫ ι j) (hk : ¬k < j) {f : E j ⟶ E k}
    (hf : ι j ≫ f = 0) : (properCostandardι ι i ≫ g) ≫ f = 0 := by
  rw [Category.assoc]
  apply properCostandardι_comp_eq_zero ι i (fun h ↦ hk (lt_of_lt_of_le h hij))
  rw [← Category.assoc, hg, Category.assoc, hf, Limits.comp_zero]

/-- For `i ≤ j`, every map `L i ⟶ L j` extends to a map of proper costandards
if the source inclusion is monic and the target ambient object is injective. -/
theorem exists_properCostandard_hom (hij : i ≤ j) [Mono (ι i)]
    [Injective (E j)] (a : L i ⟶ L j) :
    ∃ f : properCostandard ι i ⟶ properCostandard ι j,
      properCostandardSocle ι i ≫ f = a ≫ properCostandardSocle ι j := by
  let g := Injective.factorThru (a ≫ ι j) (ι i)
  have hg : ι i ≫ g = a ≫ ι j := Injective.comp_factorThru _ _
  refine ⟨properCostandardLift ι j (properCostandardι ι i ≫ g)
    (fun _ hk _ hf ↦ properCostandardι_comp_comp_eq_zero hij hg hk hf), ?_⟩
  apply (cancel_mono (properCostandardι ι j)).mp
  simp only [Category.assoc, properCostandardLift_ι, properCostandardSocle_ι_assoc,
    properCostandardSocle_ι, hg]

/-- Restrict along the marked source map into the marked target subobject. This gives
an additive equivalence when the target label lies weakly above the source. -/
noncomputable def properCostandardHomEquiv [Simple (L i)]
    [Mono (ι i)] (hj : IsInjectiveEnvelope (ι j).hom)
    (hij : i ≤ j) :
    (properCostandard ι i ⟶ properCostandard ι j) ≃+ (L i ⟶ L j) := by
  have := hj.injective_obj
  have hu := isEssentialMono_properCostandardSocle ι j hj.isEssentialMono
  refine AddEquiv.ofBijective (hu.simpleSocleHom (properCostandardSocle ι i))
    ⟨(injective_iff_map_eq_zero _).mpr ?_,
      hu.simpleSocleHom_surjective_of_extension _ (exists_properCostandard_hom hij)⟩
  intro f hf
  exact (properCostandardSocle_comp_eq_zero_iff (not_lt_of_ge hij) f).mp
    ((hu.simpleSocleHom_eq_zero_iff_comp_eq_zero _ f).mp hf)

@[reassoc (attr := simp)]
theorem properCostandardHomEquiv_comp [Simple (L i)]
    [Mono (ι i)] (hj : IsInjectiveEnvelope (ι j).hom)
    (hij : i ≤ j) (f : properCostandard ι i ⟶ properCostandard ι j) :
    properCostandardHomEquiv hj hij f ≫ properCostandardSocle ι j =
      properCostandardSocle ι i ≫ f :=
  (isEssentialMono_properCostandardSocle ι j hj.isEssentialMono).simpleSocleHom_comp _ f

@[reassoc (attr := simp)]
theorem properCostandardSocle_properCostandardHomEquiv_symm [Simple (L i)]
    [Mono (ι i)] (hj : IsInjectiveEnvelope (ι j).hom) (hij : i ≤ j) (a : L i ⟶ L j) :
    properCostandardSocle ι i ≫ (properCostandardHomEquiv hj hij).symm a =
      a ≫ properCostandardSocle ι j := by
  rw [← properCostandardHomEquiv_comp hj hij, AddEquiv.apply_symm_apply]

/-- Restriction to the socle identifies the two endomorphism rings. -/
noncomputable def properCostandardSocleEndEquiv [Simple (L i)]
    (hi : IsInjectiveEnvelope (ι i).hom) :
    End (properCostandard ι i) ≃+* End (L i) := by
  have := hi.isEssentialMono.mono
  have hu := isEssentialMono_properCostandardSocle ι i hi.isEssentialMono
  let e := End.addEquiv.trans ((properCostandardHomEquiv hi le_rfl).trans End.addEquiv.symm)
  refine RingEquiv.ofBijective hu.simpleSocleEndHom ?_
  have he : ⇑hu.simpleSocleEndHom = ⇑e := by
    funext f
    apply End.ext
    apply (cancel_mono (properCostandardSocle ι i)).mp
    exact (hu.simpleSocleEndHom_comp f).trans
      (properCostandardHomEquiv_comp hi le_rfl f.asHom).symm
  rw [he]
  exact e.bijective

@[reassoc (attr := simp)]
theorem properCostandardSocleEndEquiv_comp [Simple (L i)] (hi : IsInjectiveEnvelope (ι i).hom)
    (f : End (properCostandard ι i)) :
    (properCostandardSocleEndEquiv hi f).asHom ≫ properCostandardSocle ι i =
      properCostandardSocle ι i ≫ f.asHom :=
  (isEssentialMono_properCostandardSocle ι i hi.isEssentialMono).simpleSocleEndHom_comp f

@[reassoc (attr := simp)]
theorem properCostandardSocle_properCostandardSocleEndEquiv_symm [Simple (L i)]
    (hi : IsInjectiveEnvelope (ι i).hom) (a : End (L i)) :
    properCostandardSocle ι i ≫ ((properCostandardSocleEndEquiv hi).symm a).asHom =
      a.asHom ≫ properCostandardSocle ι i := by
  rw [← properCostandardSocleEndEquiv_comp hi, RingEquiv.apply_symm_apply]

end TauCeti.StratifiedAlgebras
