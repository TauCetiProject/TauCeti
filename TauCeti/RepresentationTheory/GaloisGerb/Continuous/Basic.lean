/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.RepresentationTheory.GaloisGerb.Abelian
import TauCeti.RepresentationTheory.GaloisGerb.MonoEpi

/-!
# Continuous representations of a topological gerb

Let the total group `E` of a gerb be a topological group. A gerb representation is continuous for
the discrete topology on its vector space if the stabilizer of each vector is open in `E`. For the
limit gerb this is the category of representations in Kottwitz's theorem.

Continuous representations are closed under subobjects, quotients and finite products. So they form
an abelian category.

## Main definitions

* `GroupExtension.GerbRep.isContinuous`: the property that all stabilizers are open.
* `GroupExtension.ContinuousGerbRep`: the full subcategory of continuous representations.

## Main results

* `GroupExtension.ContinuousGerbRep.instAbelian`: continuous representations form an abelian
  category.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2 and §10.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped ZeroObject

namespace GroupExtension

universe f k x e v

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E] [TopologicalSpace E]
    (S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K))
    [DecidableEq X] (rho : Representation ℤ (K ≃ₐ[F] K) X)

namespace GerbRep

/-- A gerb representation is continuous for the discrete topology on the vector space: the
stabilizer of each vector is open. -/
def isContinuous : ObjectProperty (GerbRep.{f, k, x, e, v} S rho) :=
  fun V ↦ ∀ v : V.toEquivariant, IsOpen (MulAction.stabilizer E v : Set E)

variable {S rho}

/-- A gerb representation is continuous exactly when the stabilizer of each vector is open. -/
theorem isContinuous_iff {V : GerbRep.{f, k, x, e, v} S rho} :
    isContinuous S rho V ↔ ∀ v : V.toEquivariant, IsOpen (MulAction.stabilizer E v : Set E) :=
  .rfl

/-- Continuity passes to subobjects. -/
instance :
    (isContinuous.{f, k, x, e, v} S rho).IsClosedUnderSubobjects where
  prop_of_mono {V W} f _ hW v := by
    let := MulSemiringAction.compHom K S.rightHom
    convert hW (f.hom.hom v) using 2
    ext g
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← f.hom.comm,
      ((mono_iff_injective f).1 inferInstance).eq_iff]

variable [ContinuousMul E]

/-- Continuity passes to quotients. -/
instance :
    (isContinuous.{f, k, x, e, v} S rho).IsClosedUnderQuotients where
  prop_of_epi {V W} f _ hV w := by
    let := MulSemiringAction.compHom K S.rightHom
    obtain ⟨v, rfl⟩ := (epi_iff_surjective f).1 inferInstance w
    refine Subgroup.isOpen_mono (fun g hg ↦ ?_) (hV v)
    rw [MulAction.mem_stabilizer_iff, ← f.hom.comm, MulAction.mem_stabilizer_iff.1 hg]

/-- The zero representation is continuous. -/
instance : (isContinuous.{f, k, x, e, v} S rho).ContainsZero where
  exists_zero := by
    refine ⟨0, isZero_zero _, fun v ↦ ?_⟩
    let := MulSemiringAction.compHom K S.rightHom
    have h (w : (0 : GerbRep.{f, k, x, e, v} S rho).toEquivariant) : w = 0 :=
      congrArg (fun m : (0 : GerbRep.{f, k, x, e, v} S rho) ⟶ 0 ↦ m.hom.hom w)
        ((isZero_zero _).eq_of_src (𝟙 _) 0)
    convert isOpen_univ
    ext g
    simp [h v]

/-- Continuity passes to binary products. -/
instance :
    (isContinuous.{f, k, x, e, v} S rho).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro P ⟨p⟩ v
    let := MulSemiringAction.compHom K S.rightHom
    let a := p.π.app ⟨.left⟩
    let b := p.π.app ⟨.right⟩
    have hmono : Mono (kernelι a ≫ b) := ⟨fun {Z} s t h ↦ by
      rw [← cancel_mono (kernelι a)]
      refine p.isLimit.hom_ext ?_
      have hk : kernelι a ≫ a = 0 := kernelι_comp a
      -- `change` replaces the cone maps by their names `a` and `b`; no rewrite rule does this.
      rintro ⟨_ | _⟩
      · change (s ≫ kernelι a) ≫ a = (t ≫ kernelι a) ≫ a
        rw [Category.assoc, Category.assoc, hk, comp_zero, comp_zero]
      · change (s ≫ kernelι a) ≫ b = (t ≫ kernelι a) ≫ b
        rw [Category.assoc, Category.assoc, h]⟩
    refine Subgroup.isOpen_mono
      (H₁ := MulAction.stabilizer E (a.hom.hom v) ⊓ MulAction.stabilizer E (b.hom.hom v))
      (fun g ⟨ha, hb⟩ ↦ sub_eq_zero.1 ?_)
      ((p.prop_diag_obj ⟨.left⟩ (a.hom.hom v)).inter (p.prop_diag_obj ⟨.right⟩ (b.hom.hom v)))
    have ha' : a.hom.hom (g • v - v) = 0 := by rw [map_sub, a.hom.comm]; exact sub_eq_zero.2 ha
    have hb' : b.hom.hom (g • v - v) = 0 := by rw [map_sub, b.hom.comm]; exact sub_eq_zero.2 hb
    obtain ⟨u, hu⟩ := (apply_eq_zero_iff_exists_kernelι a _).1 ha'
    have h0 : u = 0 := (mono_iff_injective _).1 hmono (by
      refine Eq.trans ?_ (map_zero (kernelι a ≫ b).hom.hom).symm
      -- The linear map of a composite is the composite of the linear maps, by definition.
      change b.hom.hom ((kernelι a).hom.hom u) = 0
      rw [hu, hb'])
    rw [← hu, h0, map_zero]

/-- Continuity passes to finite products. -/
instance :
    (isContinuous.{f, k, x, e, v} S rho).IsClosedUnderFiniteProducts := .mk'

end GerbRep

/-- **Continuous gerb representations**, a full subcategory of all gerb representations. For the
limit gerb of a local field of characteristic zero or of a number field this is the target category
of Kottwitz's theorem. The grading by the characters of the band is a part of the object. -/
-- An abbreviation, so that instances of full subcategories are found.
abbrev ContinuousGerbRep := (GerbRep.isContinuous.{f, k, x, e, v} S rho).FullSubcategory

namespace ContinuousGerbRep

/-- **Continuous gerb representations form an abelian category.** -/
noncomputable instance instAbelian [ContinuousMul E] :
    Abelian (ContinuousGerbRep.{f, k, x, e, v} S rho) := inferInstance

end ContinuousGerbRep

end GroupExtension
