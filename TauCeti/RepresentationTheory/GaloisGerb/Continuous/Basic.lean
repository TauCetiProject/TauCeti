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
limit gerb `E_F` of a number field `F` the finite-dimensional ones form the category `Rep(E_F)` in
Iakovenko's tensor equivalence `Isoc_F ≅ Rep(E_F)`.

Continuous representations are closed under subobjects, quotients and finite products. So they form
an abelian category.

## Main definitions

* `GroupExtension.GerbRep.isContinuous`: the property that all stabilizers are open.
* `GroupExtension.ContinuousGerbRep`: the full subcategory of continuous representations.

The instances below are the closure properties. Mathlib's instance for full subcategories then finds
`Abelian (ContinuousGerbRep S rho)`.

## References

* S. Iakovenko, *Representations of the Kottwitz gerbes*, §5.3 and Proposition 5.2, for the category
  `Rep(E_F)` and the equivalence `Isoc_F ≅ Rep(E_F)`.
* R. Kottwitz, *B(G) for all local and global fields*, §2 and §10, for the gerbs and their limit.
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

/-- Continuity passes to quotients. -/
instance [SeparatelyContinuousMul E] :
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
    have h (w : (0 : GerbRep.{f, k, x, e, v} S rho).toEquivariant) : w = 0 := by
      have h₀ := congrArg (fun m : (0 : GerbRep.{f, k, x, e, v} S rho) ⟶ 0 ↦ m.hom.hom w)
        ((isZero_zero _).eq_of_src (𝟙 _) 0)
      simpa only [id_hom, zero_hom, EquivariantModuleCat.id_hom, EquivariantModuleCat.zero_hom,
        LinearMap.id_apply, LinearMap.zero_apply] using h₀
    convert isOpen_univ
    ext g
    simp [h v]

/-- Continuity passes to binary products. -/
instance :
    (isContinuous.{f, k, x, e, v} S rho).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro P ⟨p⟩ v
    let := MulSemiringAction.compHom K S.rightHom
    let U := forgetToEquivariant.{f, k, x, e, v} S rho ⋙ EquivariantModuleCat.forget K E
    let a := p.π.app ⟨.left⟩
    let b := p.π.app ⟨.right⟩
    -- The stabilizer of `v` is the intersection of the stabilizers of its two components.
    have h : MulAction.stabilizer E v =
        MulAction.stabilizer E (a.hom.hom v) ⊓ MulAction.stabilizer E (b.hom.hom v) := by
      ext g
      rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
        MulAction.mem_stabilizer_iff, ← a.hom.comm, ← b.hom.comm]
      refine ⟨fun hg ↦ by rw [hg]; exact ⟨rfl, rfl⟩, fun ⟨ha, hb⟩ ↦
        Concrete.isLimit_ext _ (isLimitOfPreserves U p.isLimit) (g • v) v ?_⟩
      -- `U` sends a projection to its underlying linear map, by definition.
      rintro ⟨_ | _⟩
      · exact ha
      · exact hb
    rw [h]
    exact (p.prop_diag_obj ⟨.left⟩ (a.hom.hom v)).inter (p.prop_diag_obj ⟨.right⟩ (b.hom.hom v))

/-- Continuity passes to finite products. -/
instance :
    (isContinuous.{f, k, x, e, v} S rho).IsClosedUnderFiniteProducts := .mk'

end GerbRep

/-- **Continuous gerb representations**, a full subcategory of all gerb representations. For the
limit gerb `E_F` of a number field `F` the finite-dimensional ones form the category `Rep(E_F)` of
Iakovenko's tensor equivalence `Isoc_F ≅ Rep(E_F)` (*Representations of the Kottwitz gerbes*,
Proposition 5.2). The grading by the characters of the band is a part of the object. -/
-- An abbreviation, so that instances of full subcategories are found, also the abelian structure.
abbrev ContinuousGerbRep := (GerbRep.isContinuous.{f, k, x, e, v} S rho).FullSubcategory

end GroupExtension
