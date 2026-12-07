/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.LocalLift
public import TauCeti.RingTheory.Deformation.Problem

/-!
# Framed deformations satisfying a deformation problem

For a deformation problem `D` for `ρbar` and an index type `T`, the `T`-framed deformations
satisfying `D` are those whose underlying strict class satisfies `D`. They form a subfunctor of the
functor of `T`-framed deformations of `ρbar`. Forgetting the frames maps it onto the strict classes
satisfying `D`, and with `T` empty this is an isomorphism.

The frames make the local restrictions of a framed deformation into lifts: the local lift at
`t ∈ T` along `ι : H →ₜ* G` is `(α t)⁻¹ (ρ ∘ ι) (α t)`, which does not depend on the representative
`(ρ, α)` (`TauCeti.Deformation.FramedStrictClass.localLift`). It satisfies a deformation problem
`D'` for `ρbar ∘ ι` exactly when the framed deformation satisfies the pullback of `D'` along `ι`.

## Main definitions

* `TauCeti.Deformation.DeformationProblem.framedStrictClassSubfunctor D T`: the `T`-framed
  deformations whose underlying strict class satisfies `D`.
* `TauCeti.Deformation.DeformationProblem.forgetFraming D T`: forgetting the frames, from the
  `T`-framed deformations satisfying `D` to the strict classes satisfying `D`.

## Main results

* `TauCeti.Deformation.DeformationProblem.localLift_mem_iff`: the local lift of a framed
  deformation along `ι` satisfies a problem `D'` for `ρbar ∘ ι` exactly when the framed deformation
  satisfies the pullback of `D'`.
* `TauCeti.Deformation.DeformationProblem.forgetFraming` is an epimorphism, and an isomorphism when
  `T` is empty: with no frames, the framed deformations satisfying `D` are the strict classes
  satisfying `D`.
* `TauCeti.Deformation.DeformationProblem.nonempty_framedStrictClassSubfunctor_residue_iff` and the
  `Subsingleton` instance: over the residue field there is exactly one framed deformation satisfying
  `D` when `ρbar` is continuous for the discrete topology on `k`.

## References

* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §§3.20–3.21.
* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (II)*, Invent. Math. 178 (2009),
  §4.1.
-/

public section

open CategoryTheory Matrix

universe u v w x y

namespace TauCeti.Deformation

open ArtinLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n] {G : Type w} [Monoid G] [TopologicalSpace G]
  {ρbar : G →* GL n k} {A : ArtinLocalAlg Λ k}

namespace DeformationProblem

variable (D : DeformationProblem Λ ρbar)

/-- The `T`-framed deformations satisfying the deformation problem `D`: those whose underlying
strict class satisfies `D`, as a subfunctor of the functor of `T`-framed deformations of `ρbar`. -/
def framedStrictClassSubfunctor (T : Type y) : Subfunctor (framedStrictClassFunctor Λ ρbar T) where
  obj A := {c | c.forgetFraming ∈ D.strictClassSubfunctor.obj A}
  map f c hc := (congrArg (· ∈ D.strictClassSubfunctor.obj _)
    (FramedStrictClass.forgetFraming_map f c)).mpr (D.strictClassSubfunctor.map f hc)

/-- A framed deformation satisfies `D` exactly when its underlying strict class does. -/
@[simp]
theorem mem_framedStrictClassSubfunctor_obj_iff {T : Type y} {c : FramedStrictClass ρbar T A} :
    c ∈ (D.framedStrictClassSubfunctor T).obj A ↔
      c.forgetFraming ∈ D.strictClassSubfunctor.obj A :=
  Iff.rfl

/-- The class of a framed lift satisfies `D` exactly when its underlying lift does. -/
theorem mk_mem_framedStrictClassSubfunctor_obj_iff {T : Type y} {x : FramedLift ρbar T A} :
    FramedStrictClass.mk x ∈ (D.framedStrictClassSubfunctor T).obj A ↔ x.toLift ∈ D.obj A := by
  simp

/-- Every framed deformation satisfies the unrestricted problem. -/
@[simp]
theorem framedStrictClassSubfunctor_top (T : Type y) :
    (⊤ : DeformationProblem Λ ρbar).framedStrictClassSubfunctor T = ⊤ :=
  Subfunctor.ext (funext fun _ ↦ Set.eq_univ_of_forall fun c ↦
    (mem_framedStrictClassSubfunctor_obj_iff (c := c) _).mpr
      (by rw [strictClassSubfunctor_top]; exact Set.mem_univ _))

/-- Reindexing the frames along `e : T' → T` does not change whether a framed deformation
satisfies `D`. -/
theorem comapFrame_mem_framedStrictClassSubfunctor_obj_iff {T T' : Type y} (e : T' → T)
    {c : FramedStrictClass ρbar T A} :
    c.comapFrame e ∈ (D.framedStrictClassSubfunctor T').obj A ↔
      c ∈ (D.framedStrictClassSubfunctor T).obj A := by
  simp

/-- The local lift along `ι : H →ₜ* G` at any frame of a framed deformation satisfies a problem
`D'` for `ρbar ∘ ι` exactly when the framed deformation satisfies the pullback of `D'` along `ι`. -/
theorem localLift_mem_iff {H : Type*} [Monoid H] [TopologicalSpace H] (ι : H →ₜ* G)
    (D' : DeformationProblem Λ (ρbar.comp (ι : H →* G))) {T : Type y} (t : T)
    {c : FramedStrictClass ρbar T A} :
    c.localLift ι t ∈ D'.obj A ↔ c ∈ ((D'.comap ι).framedStrictClassSubfunctor T).obj A := by
  rw [← mk_mem_strictClassSubfunctor_obj_iff, FramedStrictClass.mk_localLift,
    mem_framedStrictClassSubfunctor_obj_iff, mem_comap_strictClassSubfunctor_obj_iff]

/- The framed deformation functor takes values in `Type (max w v x y)` and the deformation functor
in `Type (max w v x)`, so forgetting the frames takes the index type `T` in the universe of `G`. -/
/-- Forgetting the frames, as a natural transformation from the `T`-framed deformations satisfying
`D` to the strict classes satisfying `D`. -/
def forgetFraming (T : Type w) :
    (D.framedStrictClassSubfunctor T).toFunctor ⟶ D.strictClassSubfunctor.toFunctor where
  app A := TypeCat.ofHom fun c ↦ ⟨c.val.forgetFraming, c.property⟩
  naturality A B f := by
    ext c : 3
    exact Subtype.ext (FramedStrictClass.forgetFraming_map f c.val)

/-- Forgetting the frames sends a framed deformation satisfying `D` to its underlying strict
class. -/
theorem coe_forgetFraming_app_apply (T : Type w) (A : ArtinLocalAlg Λ k)
    (c : (D.framedStrictClassSubfunctor T).toFunctor.obj A) :
    ((D.forgetFraming T).app A c).val = FramedStrictClass.forgetFraming c.val :=
  (rfl)

/-- Every strict class satisfying `D` carries a framing. -/
theorem forgetFraming_app_surjective (T : Type w) (A : ArtinLocalAlg Λ k) :
    Function.Surjective ((D.forgetFraming T).app A) := fun c ↦ by
  obtain ⟨c', hc'⟩ := FramedStrictClass.forgetFraming_surjective (T := T) c.val
  exact ⟨⟨c', (mem_framedStrictClassSubfunctor_obj_iff D).mpr (hc' ▸ c.property)⟩,
    Subtype.ext ((coe_forgetFraming_app_apply D T A _).trans hc')⟩

/-- Forgetting the frames is an epimorphism: every strict class satisfying `D` carries a
framing. -/
instance (T : Type w) : Epi (D.forgetFraming T) :=
  (NatTrans.epi_iff_epi_app _).mpr fun A ↦
    (epi_iff_surjective _).mpr (D.forgetFraming_app_surjective T A)

/-- With no frames, a strict class satisfying `D` carries at most one framing. -/
theorem forgetFraming_app_injective (T : Type w) [IsEmpty T] (A : ArtinLocalAlg Λ k) :
    Function.Injective ((D.forgetFraming T).app A) := fun c c' h ↦ by
  -- With no frames, forgetting the frames is the equivalence `forgetFramingEquivOfIsEmpty`.
  have hinj : Function.Injective
      (FramedStrictClass.forgetFraming : FramedStrictClass ρbar T A → StrictClass ρbar A) := by
    intro x y hxy
    rw [← FramedStrictClass.forgetFramingEquivOfIsEmpty_apply,
      ← FramedStrictClass.forgetFramingEquivOfIsEmpty_apply] at hxy
    exact FramedStrictClass.forgetFramingEquivOfIsEmpty.injective hxy
  exact Subtype.ext (hinj (congrArg Subtype.val h))

/-- With no frames, forgetting the frames is an isomorphism: the framed deformations satisfying `D`
are the strict classes satisfying `D`. -/
instance (T : Type w) [IsEmpty T] : IsIso (D.forgetFraming T) :=
  (NatTrans.isIso_iff_isIso_app _).mpr fun A ↦ (isIso_iff_bijective _).mpr
    ⟨D.forgetFraming_app_injective T A, D.forgetFraming_app_surjective T A⟩

/-- Over the residue field there is at most one framed deformation satisfying `D`. -/
instance (T : Type y) :
    Subsingleton ((D.framedStrictClassSubfunctor T).toFunctor.obj (residue Λ k)) :=
  ⟨fun c c' ↦ Subtype.ext
    (Subsingleton.elim (α := FramedStrictClass ρbar T (residue Λ k)) c.val c'.val)⟩

/-- There is a framed deformation over the residue field satisfying `D` exactly when `ρbar` is
continuous for the discrete topology on `k`. -/
theorem nonempty_framedStrictClassSubfunctor_residue_iff (T : Type y) :
    Nonempty ((D.framedStrictClassSubfunctor T).toFunctor.obj (residue Λ k)) ↔
      IsLocallyConstant ρbar := by
  refine ⟨fun ⟨c⟩ ↦ (FramedStrictClass.nonempty_residue_iff (Λ := Λ) (T := T)).mp ⟨c.val⟩,
    fun h ↦ ?_⟩
  obtain ⟨x⟩ := (FramedLift.nonempty_residue_iff (Λ := Λ) (T := T)).mpr h
  exact ⟨⟨FramedStrictClass.mk x,
    (D.mk_mem_framedStrictClassSubfunctor_obj_iff).mpr (D.residue_mem x.toLift)⟩⟩

end DeformationProblem

end TauCeti.Deformation
