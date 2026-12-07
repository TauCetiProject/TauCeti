/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.LocalLift
public import TauCeti.RingTheory.Deformation.Problem

/-!
# Global deformation types and `T`-framed deformations of a fixed type

Let `ρbar : G →* GL n k` be a residual representation, in practice of the Galois group `G_{F,S}`
of the maximal extension of a number field `F` unramified outside a finite set `S` of places.
For each `v ∈ S` let `ι v : H v →ₜ* G` be a continuous homomorphism, in practice the map from a
decomposition group at `v`. A *global deformation type* `𝒮` for `ρbar` consists of a deformation
problem `D_v` for each restriction `ρbar ∘ ι v` and a determinant `χ : G →* Λˣ` reducing to the
determinant of `ρbar`. A lift `ρ` of `ρbar` is *of type `𝒮`* when `det ρ = χ` and `ρ ∘ ι v ∈ D_v`
for every `v ∈ S`; these lifts form a deformation problem `𝒮.problem` for `ρbar`.

For a deformation problem `D` for `ρbar` and an index type `T`, in practice a subset of `S`, the
`T`-framed deformations satisfying `D` are those whose underlying strict class satisfies `D`. They
form a subfunctor of the functor of `T`-framed deformations. For `D = 𝒮.problem` this is the
functor of `T`-framed deformations of type `𝒮`, whose representing ring is the global `T`-framed
deformation ring of type `𝒮`; with `T` empty it is the deformation functor of type `𝒮`.

The frames make the local restrictions of a framed deformation into lifts: the local lift at
`t ∈ T` along `ι v` is `(α t)⁻¹ (ρ ∘ ι v) (α t)`, which does not depend on the representative
`(ρ, α)` (`TauCeti.Deformation.FramedStrictClass.localLift`). For a framed deformation of type `𝒮`
this local lift satisfies the local problem `D_v`
(`TauCeti.Deformation.DeformationType.localLift_mem_localProblem`). These local lifts are what will
classify the map from the completed tensor product of the local framed rings to the global framed
ring.

## Main definitions

* `TauCeti.Deformation.DeformationProblem.framedStrictClassSubfunctor D T`: the `T`-framed
  deformations whose underlying strict class satisfies `D`.
* `TauCeti.Deformation.DeformationProblem.forgetFraming D T`: forgetting the frames, from the
  `T`-framed deformations satisfying `D` to the strict classes satisfying `D`.
* `TauCeti.Deformation.DeformationType Λ ρbar ι`: a global deformation type, a family of local
  deformation problems along the maps `ι v` together with a determinant.
* `TauCeti.Deformation.DeformationType.problem 𝒮`: the deformation problem of lifts of type `𝒮`.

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
* `TauCeti.Deformation.DeformationType.mem_problem_obj_iff`: a lift is of type `𝒮` exactly when it
  has determinant `χ` and each of its restrictions satisfies the corresponding local problem.
* `TauCeti.Deformation.DeformationType.localLift_mem_localProblem`: the local lifts of a framed
  deformation of type `𝒮` satisfy the local problems.
* `TauCeti.Deformation.DeformationType.problem_eq_fixedDet`: with every local problem unrestricted,
  the lifts of type `𝒮` are the lifts with determinant `χ`.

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

/-! ### Framed deformations satisfying a deformation problem -/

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

/-- With no frames, forgetting the frames is an isomorphism: the framed deformations satisfying `D`
are the strict classes satisfying `D`. -/
instance (T : Type w) [IsEmpty T] : IsIso (D.forgetFraming T) :=
  (NatTrans.isIso_iff_isIso_app _).mpr fun A ↦ (isIso_iff_bijective _).mpr
    ⟨fun _ _ h ↦ Subtype.ext (FramedStrictClass.forgetFramingEquivOfIsEmpty.injective
      ((FramedStrictClass.forgetFramingEquivOfIsEmpty_apply _).trans ((congrArg Subtype.val h).trans
        (FramedStrictClass.forgetFramingEquivOfIsEmpty_apply _).symm))),
     D.forgetFraming_app_surjective T A⟩

/-- Over the residue field there is at most one framed deformation satisfying `D`. -/
instance (T : Type y) :
    Subsingleton ((D.framedStrictClassSubfunctor T).toFunctor.obj (residue Λ k)) :=
  @Set.subsingleton_coe_of_subsingleton (FramedStrictClass ρbar T (residue Λ k)) _ _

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

/-! ### Global deformation types -/

section DeformationType

variable {S : Type*} {H : S → Type*} [∀ v, Monoid (H v)] [∀ v, TopologicalSpace (H v)]

variable (Λ ρbar) in
/-- A *global deformation type* for `ρbar` along continuous homomorphisms `ι v : H v →ₜ* G`,
`v ∈ S`, such as the maps from the decomposition groups at the places of `S`: a deformation problem
for each restriction `ρbar ∘ ι v` and a determinant `χ : G →* Λˣ` reducing to the determinant of
`ρbar`. -/
@[ext]
structure DeformationType (ι : ∀ v, H v →ₜ* G) where
  /-- The local deformation problem `D_v` for the restriction of `ρbar` along `ι v`. -/
  localProblem (v : S) : DeformationProblem Λ (ρbar.comp (ι v : H v →* G))
  /-- The prescribed determinant `χ` of the lifts. -/
  det : G →* Λˣ
  /-- The prescribed determinant reduces to the determinant of `ρbar`. -/
  det_residual (g : G) : GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (det g)

namespace DeformationType

variable {ι : ∀ v, H v →ₜ* G} (𝒮 : DeformationType Λ ρbar ι)

/-- The lifts of *type* `𝒮`: the lifts with determinant `χ` whose restriction along each `ι v`
satisfies the local problem `D_v`, as a deformation problem for `ρbar`. -/
def problem : DeformationProblem Λ ρbar :=
  DeformationProblem.fixedDet 𝒮.det 𝒮.det_residual ⊓ ⨅ v, (𝒮.localProblem v).comap (ι v)

/-- A lift is of type `𝒮` exactly when it has determinant `χ` and each of its restrictions
satisfies the corresponding local problem. -/
@[simp]
theorem mem_problem_obj_iff {ρ : Lift ρbar A} :
    ρ ∈ 𝒮.problem.obj A ↔
      ρ ∈ fixedDetLifts ρbar 𝒮.det A ∧ ∀ v, ρ.restrict (ι v) ∈ (𝒮.localProblem v).obj A := by
  simp [problem]

/-- A strict class is of type `𝒮` exactly when it has determinant `χ` and each of its restrictions
satisfies the corresponding local problem. -/
theorem mem_problem_strictClassSubfunctor_obj_iff {c : StrictClass ρbar A} :
    c ∈ 𝒮.problem.strictClassSubfunctor.obj A ↔
      c ∈ (fixedDetStrictClassFunctor Λ ρbar 𝒮.det).obj A ∧
        ∀ v, c.restrict (ι v) ∈ (𝒮.localProblem v).strictClassSubfunctor.obj A := by
  obtain ⟨ρ, rfl⟩ := StrictClass.mk_surjective c
  simp [StrictClass.mk_mem_fixedDetStrictClassFunctor_obj_iff]

/-- Lifts of type `𝒮` have determinant `χ`. -/
theorem problem_le_fixedDet : 𝒮.problem ≤ DeformationProblem.fixedDet 𝒮.det 𝒮.det_residual :=
  inf_le_left

/-- Lifts of type `𝒮` satisfy the local problem at each `v` after restriction along `ι v`. -/
theorem problem_le_comap (v : S) : 𝒮.problem ≤ (𝒮.localProblem v).comap (ι v) :=
  inf_le_right.trans (iInf_le _ v)

/-- With every local problem unrestricted, the lifts of type `𝒮` are the lifts with determinant
`χ`. -/
theorem problem_eq_fixedDet (h : ∀ v, 𝒮.localProblem v = ⊤) :
    𝒮.problem = DeformationProblem.fixedDet 𝒮.det 𝒮.det_residual := by
  simp [problem, h]

/-- The local lift at any frame of a `T`-framed deformation of type `𝒮` along `ι v` satisfies the
local problem `D_v`. -/
theorem localLift_mem_localProblem {T : Type y} {c : FramedStrictClass ρbar T A}
    (hc : c ∈ (𝒮.problem.framedStrictClassSubfunctor T).obj A) (v : S) (t : T) :
    c.localLift (ι v) t ∈ (𝒮.localProblem v).obj A := by
  obtain ⟨x, rfl⟩ := FramedStrictClass.mk_surjective c
  rw [DeformationProblem.localLift_mem_iff,
    DeformationProblem.mk_mem_framedStrictClassSubfunctor_obj_iff]
  exact DeformationProblem.le_iff.mp (𝒮.problem_le_comap v) _ _
    ((DeformationProblem.mk_mem_framedStrictClassSubfunctor_obj_iff _).mp hc)

end DeformationType

end DeformationType

end TauCeti.Deformation
