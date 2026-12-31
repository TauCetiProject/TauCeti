/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.Framed.Problem

/-!
# Global deformation types and `T`-framed deformations of a fixed type

Let `ρbar : G →* GL n k` be a residual representation, in practice of the Galois group `G_{F,S}`
of the maximal extension of a number field `F` unramified outside a finite set `S` of places.
For each `v ∈ S` let `ι v : H v →ₜ* G` be a continuous homomorphism, in practice the map from a
decomposition group at `v`. A *global deformation type* `𝒮` for `ρbar` consists of a deformation
problem `D_v` for each restriction `ρbar ∘ ι v` and a determinant `χ : G →* Λˣ` reducing to the
determinant of `ρbar`. A lift `ρ` of `ρbar` is *of type `𝒮`* when `det ρ = χ` and `ρ ∘ ι v ∈ D_v`
for every `v ∈ S`; these lifts form a deformation problem `𝒮.problem` for `ρbar`.

For an index type `T`, in practice a subset of `S`, the `T`-framed deformations of type `𝒮` are the
`T`-framed deformations satisfying `𝒮.problem`
(`TauCeti.Deformation.DeformationProblem.framedStrictClassSubfunctor`); with `T` empty they are the
deformations of type `𝒮`. Their pro-representability, by the global `T`-framed deformation ring of
type `𝒮` (Khare–Wintenberger §4.1), is not proved here.

The local lift of a framed deformation along `ι v` at a frame `t ∈ T`
(`TauCeti.Deformation.FramedStrictClass.localLift`) is a lift of `ρbar ∘ ι v`. For a framed
deformation of type `𝒮` it satisfies the local problem `D_v`
(`TauCeti.Deformation.DeformationType.localLift_mem_localProblem`).

## Main definitions

* `TauCeti.Deformation.DeformationType Λ ρbar ι`: a global deformation type, a family of local
  deformation problems along the maps `ι v` together with a determinant.
* `TauCeti.Deformation.DeformationType.problem 𝒮`: the deformation problem of lifts of type `𝒮`.

## Main results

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

/-- The local condition at `v` with the restriction of the global determinant imposed.
This is the problem for the local factor of the fixed-determinant tensor product. -/
def localProblemFixedDet (v : S) : DeformationProblem Λ (ρbar.comp (ι v : H v →* G)) :=
  𝒮.localProblem v ⊓ DeformationProblem.fixedDet (𝒮.det.comp (ι v : H v →* G))
    (fun h ↦ 𝒮.det_residual (ι v h))

theorem localProblemFixedDet_def (v : S) :
    𝒮.localProblemFixedDet v = 𝒮.localProblem v ⊓
      DeformationProblem.fixedDet (𝒮.det.comp (ι v : H v →* G))
        (fun h ↦ 𝒮.det_residual (ι v h)) := (rfl)

@[simp]
theorem mem_localProblemFixedDet_obj_iff (v : S) {ρ : Lift (ρbar.comp (ι v : H v →* G)) A} :
    ρ ∈ (𝒮.localProblemFixedDet v).obj A ↔ ρ ∈ (𝒮.localProblem v).obj A ∧
      ρ ∈ fixedDetLifts _ (𝒮.det.comp (ι v : H v →* G)) A := by
  rw [localProblemFixedDet_def, DeformationProblem.mem_inf_obj,
    DeformationProblem.mem_fixedDet_obj_iff]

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
