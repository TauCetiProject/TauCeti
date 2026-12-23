/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import TauCeti.AlgebraicTopology.SimplicialObject.Op
public import TauCeti.RingTheory.CotangentComplex.Model
import Mathlib.Algebra.Homology.SingleHomology
import TauCeti.AlgebraicTopology.DoldKan.ModuleCat

/-!
# The complex of differentials of a contractible simplicial algebra

Let `P` be a simplicial commutative algebra over `A`, augmented to an `A`-algebra `B`. If `P` has
an extra degeneracy consisting of homomorphisms of `A`-algebras, then the complex of differentials
of `P` is a resolution of `Ω_(B/A)`: the morphism
`CategoryTheory.SimplicialObject.Augmented.toKaehler` is a quasi-isomorphism
(`CategoryTheory.SimplicialObject.Augmented.quasiIso_toKaehler_of_extraDegeneracy`).

The extra degeneracy is one which splits the last face, as an extra degeneracy of the reversed
object `SimplicialObject.Augmented.opFunctor.obj P`. This is the form in which a section of the
counit of a comonad contracts the resolution (`CategoryTheory.Comonad.opResolutionExtraDegeneracy`).

An extra degeneracy of the underlying simplicial set is not enough: the standard polynomial
resolution of any `B` has one, and its complex of differentials represents the cotangent complex
of `B`.
-/

public section

open CategoryTheory Opposite AlgebraicTopology ComplexShape Simplicial

universe u

namespace CategoryTheory.SimplicialObject.Augmented

open TauCeti

variable {A : Type u} [CommRing A] {P : SimplicialObject.Augmented (CommAlgCat.{u} A)}

/-- The complex of differentials resolves `Ω_(B/A)` if its cohomology vanishes in negative degrees
and `P_1 ⇉ P_0 → B` satisfies the hypotheses of `quasiIsoAt_toKaehler`. -/
theorem quasiIso_toKaehler (hε : Function.Surjective (P.augmentation (op (.mk 0))))
    (hP : ∀ t, P.augmentation (op (.mk 0)) t = 0 →
      ∃ q, (P.left.δ (n := 0) 0).hom q = t ∧ (P.left.δ (n := 0) 1).hom q = 0)
    (h : ∀ n : ℕ, ((alternatingFaceMapComplex _).obj P.differentials).ExactAt (n + 1)) :
    QuasiIso P.toKaehler where
  quasiIsoAt i := by
    by_cases hi : i = 0
    · subst hi
      exact P.quasiIsoAt_toKaehler hε hP
    · refine (quasiIsoAt_iff_exactAt' _ _ (HomologicalComplex.exactAt_single_obj _ _ _ _ hi)).2 ?_
      refine HomologicalComplex.ExactAt.of_iso ?_ P.differentialsComplexIso.symm
      by_cases hi' : ∃ n : ℕ, embeddingDownNat.f n = i
      · obtain ⟨n, rfl⟩ := hi'
        obtain _ | n := n
        · simp at hi
        · exact (HomologicalComplex.extend_exactAt_iff _ _ rfl).2 (h n)
      · exact HomologicalComplex.extend_exactAt _ _ _ fun n hn ↦ hi' ⟨n, hn⟩

section ExtraDegeneracy

variable (ed : ExtraDegeneracy (opFunctor.obj P))

/-- The extra degeneracy `ed.s n`, as a homomorphism between terms of `P`. The terms of
`opFunctor.obj P` are those of `P` by definition. -/
private def extraDegeneracyHom (n : ℕ) : P.left _⦋n⦌ ⟶ P.left _⦋n + 1⦌ := ed.s n

private lemma extraDegeneracyHom_δ_last (n : ℕ) (t : P.left _⦋n⦌) :
    (P.left.δ (Fin.last (n + 1))).hom ((extraDegeneracyHom ed n).hom t) = t := by
  have h := ed.s_comp_δ₀ n
  rw [opFunctor_obj_left_δ, Fin.rev_zero] at h
  exact congrArg (fun f ↦ f.hom t) h

private lemma extraDegeneracyHom_δ_castSucc (n : ℕ) (i : Fin (n + 2)) (t : P.left _⦋n + 1⦌) :
    (P.left.δ i.castSucc).hom ((extraDegeneracyHom ed (n + 1)).hom t) =
      (extraDegeneracyHom ed n).hom ((P.left.δ i).hom t) := by
  have h := ed.s_comp_δ n i.rev
  rw [opFunctor_obj_left_δ, opFunctor_obj_left_δ, Fin.rev_succ, Fin.rev_rev] at h
  exact congrArg (fun f ↦ f.hom t) h

private lemma extraDegeneracyHom_zero_δ_zero (t : P.left _⦋0⦌) (ht : P.augmentation _ t = 0) :
    (P.left.δ (n := 0) 0).hom ((extraDegeneracyHom ed 0).hom t) = 0 := by
  have h := ed.s₀_comp_δ₁
  rw [opFunctor_obj_left_δ, opFunctor_obj_hom_app] at h
  refine (congrArg (fun f ↦ f.hom t) h).trans ?_
  -- `SimplicialObject.opObjIso` is the identity.
  exact (congrArg ed.s'.hom ht).trans (map_zero ed.s'.hom)

private lemma augmentation_extraDegeneracyHom (n : ℕ) (t : P.left _⦋n⦌) :
    P.augmentation _ ((extraDegeneracyHom ed n).hom t) = P.augmentation _ t :=
  (P.augmentation_map (SimplexCategory.δ (Fin.last (n + 1))).op _).symm.trans
    (congrArg _ (extraDegeneracyHom_δ_last ed n t))

/-- The map of modules of differentials induced by the extra degeneracy. -/
private noncomputable def differentialsExtraDegeneracy (n : ℕ) :
    P.differentials _⦋n⦌ ⟶ P.differentials _⦋n + 1⦌ :=
  (differentials.objIso P _).hom ≫ tensorDifferentials.map (extraDegeneracyHom ed n).hom
    (augmentation_extraDegeneracyHom ed n) ≫ (differentials.objIso P _).inv

private lemma differentialsExtraDegeneracy_D (n : ℕ) (t : P.left _⦋n⦌) :
    (differentialsExtraDegeneracy ed n).hom (differentials.D P _ t) =
      differentials.D P _ ((extraDegeneracyHom ed n).hom t) := by
  refine (congrArg (fun x ↦ (differentials.objIso P _).inv.hom
    ((tensorDifferentials.map (extraDegeneracyHom ed n).hom
      (augmentation_extraDegeneracyHom ed n)).hom x)) (differentials.objIso_hom_D P _ t)).trans ?_
  exact (congrArg (differentials.objIso P _).inv.hom (tensorDifferentials.map_D ..)).trans
    (differentials.objIso_inv_D ..)

private lemma differentialsExtraDegeneracy_δ_last (n : ℕ) :
    differentialsExtraDegeneracy ed n ≫ P.differentials.δ (Fin.last (n + 1)) = 𝟙 _ :=
  differentials.hom_ext fun t ↦ by
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, differentialsExtraDegeneracy_D]
    exact (P.differentials_map_D _ _).trans
      (congrArg _ (extraDegeneracyHom_δ_last ed n t))

private lemma differentialsExtraDegeneracy_δ_castSucc (n : ℕ) (i : Fin (n + 2)) :
    differentialsExtraDegeneracy ed (n + 1) ≫ P.differentials.δ i.castSucc =
      P.differentials.δ i ≫ differentialsExtraDegeneracy ed n :=
  differentials.hom_ext fun t ↦ by
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      differentialsExtraDegeneracy_D]
    refine (P.differentials_map_D _ _).trans <|
      (congrArg _ (extraDegeneracyHom_δ_castSucc ed n i t)).trans ?_
    exact ((congrArg (differentialsExtraDegeneracy ed n).hom (P.differentials_map_D _ _)).trans
      (differentialsExtraDegeneracy_D ed n _)).symm

include ed in
/-- **Differentials of a contractible simplicial algebra.** Let `P` be a simplicial `A`-algebra
augmented to `B`, with an extra degeneracy by homomorphisms of `A`-algebras which splits the last
face. Then the complex with terms `B ⊗_(P_n) Ω_(P_n/A)` is a resolution of `Ω_(B/A)`. -/
theorem quasiIso_toKaehler_of_extraDegeneracy : QuasiIso P.toKaehler := by
  refine quasiIso_toKaehler (fun b ↦ ⟨ed.s'.hom b, ?_⟩) (fun t ht ↦ ?_) fun n ↦ ?_
  · have h := ed.s'_comp_ε
    rw [opFunctor_obj_hom_app] at h
    -- `SimplicialObject.opObjIso` is the identity.
    exact congrArg (fun f ↦ f.hom b) h
  · -- The element `σ₀ t - s t` has faces `t - 0` and `t - t`.
    have h₀ : (P.left.δ (n := 0) 0).hom ((P.left.σ 0).hom t) = t :=
      congrArg (fun f ↦ f.hom t) (P.left.δ_comp_σ_self (i := (0 : Fin 1)))
    have h₁ : (P.left.δ (n := 0) 1).hom ((P.left.σ 0).hom t) = t :=
      congrArg (fun f ↦ f.hom t) (P.left.δ_comp_σ_succ (i := (0 : Fin 1)))
    refine ⟨(P.left.σ 0).hom t - (extraDegeneracyHom ed 0).hom t, ?_, ?_⟩
    · rw [map_sub, h₀, extraDegeneracyHom_zero_δ_zero ed t ht, sub_zero]
    · rw [map_sub, h₁]
      exact sub_eq_zero.2 (extraDegeneracyHom_δ_last ed 0 t).symm
  · refine P.differentials.alternatingFaceMapComplex_exactAt_succ_iff.2 fun z hz ↦
      ⟨(-1 : ℤ) ^ (n + 2) • (differentialsExtraDegeneracy ed (n + 1)).hom z, ?_⟩
    have hs : ((alternatingFaceMapComplex _).obj P.differentials).d (n + 2) (n + 1)
        ((differentialsExtraDegeneracy ed (n + 1)).hom z) = (-1 : ℤ) ^ (n + 2) • z := by
      rw [P.differentials.alternatingFaceMapComplex_d_apply_of_δ_castSucc_eq_zero fun i ↦ ?_]
      · exact congrArg _ (ConcreteCategory.congr_hom
          (differentialsExtraDegeneracy_δ_last ed (n + 1)) z)
      · exact (ConcreteCategory.congr_hom (differentialsExtraDegeneracy_δ_castSucc ed n i) z).trans
          ((congrArg (differentialsExtraDegeneracy ed n).hom (hz i)).trans (map_zero _))
    rw [map_zsmul, hs, smul_smul, ← mul_pow]
    simp

end ExtraDegeneracy

end CategoryTheory.SimplicialObject.Augmented
