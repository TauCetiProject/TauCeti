/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import TauCeti.AlgebraicTopology.SimplicialObject.Op
public import TauCeti.RingTheory.CotangentComplex.Model
import TauCeti.AlgebraicTopology.DoldKan.ModuleCat

/-!
# The complex of differentials of a contractible simplicial algebra

Let `P` be a simplicial commutative algebra over `A`, augmented to an `A`-algebra `B`. If `P` has
an extra degeneracy consisting of homomorphisms of `A`-algebras, then the complex of differentials
of `P` is a resolution of `Ω_(B/A)`: the morphism
`CategoryTheory.SimplicialObject.Augmented.toKaehler` is a quasi-isomorphism
(`CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.quasiIso_toKaehler`).

The extra degeneracy is one which splits the last face, as an extra degeneracy of the reversed
object `SimplicialObject.Augmented.opFunctor.obj P`, read on `P` through
`SimplicialObject.Augmented.ExtraDegeneracy.lastS`. This is the form in which a section of the
counit of a comonad contracts the resolution (`CategoryTheory.Comonad.opResolutionExtraDegeneracy`).

An extra degeneracy of the underlying simplicial set is not enough: the standard polynomial
resolution of any `B` has one, and its complex of differentials represents the cotangent complex
of `B`.
-/

public section

open CategoryTheory Opposite AlgebraicTopology Simplicial

universe u

namespace CategoryTheory.SimplicialObject.Augmented

open TauCeti

variable {A : Type u} [CommRing A] {P : SimplicialObject.Augmented (CommAlgCat.{u} A)}

namespace ExtraDegeneracy

variable (ed : ExtraDegeneracy (opFunctor.obj P))

private lemma lastS_δ_last_apply (n : ℕ) (t : P.left _⦋n⦌) :
    (P.left.δ (Fin.last (n + 1))).hom ((ed.lastS n).hom t) = t :=
  congrArg (fun f ↦ f.hom t) (ed.lastS_comp_δ_last n)

private lemma lastS_δ_castSucc_apply (n : ℕ) (i : Fin (n + 2)) (t : P.left _⦋n + 1⦌) :
    (P.left.δ i.castSucc).hom ((ed.lastS (n + 1)).hom t) =
      (ed.lastS n).hom ((P.left.δ i).hom t) :=
  congrArg (fun f ↦ f.hom t) (ed.lastS_comp_δ_castSucc n i)

private lemma lastS_zero_δ_zero_apply (t : P.left _⦋0⦌) (ht : P.augmentation _ t = 0) :
    (P.left.δ (n := 0) 0).hom ((ed.lastS 0).hom t) = 0 :=
  (congrArg (fun f ↦ f.hom t) ed.lastS_zero_comp_δ_zero).trans
    ((congrArg ed.lastS'.hom ht).trans (map_zero ed.lastS'.hom))

private lemma augmentation_lastS_apply (n : ℕ) (t : P.left _⦋n⦌) :
    P.augmentation _ ((ed.lastS n).hom t) = P.augmentation _ t :=
  congrArg (fun f ↦ f.hom t) (ed.lastS_comp_ε n)

/-- The map of modules of differentials induced by the extra degeneracy. -/
private noncomputable def differentialsExtraDegeneracy (n : ℕ) :
    P.differentials _⦋n⦌ ⟶ P.differentials _⦋n + 1⦌ :=
  (differentials.objIso P _).hom ≫ tensorDifferentials.map (ed.lastS n).hom
    (augmentation_lastS_apply ed n) ≫ (differentials.objIso P _).inv

private lemma differentialsExtraDegeneracy_D (n : ℕ) (t : P.left _⦋n⦌) :
    (differentialsExtraDegeneracy ed n).hom (differentials.D P _ t) =
      differentials.D P _ ((ed.lastS n).hom t) := by
  refine (congrArg (fun x ↦ (differentials.objIso P _).inv.hom
    ((tensorDifferentials.map (ed.lastS n).hom
      (augmentation_lastS_apply ed n)).hom x)) (differentials.objIso_hom_D P _ t)).trans ?_
  exact (congrArg (differentials.objIso P _).inv.hom (tensorDifferentials.map_D ..)).trans
    (differentials.objIso_inv_D ..)

private lemma differentialsExtraDegeneracy_δ_last (n : ℕ) :
    differentialsExtraDegeneracy ed n ≫ P.differentials.δ (Fin.last (n + 1)) = 𝟙 _ :=
  differentials.hom_ext fun t ↦ by
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, differentialsExtraDegeneracy_D]
    exact (P.differentials_map_D _ _).trans
      (congrArg _ (lastS_δ_last_apply ed n t))

private lemma differentialsExtraDegeneracy_δ_castSucc (n : ℕ) (i : Fin (n + 2)) :
    differentialsExtraDegeneracy ed (n + 1) ≫ P.differentials.δ i.castSucc =
      P.differentials.δ i ≫ differentialsExtraDegeneracy ed n :=
  differentials.hom_ext fun t ↦ by
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      differentialsExtraDegeneracy_D]
    refine (P.differentials_map_D _ _).trans <|
      (congrArg _ (lastS_δ_castSucc_apply ed n i t)).trans ?_
    exact ((congrArg (differentialsExtraDegeneracy ed n).hom (P.differentials_map_D _ _)).trans
      (differentialsExtraDegeneracy_D ed n _)).symm

include ed in
/-- **Differentials of a contractible simplicial algebra.** Let `P` be a simplicial `A`-algebra
augmented to `B`, with an extra degeneracy by homomorphisms of `A`-algebras which splits the last
face. Then the complex with terms `B ⊗_(P_n) Ω_(P_n/A)` is a resolution of `Ω_(B/A)`. -/
theorem quasiIso_toKaehler : QuasiIso P.toKaehler := by
  refine P.quasiIso_toKaehler (fun b ↦ ⟨ed.lastS'.hom b, ?_⟩) (fun t ht ↦ ?_) fun n ↦ ?_
  · exact congrArg (fun f ↦ f.hom b) ed.lastS'_comp_ε
  · -- The element `σ₀ t - s t` has faces `t - 0` and `t - t`.
    have h₀ : (P.left.δ (n := 0) 0).hom ((P.left.σ 0).hom t) = t :=
      congrArg (fun f ↦ f.hom t) (P.left.δ_comp_σ_self (i := (0 : Fin 1)))
    have h₁ : (P.left.δ (n := 0) 1).hom ((P.left.σ 0).hom t) = t :=
      congrArg (fun f ↦ f.hom t) (P.left.δ_comp_σ_succ (i := (0 : Fin 1)))
    refine ⟨(P.left.σ 0).hom t - (ed.lastS 0).hom t, ?_, ?_⟩
    · rw [map_sub, h₀, lastS_zero_δ_zero_apply ed t ht, sub_zero]
    · rw [map_sub, h₁]
      exact sub_eq_zero.2 (lastS_δ_last_apply ed 0 t).symm
  · -- In positive degrees, the map on differentials induced by `ed.lastS` contracts the complex, up
    -- to sign.
    refine P.differentials.alternatingFaceMapComplex_exactAt_succ_iff.2 fun z hz ↦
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
