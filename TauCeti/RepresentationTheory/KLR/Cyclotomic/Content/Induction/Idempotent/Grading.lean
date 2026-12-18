/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction.Idempotent.Basic
public import TauCeti.RepresentationTheory.KLR.Serre.Grading

/-!
# Graded Serre decompositions of cyclotomic induction

A degree-zero idempotent in the final block defines graded cyclotomic induction, with
no shift. For the Serre idempotents on three strands, normalize the two outer functors
by raising degrees by the symmetrizer of the repeated colour. Their direct sum is then
isomorphic to the middle functor whenever the corresponding Cartan entry is `-1`.
The isomorphism is the ungraded Serre splitting, and is natural in the input module.

This is the graded relation between the functors attached to the projectives
`P(j i⁽²⁾)`, `P(i⁽²⁾ j)` and `P(iji)`. It holds over every commutative coefficient ring
for homogeneous parameters; no exactness or projectivity assumption on induction is needed.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Proposition 2.13.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for the induced Serre relations.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra GradedModuleCat

attribute [local instance] IsIdempotentElem.Induction.baseModule
  IsIdempotentElem.Induction.baseModule_isScalarTower

universe u₁ u₂ v

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) [Fact P.IsHomogeneous]
  (Λ : I → ℕ) (β ν : I →₀ ℕ) {m : ℕ}
  {E : QuiverHeckeAlgebra P m} (hE : IsIdempotentElem E)
  (hE₀ : E ∈ QuiverHeckeAlgebra.gradedPiece P m 0)

/-- Graded cyclotomic induction through a degree-zero idempotent of the final block,
with total tensor degree and no shift. -/
abbrev gradedIdempotentInductionFunctor :
    GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β) ⥤
      GradedModuleCat.{max u₁ u₂ v}
        (contentGradedPiece P Λ (n := β.degree + m) (β + ν)) :=
  (hE.map (blockConcat P Λ β ν)).gradedInductionFunctor
    (blockConcat_mem_contentGradedPiece P Λ β ν hE₀)
    (idempotentInductionMap P Λ β ν hE)
    (fun _ _ hx ↦ idempotentInductionMap_mem_grading P Λ β ν hE hE₀ hx)

/-- A tensor in idempotent induction has the sum of the two input degrees. -/
theorem tmul_mem_gradedIdempotentInductionFunctor_obj_piece
    (N : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β)) {p q : ℤ}
    {b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + m) (Λ := Λ) (β + ν)).Corner}
    {x : N} (hb : b ∈ contentGradedPiece P Λ (β + ν) p)
    (hx : x ∈ N.grading.piece q) :
    (IsIdempotentElem.Induction.tmul _
      (RingHomClass.toRingHom (idempotentInductionMap P Λ β ν hE)) b x :
        (gradedIdempotentInductionFunctor P Λ β ν hE hE₀).obj N) ∈
      ((gradedIdempotentInductionFunctor P Λ β ν hE hE₀).obj N).grading.piece (p + q) := by
  dsimp only [gradedIdempotentInductionFunctor, IsIdempotentElem.gradedInductionFunctor]
  exact IsIdempotentElem.tmul_mem_gradedInductionObj_piece _ _ _ _ N hb hx

/-- Forgetting the grading recovers induction through the same final idempotent. -/
def gradedIdempotentInductionFunctorCompToModuleCatIso :
    gradedIdempotentInductionFunctor.{u₁, u₂, v} P Λ β ν hE hE₀ ⋙ toModuleCat ≅
      toModuleCat ⋙ idempotentInductionFunctor P Λ β ν hE :=
  IsIdempotentElem.gradedInductionFunctorCompToModuleCatIso _ _ _ _

variable (i j : I)

/-- The three normalized Serre induction functors: the outer two raise degrees by `dᵢ`,
while the middle functor is unshifted. -/
-- Expose the tensor carriers, as for `IsIdempotentElem.gradedInductionFunctor`, so that
-- the forward and inverse splitting formulas can use the ungraded tensor equivalence.
@[expose]
def gradedSerreInductionFunctor (r : Fin 3) :
    GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β) ⥤
      GradedModuleCat.{max u₁ u₂ v}
        (contentGradedPiece P Λ (n := β.degree + 3) (β + ν)) :=
  gradedIdempotentInductionFunctor P Λ β ν (isIdempotentElem_serreIdempotent i j r)
    (serreIdempotent_mem_gradedPiece i j r) ⋙
      shiftFunctor (if r = 1 then 0 else (A.symmetrizer i : ℤ))

/-- Membership in a normalized Serre induction piece includes its projective shift. -/
@[simp]
theorem mem_gradedSerreInductionFunctor_obj_piece_iff (r : Fin 3)
    (N : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β)) (p : ℤ)
    (x : (gradedSerreInductionFunctor P Λ β ν i j r).obj N) :
    x ∈ ((gradedSerreInductionFunctor P Λ β ν i j r).obj N).grading.piece p ↔
      x ∈ ((gradedIdempotentInductionFunctor P Λ β ν
        (isIdempotentElem_serreIdempotent i j r)
        (serreIdempotent_mem_gradedPiece i j r)).obj N).grading.piece
          (p - if r = 1 then 0 else (A.symmetrizer i : ℤ)) :=
  mem_shiftObj_piece_iff _ _ _ _

variable {P Λ β ν i j}
  (ha : A.cartan i j = -1)
  (N : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β))

private theorem serreInduction_left_isHomogeneous :
    LinearMap.IsHomogeneous
      ((serreInductionEquiv P Λ β ν ha (toModuleCat.obj N)).toLinearMap.comp
        (LinearMap.inl _ _ _))
      ((gradedIdempotentInductionFunctor P Λ β ν
        (isIdempotentElem_serreIdempotent i j 0)
        (serreIdempotent_mem_gradedPiece i j 0)).obj N).grading.piece
      ((gradedIdempotentInductionFunctor P Λ β ν
        (isIdempotentElem_serreIdempotent i j 1)
        (serreIdempotent_mem_gradedPiece i j 1)).obj N).grading.piece
      (A.symmetrizer i : ℤ) := by
  let M := ((gradedIdempotentInductionFunctor P Λ β ν
      (isIdempotentElem_serreIdempotent i j 1)
      (serreIdempotent_mem_gradedPiece i j 1)).obj N)
  apply IsIdempotentElem.gradedInductionObj_isHomogeneous_of_tmul (Q := M)
  intro p q b n hb hn
  have hz := blockConcat_mem_contentGradedPiece (n := β.degree) P Λ β ν
    (serreDifferential_zero_mem_gradedPiece ha)
  have hm : (IsIdempotentElem.Induction.tmul _ _
      (b * blockConcat P Λ β ν (serreDifferential P i j 0)) n : M) ∈
        M.grading.piece (p + q + (A.symmetrizer i : ℤ)) := by
    simpa only [add_right_comm] using
      tmul_mem_gradedIdempotentInductionFunctor_obj_piece P Λ β ν _ _ N
        (SetLike.mul_mem_graded hb hz) hn
  exact (congrArg (fun z : M ↦ z ∈ M.grading.piece
    (p + q + (A.symmetrizer i : ℤ)))
      (serreInductionEquiv_apply_tmul_left (N := toModuleCat.obj N) Λ ha b n)).mpr hm

private theorem serreInduction_right_isHomogeneous :
    LinearMap.IsHomogeneous
      ((serreInductionEquiv P Λ β ν ha (toModuleCat.obj N)).toLinearMap.comp
        (LinearMap.inr _ _ _))
      ((gradedIdempotentInductionFunctor P Λ β ν
        (isIdempotentElem_serreIdempotent i j 2)
        (serreIdempotent_mem_gradedPiece i j 2)).obj N).grading.piece
      ((gradedIdempotentInductionFunctor P Λ β ν
        (isIdempotentElem_serreIdempotent i j 1)
        (serreIdempotent_mem_gradedPiece i j 1)).obj N).grading.piece
      (A.symmetrizer i : ℤ) := by
  let M := ((gradedIdempotentInductionFunctor P Λ β ν
      (isIdempotentElem_serreIdempotent i j 1)
      (serreIdempotent_mem_gradedPiece i j 1)).obj N)
  apply IsIdempotentElem.gradedInductionObj_isHomogeneous_of_tmul (Q := M)
  intro p q b n hb hn
  have hz := blockConcat_mem_contentGradedPiece (n := β.degree) P Λ β ν
    ((QuiverHeckeAlgebra.gradedPiece P 3 _).smul_mem
      (↑(P.t i j (A.ne_of_cartan_eq_neg_one ha))⁻¹ : k)
      (serreHomotopy_one_mem_gradedPiece ha))
  rw [← serreNormalizedHomotopy_one ha] at hz
  have hm : (IsIdempotentElem.Induction.tmul _ _
      (b * blockConcat P Λ β ν (serreNormalizedHomotopy (P := P) ha 1)) n : M) ∈
        M.grading.piece (p + q + (A.symmetrizer i : ℤ)) := by
    simpa only [add_right_comm] using
      tmul_mem_gradedIdempotentInductionFunctor_obj_piece P Λ β ν _ _ N
        (SetLike.mul_mem_graded hb hz) hn
  exact (congrArg (fun z : M ↦ z ∈ M.grading.piece
    (p + q + (A.symmetrizer i : ℤ)))
      (serreInductionEquiv_apply_tmul_right (N := toModuleCat.obj N) Λ ha b n)).mpr hm

variable (P Λ β ν) in
/-- The graded cyclotomic Serre splitting for `aᵢⱼ = -1`, normalized by the shifts of the
Serre projectives. The underlying linear equivalence is `serreInductionEquiv`. -/
def serreGradedInductionIso :
    directSumObj ![(gradedSerreInductionFunctor P Λ β ν i j 0).obj N,
      (gradedSerreInductionFunctor P Λ β ν i j 2).obj N] ≅
        (gradedSerreInductionFunctor P Λ β ν i j 1).obj N := by
  let e : (directSumObj ![(gradedSerreInductionFunctor P Λ β ν i j 0).obj N,
      (gradedSerreInductionFunctor P Λ β ν i j 2).obj N]) ≃ₗ[
        (isIdempotentElem_mkAlgHom_contentIdempotent
          (P := P) (n := β.degree + 3) (Λ := Λ) (β + ν)).Corner]
      (gradedSerreInductionFunctor P Λ β ν i j 1).obj N := ((DirectSum.linearEquivFunOnFintype
    (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + 3) (Λ := Λ) (β + ν)).Corner (Fin 2)
    (fun r ↦ (![(gradedSerreInductionFunctor P Λ β ν i j 0).obj N,
      (gradedSerreInductionFunctor P Λ β ν i j 2).obj N] r))).trans
        (LinearEquiv.piFinTwo _ _)).trans
          (serreInductionEquiv P Λ β ν ha (toModuleCat.obj N))
  apply isoMk e
  have he : LinearMap.IsHomogeneous e.toLinearMap
      (directSumObj ![(gradedSerreInductionFunctor P Λ β ν i j 0).obj N,
        (gradedSerreInductionFunctor P Λ β ν i j 2).obj N]).grading.piece
      ((gradedSerreInductionFunctor P Λ β ν i j 1).obj N).grading.piece 0 := by
    apply LinearMap.isHomogeneous_def.mpr
    intro p x hx
    rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff] at hx
    have h₀ := hx 0
    have h₂ := hx 1
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₂
    erw [mem_gradedSerreInductionFunctor_obj_piece_iff] at h₀ h₂ ⊢
    simp only [show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
      ite_false, ite_true, sub_zero, add_zero] at h₀ h₂ ⊢
    have hl := (serreInduction_left_isHomogeneous ha N).map_mem h₀
    have hr := (serreInduction_right_isHomogeneous ha N).map_mem h₂
    rw [sub_add_cancel] at hl hr
    have hs := add_mem hl hr
    have hp : ((x 0, 0) + (0, x 1)) = (x 0, x 1) :=
      Prod.ext (add_zero _) (zero_add _)
    have heval := (congrArg (serreInductionEquiv P Λ β ν ha (toModuleCat.obj N)) hp).symm.trans
      (map_add (serreInductionEquiv P Λ β ν ha (toModuleCat.obj N)) (x 0, 0) (0, x 1))
    -- The finite direct sum is read as its two coordinates by the chosen equivalence.
    change serreInductionEquiv P Λ β ν ha (toModuleCat.obj N) (x 0, x 1) ∈ _
    exact (congrArg (fun z : (gradedSerreInductionFunctor P Λ β ν i j 1).obj N ↦
      z ∈ ((gradedIdempotentInductionFunctor P Λ β ν
        (isIdempotentElem_serreIdempotent i j 1)
        (serreIdempotent_mem_gradedPiece i j 1)).obj N).grading.piece p)
      heval).mpr hs
  exact fun p x ↦ (he.linearEquiv_mem_piece_iff p x).symm

variable (P Λ β ν) in
/-- The graded splitting uses the ungraded Serre equivalence on the two coordinates. -/
@[simp]
theorem serreGradedInductionIso_hom_apply
    (x : directSumObj ![(gradedSerreInductionFunctor P Λ β ν i j 0).obj N,
      (gradedSerreInductionFunctor P Λ β ν i j 2).obj N]) :
    (serreGradedInductionIso P Λ β ν ha N).hom.hom x =
      serreInductionEquiv P Λ β ν ha (toModuleCat.obj N) (x 0, x 1) := (rfl)

variable (P Λ β ν) in
/-- The first inverse coordinate is the first coordinate of the ungraded inverse. -/
@[simp]
theorem serreGradedInductionIso_inv_apply_zero
    (x : (gradedSerreInductionFunctor P Λ β ν i j 1).obj N) :
    (serreGradedInductionIso P Λ β ν ha N).inv.hom x 0 =
      ((serreInductionEquiv P Λ β ν ha (toModuleCat.obj N)).symm x).1 := (rfl)

variable (P Λ β ν) in
/-- The second inverse coordinate is the second coordinate of the ungraded inverse. -/
@[simp]
theorem serreGradedInductionIso_inv_apply_one
    (x : (gradedSerreInductionFunctor P Λ β ν i j 1).obj N) :
    (serreGradedInductionIso P Λ β ν ha N).inv.hom x 1 =
      ((serreInductionEquiv P Λ β ν ha (toModuleCat.obj N)).symm x).2 := (rfl)

variable (P Λ β ν) in
/-- The graded Serre splitting commutes with induction of module maps, expressed through
its two underlying coordinates. -/
theorem gradedSerreInductionFunctor_map_serreGradedInductionIso
    {N N' : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β)} (u : N ⟶ N')
    (x : directSumObj ![(gradedSerreInductionFunctor P Λ β ν i j 0).obj N,
      (gradedSerreInductionFunctor P Λ β ν i j 2).obj N]) :
    ((gradedSerreInductionFunctor P Λ β ν i j 1).map u).hom
        ((serreGradedInductionIso P Λ β ν ha N).hom.hom x) =
      serreInductionEquiv P Λ β ν ha (toModuleCat.obj N')
        (((gradedSerreInductionFunctor P Λ β ν i j 0).map u).hom (x 0),
          ((gradedSerreInductionFunctor P Λ β ν i j 2).map u).hom (x 1)) :=
  idempotentInductionFunctor_map_serreInductionEquiv Λ ha
    (toModuleCat.map u) (x 0, x 1)

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
