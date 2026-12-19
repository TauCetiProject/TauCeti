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

/-- The forward forgetting comparison is the identity on the underlying induction module. -/
@[simp]
theorem gradedIdempotentInductionFunctorCompToModuleCatIso_hom_app
    (N : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β)) :
    (gradedIdempotentInductionFunctorCompToModuleCatIso P Λ β ν hE hE₀).hom.app N = 𝟙 _ :=
  IsIdempotentElem.gradedInductionFunctorCompToModuleCatIso_hom_app _ _ _ _ N

/-- The inverse forgetting comparison is the identity on the underlying induction module. -/
@[simp]
theorem gradedIdempotentInductionFunctorCompToModuleCatIso_inv_app
    (N : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β)) :
    (gradedIdempotentInductionFunctorCompToModuleCatIso P Λ β ν hE hE₀).inv.app N = 𝟙 _ :=
  IsIdempotentElem.gradedInductionFunctorCompToModuleCatIso_inv_app _ _ _ _ N

section Splitting

variable {P β ν} {E₀ E₁ E₂ a₀ b₀ a₁ b₁ : QuiverHeckeAlgebra P m}
  (ha₀ : a₀ * E₁ = a₀) (hb₁ : b₁ * E₁ = b₁)
  (h₀ : a₀ * b₀ = E₀) (h₂ : b₁ * a₁ = E₂) (h₁ : b₀ * a₀ + a₁ * b₁ = E₁)
  (ha : a₀ * a₁ = 0) (hb : b₁ * b₀ = 0)
  (hE₀ : E₀ ∈ QuiverHeckeAlgebra.gradedPiece P m 0)
  (hE₁ : E₁ ∈ QuiverHeckeAlgebra.gradedPiece P m 0)
  (hE₂ : E₂ ∈ QuiverHeckeAlgebra.gradedPiece P m 0) {s₀ s₂ : ℤ}
  (ha₀s : a₀ ∈ QuiverHeckeAlgebra.gradedPiece P m s₀)
  (hb₁s : b₁ ∈ QuiverHeckeAlgebra.gradedPiece P m s₂)
  (N : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β))

/-- A homogeneous split complex induces a graded splitting of cyclotomic induction.
The two outer summands are shifted by the degrees of the forward intertwiners;
no degree assumptions on the inverse intertwiners are needed. -/
def idempotentGradedInductionIso :
    directSumObj ![
      ((gradedIdempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_left ha₀ h₀ h₁ ha) hE₀).obj N).shiftObj s₀,
      ((gradedIdempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_right hb₁ h₂ h₁ hb) hE₂).obj N).shiftObj s₂] ≅
      (gradedIdempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_middle ha₀ hb₁ h₁) hE₁).obj N := by
  let hL := isIdempotentElem_of_splitting_left ha₀ h₀ h₁ ha
  let hM := isIdempotentElem_of_splitting_middle ha₀ hb₁ h₁
  let hR := isIdempotentElem_of_splitting_right hb₁ h₂ h₁ hb
  exact IsIdempotentElem.gradedInductionProdIso
    (𝒜 := contentGradedPiece P Λ (n := β.degree) β)
    (ℬ := contentGradedPiece P Λ (n := β.degree + m) (β + ν))
    (a₀ := blockConcat P Λ β ν a₀) (b₀ := blockConcat P Λ β ν b₀)
    (a₁ := blockConcat P Λ β ν a₁) (b₁ := blockConcat P Λ β ν b₁)
    (hL.map (blockConcat P Λ β ν))
    (hM.map (blockConcat P Λ β ν))
    (hR.map (blockConcat P Λ β ν))
    (blockConcat_mem_contentGradedPiece P Λ β ν hE₀)
    (blockConcat_mem_contentGradedPiece P Λ β ν hE₁)
    (blockConcat_mem_contentGradedPiece P Λ β ν hE₂)
    (idempotentInductionMap P Λ β ν hL) (idempotentInductionMap P Λ β ν hM)
    (idempotentInductionMap P Λ β ν hR)
    (fun _ _ hx ↦ idempotentInductionMap_mem_grading P Λ β ν hL hE₀ hx)
    (fun _ _ hx ↦ idempotentInductionMap_mem_grading P Λ β ν hM hE₁ hx)
    (fun _ _ hx ↦ idempotentInductionMap_mem_grading P Λ β ν hR hE₂ hx)
    (by rw [← map_mul, h₀]) (by rw [← map_mul, h₂])
    (by rw [← map_mul, ← map_mul, ← map_add, h₁])
    (by rw [← map_mul, ha, map_zero]) (by rw [← map_mul, hb, map_zero])
    (val_idempotentInductionMap_mul_blockConcat Λ _ _
      ((mul_left_differential_of_splitting ha₀ h₀ h₁ ha).trans ha₀.symm))
    (val_idempotentInductionMap_mul_blockConcat Λ _ _
      ((mul_right_homotopy_of_splitting hb₁ h₂ h₁ hb).trans hb₁.symm))
    (blockConcat_mem_contentGradedPiece P Λ β ν ha₀s)
    (blockConcat_mem_contentGradedPiece P Λ β ν hb₁s) N

/-- The graded split-complex map is the ungraded equivalence on the two coordinates. -/
@[simp]
theorem idempotentGradedInductionIso_hom_apply
    (x : directSumObj ![((gradedIdempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_left ha₀ h₀ h₁ ha) hE₀).obj N).shiftObj s₀,
      ((gradedIdempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_right hb₁ h₂ h₁ hb) hE₂).obj N).shiftObj s₂]) :
    (idempotentGradedInductionIso Λ ha₀ hb₁ h₀ h₂ h₁ ha hb hE₀ hE₁ hE₂ ha₀s hb₁s N).hom.hom x =
      idempotentInductionProdEquiv Λ ha₀ hb₁ h₀ h₂ h₁ ha hb (toModuleCat.obj N) (x 0, x 1) := by
  rw [idempotentInductionProdEquiv_eq]
  dsimp only [idempotentGradedInductionIso]
  -- The algebra maps are coerced with RingHomClass.toRingHom in the generic formula.
  -- erw matches those definitionally equal corner maps and tensor carriers.
  erw [IsIdempotentElem.gradedInductionProdIso_hom_apply]
  rfl

/-- The first inverse coordinate is the corresponding ungraded inverse coordinate. -/
@[simp]
theorem idempotentGradedInductionIso_inv_apply_zero
    (x : (gradedIdempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_middle ha₀ hb₁ h₁) hE₁).obj N) :
    (idempotentGradedInductionIso Λ ha₀ hb₁ h₀ h₂ h₁ ha hb hE₀ hE₁ hE₂ ha₀s hb₁s N).inv.hom x 0 =
      ((idempotentInductionProdEquiv Λ ha₀ hb₁ h₀ h₂ h₁ ha hb (toModuleCat.obj N)).symm x).1 := by
  rw [idempotentInductionProdEquiv_eq]
  dsimp only [idempotentGradedInductionIso]
  -- The algebra maps are coerced with RingHomClass.toRingHom in the generic formula.
  -- erw matches those definitionally equal corner maps and tensor carriers.
  erw [IsIdempotentElem.gradedInductionProdIso_inv_apply_zero]
  rfl

/-- The second inverse coordinate is the corresponding ungraded inverse coordinate. -/
@[simp]
theorem idempotentGradedInductionIso_inv_apply_one
    (x : (gradedIdempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_middle ha₀ hb₁ h₁) hE₁).obj N) :
    (idempotentGradedInductionIso Λ ha₀ hb₁ h₀ h₂ h₁ ha hb hE₀ hE₁ hE₂ ha₀s hb₁s N).inv.hom x 1 =
      ((idempotentInductionProdEquiv Λ ha₀ hb₁ h₀ h₂ h₁ ha hb (toModuleCat.obj N)).symm x).2 := by
  rw [idempotentInductionProdEquiv_eq]
  dsimp only [idempotentGradedInductionIso]
  -- The algebra maps are coerced with RingHomClass.toRingHom in the generic formula.
  -- erw matches those definitionally equal corner maps and tensor carriers.
  erw [IsIdempotentElem.gradedInductionProdIso_inv_apply_one]
  rfl

/-- A homogeneous split complex gives a natural graded cyclotomic induction decomposition. -/
def idempotentGradedInductionNatIso :
    directSumFunctor ![gradedIdempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_left ha₀ h₀ h₁ ha) hE₀ ⋙ shiftFunctor s₀,
      gradedIdempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_right hb₁ h₂ h₁ hb) hE₂ ⋙ shiftFunctor s₂] ≅
      gradedIdempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_middle ha₀ hb₁ h₁) hE₁ := by
  let hL := isIdempotentElem_of_splitting_left ha₀ h₀ h₁ ha
  let hM := isIdempotentElem_of_splitting_middle ha₀ hb₁ h₁
  let hR := isIdempotentElem_of_splitting_right hb₁ h₂ h₁ hb
  exact IsIdempotentElem.gradedInductionProdNatIso
    (𝒜 := contentGradedPiece P Λ (n := β.degree) β)
    (ℬ := contentGradedPiece P Λ (n := β.degree + m) (β + ν))
    (a₀ := blockConcat P Λ β ν a₀) (b₀ := blockConcat P Λ β ν b₀)
    (a₁ := blockConcat P Λ β ν a₁) (b₁ := blockConcat P Λ β ν b₁)
    (hL.map (blockConcat P Λ β ν))
    (hM.map (blockConcat P Λ β ν))
    (hR.map (blockConcat P Λ β ν))
    (blockConcat_mem_contentGradedPiece P Λ β ν hE₀)
    (blockConcat_mem_contentGradedPiece P Λ β ν hE₁)
    (blockConcat_mem_contentGradedPiece P Λ β ν hE₂)
    (idempotentInductionMap P Λ β ν hL) (idempotentInductionMap P Λ β ν hM)
    (idempotentInductionMap P Λ β ν hR)
    (fun _ _ hx ↦ idempotentInductionMap_mem_grading P Λ β ν hL hE₀ hx)
    (fun _ _ hx ↦ idempotentInductionMap_mem_grading P Λ β ν hM hE₁ hx)
    (fun _ _ hx ↦ idempotentInductionMap_mem_grading P Λ β ν hR hE₂ hx)
    (by rw [← map_mul, h₀]) (by rw [← map_mul, h₂])
    (by rw [← map_mul, ← map_mul, ← map_add, h₁])
    (by rw [← map_mul, ha, map_zero]) (by rw [← map_mul, hb, map_zero])
    (val_idempotentInductionMap_mul_blockConcat Λ _ _
      ((mul_left_differential_of_splitting ha₀ h₀ h₁ ha).trans ha₀.symm))
    (val_idempotentInductionMap_mul_blockConcat Λ _ _
      ((mul_right_homotopy_of_splitting hb₁ h₂ h₁ hb).trans hb₁.symm))
    (blockConcat_mem_contentGradedPiece P Λ β ν ha₀s)
    (blockConcat_mem_contentGradedPiece P Λ β ν hb₁s)

/-- The forward natural component is the graded object splitting after comparing sum families. -/
@[simp]
theorem idempotentGradedInductionNatIso_hom_app :
    (idempotentGradedInductionNatIso Λ ha₀ hb₁ h₀ h₂ h₁ ha hb hE₀ hE₁ hE₂ ha₀s hb₁s).hom.app N =
      (directSumFunctorFinTwoObjIso
        (gradedIdempotentInductionFunctor P Λ β ν
          (isIdempotentElem_of_splitting_left ha₀ h₀ h₁ ha) hE₀ ⋙ shiftFunctor s₀)
        (gradedIdempotentInductionFunctor P Λ β ν
          (isIdempotentElem_of_splitting_right hb₁ h₂ h₁ hb) hE₂ ⋙ shiftFunctor s₂) N).hom ≫
          (idempotentGradedInductionIso Λ ha₀ hb₁ h₀ h₂ h₁ ha hb hE₀ hE₁ hE₂ ha₀s hb₁s N).hom := by
  dsimp only [idempotentGradedInductionNatIso, idempotentGradedInductionIso]
  rw [IsIdempotentElem.gradedInductionProdNatIso_hom_app]

/-- The inverse natural component is the object inverse followed by the sum comparison. -/
@[simp]
theorem idempotentGradedInductionNatIso_inv_app :
    (idempotentGradedInductionNatIso Λ ha₀ hb₁ h₀ h₂ h₁ ha hb hE₀ hE₁ hE₂ ha₀s hb₁s).inv.app N =
      (idempotentGradedInductionIso Λ ha₀ hb₁ h₀ h₂ h₁ ha hb hE₀ hE₁ hE₂ ha₀s hb₁s N).inv ≫
        (directSumFunctorFinTwoObjIso
          (gradedIdempotentInductionFunctor P Λ β ν
            (isIdempotentElem_of_splitting_left ha₀ h₀ h₁ ha) hE₀ ⋙ shiftFunctor s₀)
          (gradedIdempotentInductionFunctor P Λ β ν
            (isIdempotentElem_of_splitting_right hb₁ h₂ h₁ hb) hE₂ ⋙ shiftFunctor s₂) N).inv := by
  dsimp only [idempotentGradedInductionNatIso, idempotentGradedInductionIso]
  rw [IsIdempotentElem.gradedInductionProdNatIso_inv_app]

end Splitting

variable (i j : I)

/-- The three normalized Serre induction functors: the outer two raise degrees by `dᵢ`,
while the middle functor is unshifted. -/
-- The object carriers must reduce to the induction tensors in the computation lemmas.
@[expose, implicit_reducible]
def gradedSerreInductionFunctor (r : Fin 3) :
    GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β) ⥤
      GradedModuleCat.{max u₁ u₂ v}
        (contentGradedPiece P Λ (n := β.degree + 3) (β + ν)) :=
  gradedIdempotentInductionFunctor P Λ β ν (isIdempotentElem_serreIdempotent i j r)
    (serreIdempotent_mem_gradedPiece i j r) ⋙
      shiftFunctor (if r = 1 then 0 else (A.symmetrizer i : ℤ))

/-- The normalized Serre functor is idempotent induction followed by its grading shift. -/
theorem gradedSerreInductionFunctor_def (r : Fin 3) :
    gradedSerreInductionFunctor P Λ β ν i j r =
      gradedIdempotentInductionFunctor P Λ β ν (isIdempotentElem_serreIdempotent i j r)
        (serreIdempotent_mem_gradedPiece i j r) ⋙
          shiftFunctor (if r = 1 then 0 else (A.symmetrizer i : ℤ)) :=
  (rfl)

/-- The normalized Serre object is the induction object with its projective grading shift. -/
theorem gradedSerreInductionFunctor_obj (r : Fin 3)
    (N : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β)) :
    (gradedSerreInductionFunctor P Λ β ν i j r).obj N =
      ((gradedIdempotentInductionFunctor P Λ β ν (isIdempotentElem_serreIdempotent i j r)
        (serreIdempotent_mem_gradedPiece i j r)).obj N).shiftObj
          (if r = 1 then 0 else (A.symmetrizer i : ℤ)) :=
  (rfl)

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

/-- Normalizing the grading leaves the underlying induction map unchanged. -/
@[simp]
theorem gradedSerreInductionFunctor_map_hom (r : Fin 3)
    {N N' : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β)} (u : N ⟶ N') :
    ((gradedSerreInductionFunctor P Λ β ν i j r).map u).hom =
      ((idempotentInductionFunctor P Λ β ν
        (isIdempotentElem_serreIdempotent i j r)).map (toModuleCat.map u)).hom :=
  (rfl)

/-- Forgetting the normalized grading recovers induction through the Serre idempotent. -/
def gradedSerreInductionFunctorCompToModuleCatIso (r : Fin 3) :
    gradedSerreInductionFunctor.{u₁, u₂, v} P Λ β ν i j r ⋙ toModuleCat ≅
      toModuleCat ⋙ idempotentInductionFunctor P Λ β ν
        (isIdempotentElem_serreIdempotent i j r) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    ext x
    rfl)

/-- The forward forgetting comparison is the identity on the underlying induction module. -/
@[simp]
theorem gradedSerreInductionFunctorCompToModuleCatIso_hom_app (r : Fin 3)
    (N : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β)) :
    (gradedSerreInductionFunctorCompToModuleCatIso P Λ β ν i j r).hom.app N = 𝟙 _ :=
  (rfl)

/-- The inverse forgetting comparison is the identity on the underlying induction module. -/
@[simp]
theorem gradedSerreInductionFunctorCompToModuleCatIso_inv_app (r : Fin 3)
    (N : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β)) :
    (gradedSerreInductionFunctorCompToModuleCatIso P Λ β ν i j r).inv.app N = 𝟙 _ :=
  (rfl)

variable {P Λ β ν i j}
  (ha : A.cartan i j = -1)
  (N : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β))

variable (P Λ β ν) in
/-- The graded cyclotomic Serre splitting for `aᵢⱼ = -1`, normalized by the shifts of the
Serre projectives. The underlying linear equivalence is `serreInductionEquiv`. -/
def serreGradedInductionIso :
    directSumObj ![(gradedSerreInductionFunctor P Λ β ν i j 0).obj N,
      (gradedSerreInductionFunctor P Λ β ν i j 2).obj N] ≅
        (gradedSerreInductionFunctor P Λ β ν i j 1).obj N := by
  obtain ⟨hd₀, _, _, hη₁, h₀, h₂, h₁, hdd, hηη⟩ := serreSplitting (P := P) ha
  have hη := (QuiverHeckeAlgebra.gradedPiece P 3 _).smul_mem
    (↑(P.t i j (A.ne_of_cartan_eq_neg_one ha))⁻¹ : k)
    (serreHomotopy_one_mem_gradedPiece ha)
  rw [← serreNormalizedHomotopy_one ha] at hη
  exact idempotentGradedInductionIso Λ hd₀ hη₁ h₀ h₂ h₁ hdd hηη
    (serreIdempotent_mem_gradedPiece i j 0) (serreIdempotent_mem_gradedPiece i j 1)
    (serreIdempotent_mem_gradedPiece i j 2) (serreDifferential_zero_mem_gradedPiece ha) hη N ≪≫
      ((shiftFunctorZeroIso _).app _).symm

variable (P Λ β ν) in
/-- The graded splitting uses the ungraded Serre equivalence on the two coordinates. -/
@[simp]
theorem serreGradedInductionIso_hom_apply
    (x : directSumObj ![(gradedSerreInductionFunctor P Λ β ν i j 0).obj N,
      (gradedSerreInductionFunctor P Λ β ν i j 2).obj N]) :
    (serreGradedInductionIso P Λ β ν ha N).hom.hom x =
      serreInductionEquiv P Λ β ν ha (toModuleCat.obj N) (x 0, x 1) := by
  rw [serreInductionEquiv_eq]
  dsimp only [serreGradedInductionIso]
  rw [Iso.trans_hom]
  simp only [GradedModuleCat.hom_comp, Iso.symm_hom, Iso.app_inv,
    hom_shiftFunctorZeroIso_inv_app, LinearMap.comp_apply, LinearMap.id_apply]
  -- The normalized functors and the generic shifts have definitionally equal carriers.
  erw [idempotentGradedInductionIso_hom_apply]

variable (P Λ β ν) in
/-- The first inverse coordinate is the first coordinate of the ungraded inverse. -/
@[simp]
theorem serreGradedInductionIso_inv_apply_zero
    (x : (gradedSerreInductionFunctor P Λ β ν i j 1).obj N) :
    (serreGradedInductionIso P Λ β ν ha N).inv.hom x 0 =
      ((serreInductionEquiv P Λ β ν ha (toModuleCat.obj N)).symm x).1 := by
  rw [serreInductionEquiv_eq]
  dsimp only [serreGradedInductionIso]
  rw [Iso.trans_inv]
  simp only [GradedModuleCat.hom_comp, Iso.symm_inv, Iso.app_hom,
    hom_shiftFunctorZeroIso_hom_app, LinearMap.comp_apply, LinearMap.id_apply]
  -- The normalized functors and the generic shifts have definitionally equal carriers.
  erw [idempotentGradedInductionIso_inv_apply_zero]

variable (P Λ β ν) in
/-- The second inverse coordinate is the second coordinate of the ungraded inverse. -/
@[simp]
theorem serreGradedInductionIso_inv_apply_one
    (x : (gradedSerreInductionFunctor P Λ β ν i j 1).obj N) :
    (serreGradedInductionIso P Λ β ν ha N).inv.hom x 1 =
      ((serreInductionEquiv P Λ β ν ha (toModuleCat.obj N)).symm x).2 := by
  rw [serreInductionEquiv_eq]
  dsimp only [serreGradedInductionIso]
  rw [Iso.trans_inv]
  simp only [GradedModuleCat.hom_comp, Iso.symm_inv, Iso.app_hom,
    hom_shiftFunctorZeroIso_hom_app, LinearMap.comp_apply, LinearMap.id_apply]
  -- The normalized functors and the generic shifts have definitionally equal carriers.
  erw [idempotentGradedInductionIso_inv_apply_one]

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
          ((gradedSerreInductionFunctor P Λ β ν i j 2).map u).hom (x 1)) := by
  rw [serreGradedInductionIso_hom_apply]
  exact idempotentInductionFunctor_map_serreInductionEquiv Λ ha
    (toModuleCat.map u) (x 0, x 1)

variable (P Λ β ν i j) in
/-- The direct sum of the two normalized outer Serre induction functors. -/
abbrev gradedSerreInductionSumFunctor :
    GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β) ⥤
      GradedModuleCat.{max u₁ u₂ v}
        (contentGradedPiece P Λ (n := β.degree + 3) (β + ν)) :=
  directSumFunctor ![gradedSerreInductionFunctor P Λ β ν i j 0,
    gradedSerreInductionFunctor P Λ β ν i j 2]

variable (P Λ β ν) in
/-- The graded cyclotomic Serre decomposition is natural in the graded input module. -/
def serreGradedInductionNatIso :
    gradedSerreInductionSumFunctor P Λ β ν i j ≅
      gradedSerreInductionFunctor P Λ β ν i j 1 := by
  obtain ⟨hd₀, _, _, hη₁, h₀, h₂, h₁, hdd, hηη⟩ := serreSplitting (P := P) ha
  have hη := (QuiverHeckeAlgebra.gradedPiece P 3 _).smul_mem
    (↑(P.t i j (A.ne_of_cartan_eq_neg_one ha))⁻¹ : k)
    (serreHomotopy_one_mem_gradedPiece ha)
  rw [← serreNormalizedHomotopy_one ha] at hη
  exact idempotentGradedInductionNatIso Λ hd₀ hη₁ h₀ h₂ h₁ hdd hηη
    (serreIdempotent_mem_gradedPiece i j 0) (serreIdempotent_mem_gradedPiece i j 1)
    (serreIdempotent_mem_gradedPiece i j 2) (serreDifferential_zero_mem_gradedPiece ha) hη ≪≫
      (Functor.rightUnitor _).symm ≪≫
        Functor.isoWhiskerLeft _ (shiftFunctorZeroIso _).symm

variable (P Λ β ν) in
/-- The forward component compares the two direct-sum families,
then applies the graded splitting. -/
@[simp]
theorem serreGradedInductionNatIso_hom_app :
    (serreGradedInductionNatIso P Λ β ν ha).hom.app N =
      (directSumFunctorFinTwoObjIso (gradedSerreInductionFunctor P Λ β ν i j 0)
        (gradedSerreInductionFunctor P Λ β ν i j 2) N).hom ≫
        (serreGradedInductionIso P Λ β ν ha N).hom := by
  dsimp only [serreGradedInductionNatIso, serreGradedInductionIso]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.rightUnitor_inv_app,
    idempotentGradedInductionNatIso_hom_app, Category.assoc, Category.id_comp]
  -- Only evaluation of the normalized functors and proof-irrelevant idempotence witnesses remain.
  rfl

variable (P Λ β ν) in
/-- The inverse component applies the inverse splitting, then compares the direct-sum families. -/
@[simp]
theorem serreGradedInductionNatIso_inv_app :
    (serreGradedInductionNatIso P Λ β ν ha).inv.app N =
      (serreGradedInductionIso P Λ β ν ha N).inv ≫
        (directSumFunctorFinTwoObjIso (gradedSerreInductionFunctor P Λ β ν i j 0)
          (gradedSerreInductionFunctor P Λ β ν i j 2) N).inv := by
  dsimp only [serreGradedInductionNatIso, serreGradedInductionIso]
  simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app,
    idempotentGradedInductionNatIso_inv_app, Category.assoc]
  -- Identity compositions compute in GradedModuleCat (id_comp is unused by simp here).
  -- The remaining equality evaluates normalized functors and proof-irrelevant witnesses.
  rfl

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
