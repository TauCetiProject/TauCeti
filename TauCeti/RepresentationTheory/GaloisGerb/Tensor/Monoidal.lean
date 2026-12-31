/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.EquivariantModuleCat.Monoidal
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Associator
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Map
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Unitor

/-!
# The monoidal category of gerb representations

For gerb representations of `S` with weights in `X` and carriers in the universe of
the field `K`, `instMonoidalCategoryStruct` and `instMonoidalCategory` give the diagonal
tensor product with sum grading and unit `K` in weight zero. The identity comparisons
in `inducingFunctorData` make `forgetToEquivariant S ρ` monoidal
(`instForgetToEquivariantMonoidal`). Its composite with the forgetful functor to
`K`-spaces has the canonical tensor comparison and the identity unit comparison.
The lemmas `tensor_ext` and `tensor_ext_threefold` reduce equality of morphisms from
binary and left-associated triple tensor products to equality on pure tensors.
The morphism `tensorLift` extends an equivariant bilinear map that sends weights
`p` and `q` to weight `p + q`. Its value on pure tensors
determines it uniquely by `tensorLift_unique`.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.
* Mathlib's `CategoryTheory.Monoidal.induced`.
-/

public section

noncomputable section

open CategoryTheory TauCeti SemilinearTensor Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalCategory TensorProduct

namespace GroupExtension.GerbRep

universe f k x e

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}

/-- The diagonal tensor, its action on maps, and its graded structural isomorphisms. -/
instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (GerbRep.{f, k, x, e, k} S ρ) where
  tensorObj := tensorProduct
  tensorHom := tensorMap
  whiskerLeft V _ _ g := tensorMap (𝟙 V) g
  whiskerRight f W := tensorMap f (𝟙 W)
  tensorUnit := tensorUnit S ρ
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

variable {V V' W W' : GerbRep.{f, k, x, e, k} S ρ}

-- Keep the objects in monoidal notation so that the structural maps still match.
theorem tensorObj_def (V W : GerbRep.{f, k, x, e, k} S ρ) :
    V ⊗ W = V.tensorProduct W := (rfl)

theorem tensorUnit_def : 𝟙_ (GerbRep.{f, k, x, e, k} S ρ) = tensorUnit S ρ := (rfl)

theorem tensorHom_def (f : V ⟶ V') (g : W ⟶ W') :
    f ⊗ₘ g = tensorMap f g := (rfl)

theorem whiskerLeft_def (V : GerbRep.{f, k, x, e, k} S ρ) (g : W ⟶ W') :
    V ◁ g = tensorMap (𝟙 V) g := (rfl)

theorem whiskerRight_def (f : V ⟶ V') (W : GerbRep.{f, k, x, e, k} S ρ) :
    f ▷ W = tensorMap f (𝟙 W) := (rfl)

-- Use the graded pure tensor formulas before simplification projects the maps.
@[simp↓]
theorem tensorHom_tmul (f : V ⟶ V') (g : W ⟶ W') (v : V.toEquivariant) (w : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (f ⊗ₘ g).hom.hom (tmul K v w) = tmul K (f.hom.hom v) (g.hom.hom w) :=
  tensorMap_tmul f g v w

@[simp↓]
theorem whiskerLeft_tmul (V : GerbRep.{f, k, x, e, k} S ρ) (g : W ⟶ W')
    (v : V.toEquivariant) (w : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (V ◁ g).hom.hom (tmul K v w) = tmul K v (g.hom.hom w) :=
  tensorMap_tmul (𝟙 V) g v w

@[simp↓]
theorem whiskerRight_tmul (f : V ⟶ V') (W : GerbRep.{f, k, x, e, k} S ρ)
    (v : V.toEquivariant) (w : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (f ▷ W).hom.hom (tmul K v w) = tmul K (f.hom.hom v) w :=
  tensorMap_tmul f (𝟙 W) v w

/-- Morphisms of gerb representations out of a tensor product agree if they agree
on pure tensors. -/
theorem tensor_ext {U : GerbRep.{f, k, x, e, k} S ρ} {f g : V ⊗ W ⟶ U}
    (h : letI := MulSemiringAction.compHom K S.rightHom
         ∀ (v : V.toEquivariant) (w : W.toEquivariant),
           f.hom.hom (tmul K v w) = g.hom.hom (tmul K v w)) : f = g := by
  let := MulSemiringAction.compHom K S.rightHom
  exact hom_ext (EquivariantModuleCat.tensor_ext
    (X := V.toEquivariant) (Y := W.toEquivariant) h)

/-- Morphisms of gerb representations out of a left-associated triple tensor product
are determined by their values on pure tensors. -/
theorem tensor_ext_threefold {U T : GerbRep.{f, k, x, e, k} S ρ}
    {f g : (U ⊗ V) ⊗ W ⟶ T}
    (h : letI := MulSemiringAction.compHom K S.rightHom
         ∀ (u : U.toEquivariant) (v : V.toEquivariant) (w : W.toEquivariant),
           f.hom.hom (tmul K (tmul K u v) w) = g.hom.hom (tmul K (tmul K u v) w)) :
    f = g := by
  let := MulSemiringAction.compHom K S.rightHom
  exact hom_ext (EquivariantModuleCat.tensor_ext_threefold
    (X := U.toEquivariant) (Y := V.toEquivariant) (Z := W.toEquivariant) h)

section TensorLift

variable {U : GerbRep.{f, k, x, e, k} S ρ}
    (b : letI := MulSemiringAction.compHom K S.rightHom
         V.toEquivariant →ₗ[K] W.toEquivariant →ₗ[K] U.toEquivariant)
    (he : letI := MulSemiringAction.compHom K S.rightHom
          ∀ (g : E) (v : V.toEquivariant) (w : W.toEquivariant), b (g • v) (g • w) = g • b v w)
    (hw : letI := MulSemiringAction.compHom K S.rightHom
          ∀ {p q : X} {v : V.toEquivariant} {w : W.toEquivariant},
            v ∈ V.grading.piece p → w ∈ W.grading.piece q → b v w ∈ U.grading.piece (p + q))

/-- Lift an equivariant bilinear map sending weights `p` and `q` to weight `p + q`. -/
def tensorLift : V ⊗ W ⟶ U := by
  letI := MulSemiringAction.compHom K S.rightHom
  let l := EquivariantModuleCat.tensorLift (X := V.toEquivariant) (Y := W.toEquivariant)
    (Z := U.toEquivariant) b he
  refine ⟨l, ?_⟩
  intro n z hz
  let P := (U.grading.piece n).comap l.hom
  refine V.tensorProduct_induction_on W (motive := fun t ↦ t ∈ P) hz ?_ P.zero_mem
    fun _ _ ↦ P.add_mem
  rintro p q rfl v hv w hy
  have h := hw hv hy
  rw [← EquivariantModuleCat.tensorLift_tmul (X := V.toEquivariant)
    (Y := W.toEquivariant) (Z := U.toEquivariant) b he v w] at h
  exact h

/-- The induced morphism evaluates the bilinear map on pure tensors of any weights. -/
@[simp] theorem tensorLift_tmul (v : V.toEquivariant) (w : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (tensorLift b he hw).hom.hom (tmul K v w) = b v w := by
  let := MulSemiringAction.compHom K S.rightHom
  exact EquivariantModuleCat.tensorLift_tmul (X := V.toEquivariant) (Y := W.toEquivariant)
    (Z := U.toEquivariant) b he v w

/-- The pure-tensor formula determines the graded lift. -/
theorem tensorLift_unique (f : V ⊗ W ⟶ U)
    (h : letI := MulSemiringAction.compHom K S.rightHom
         ∀ (v : V.toEquivariant) (w : W.toEquivariant), f.hom.hom (tmul K v w) = b v w) :
    f = tensorLift b he hw := by
  let := MulSemiringAction.compHom K S.rightHom
  exact tensor_ext fun v w ↦ (h v w).trans (tensorLift_tmul b he hw v w).symm

end TensorLift

variable (U V W : GerbRep.{f, k, x, e, k} S ρ)

theorem associator_def : α_ U V W = associator U V W := (rfl)

theorem leftUnitor_def : λ_ V = leftUnitor V := (rfl)

theorem rightUnitor_def : ρ_ V = rightUnitor V := (rfl)

@[simp↓]
theorem monoidal_associator_hom_tmul (u : U.toEquivariant) (v : V.toEquivariant)
    (w : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (α_ U V W).hom.hom.hom (tmul K (tmul K u v) w) = tmul K u (tmul K v w) :=
  associator_hom_tmul U V W u v w

@[simp↓]
theorem monoidal_associator_inv_tmul (u : U.toEquivariant) (v : V.toEquivariant)
    (w : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (α_ U V W).inv.hom.hom (tmul K u (tmul K v w)) = tmul K (tmul K u v) w :=
  associator_inv_tmul U V W u v w

@[simp↓]
theorem monoidal_leftUnitor_hom_tmul (a : K) (v : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (λ_ V).hom.hom.hom (tmul K a v) = a • v :=
  leftUnitor_hom_tmul V a v

@[simp↓]
theorem monoidal_rightUnitor_hom_tmul (a : K) (v : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (ρ_ V).hom.hom.hom (tmul K v a) = a • v :=
  rightUnitor_hom_tmul V a v

@[simp↓]
theorem monoidal_leftUnitor_inv_apply (v : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (λ_ V).inv.hom.hom v = tmul K (1 : K) v :=
  leftUnitor_inv_apply V v

@[simp↓]
theorem monoidal_rightUnitor_inv_apply (v : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (ρ_ V).inv.hom.hom v = tmul K v (1 : K) :=
  rightUnitor_inv_apply V v

variable (S ρ)

/-- Forgetting weights preserves the diagonal tensor and the unit with identity comparisons. -/
def inducingFunctorData :
    Monoidal.InducingFunctorData (forgetToEquivariant.{f, k, x, e, k} S ρ) := by
  letI := MulSemiringAction.compHom K S.rightHom
  -- Forgetting the grading identifies the two tensor objects definitionally.
  -- Cancel the comparisons on the equivariant objects before comparing linear maps.
  have cancel {M N : EquivariantModuleCat.{k} K E} (h : M ⟶ N) :
      h = (Iso.refl M).inv ≫ h ≫ (Iso.refl N).hom := by
    simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
  refine {
    μIso := fun _ _ ↦ Iso.refl _
    εIso := Iso.refl _
    whiskerLeft_eq := fun V {_ _} g ↦ by
      refine Eq.trans ?_ (cancel (V.toEquivariant ◁ g.hom))
      exact EquivariantModuleCat.hom_ext <| (tensorMap_hom_hom (𝟙 V) g).trans
        (EquivariantModuleCat.whiskerLeft_hom V.toEquivariant g.hom).symm
    whiskerRight_eq := fun f W ↦ by
      refine Eq.trans ?_ (cancel (f.hom ▷ W.toEquivariant))
      exact EquivariantModuleCat.hom_ext <| (tensorMap_hom_hom f (𝟙 W)).trans
        (EquivariantModuleCat.whiskerRight_hom f.hom W.toEquivariant).symm
    tensorHom_eq := fun f g ↦ by
      refine Eq.trans ?_ (cancel (f.hom ⊗ₘ g.hom))
      exact EquivariantModuleCat.hom_ext <| (tensorMap_hom_hom f g).trans
        (EquivariantModuleCat.tensorHom_hom f.hom g.hom).symm
    associator_eq := ?_, leftUnitor_eq := ?_, rightUnitor_eq := ?_ }
  · intro U V W
    -- Keep the grouping of the comparisons in `InducingFunctorData.associator_eq`.
    let a := (α_ U.toEquivariant V.toEquivariant W.toEquivariant).hom
    have ha : a = (𝟙 _ ≫ (𝟙 (U.toEquivariant ⊗ V.toEquivariant : GerbModule S) ⊗ₘ
        𝟙 W.toEquivariant)) ≫ a ≫ (𝟙 U.toEquivariant ⊗ₘ
        𝟙 (V.toEquivariant ⊗ W.toEquivariant : GerbModule S)) ≫ 𝟙 _ := by simp
    refine Eq.trans ?_ ha
    refine EquivariantModuleCat.tensor_ext_threefold (X := U.toEquivariant)
      (Y := V.toEquivariant) (Z := W.toEquivariant) fun u v w ↦ ?_
    exact (associator_hom_tmul U V W u v w).trans
      (EquivariantModuleCat.associator_hom_tmul
        U.toEquivariant V.toEquivariant W.toEquivariant u v w).symm
  · intro V
    let l := (λ_ V.toEquivariant).hom
    have hl : l = (𝟙 _ ≫ (𝟙 (𝟙_ (GerbModule S)) ⊗ₘ 𝟙 V.toEquivariant)) ≫ l := by simp
    refine Eq.trans ?_ hl
    refine EquivariantModuleCat.tensor_ext (X := 𝟙_ (GerbModule S))
      (Y := V.toEquivariant) fun a v ↦ ?_
    exact (leftUnitor_hom_tmul V a v).trans
      (EquivariantModuleCat.leftUnitor_hom_tmul V.toEquivariant a v).symm
  · intro V
    let r := (ρ_ V.toEquivariant).hom
    have hr : r = (𝟙 _ ≫ (𝟙 V.toEquivariant ⊗ₘ 𝟙 (𝟙_ (GerbModule S)))) ≫ r := by simp
    refine Eq.trans ?_ hr
    refine EquivariantModuleCat.tensor_ext (X := V.toEquivariant)
      (Y := 𝟙_ (GerbModule S)) fun v a ↦ ?_
    exact (rightUnitor_hom_tmul V a v).trans
      (EquivariantModuleCat.rightUnitor_hom_tmul V.toEquivariant v a).symm

/-- Gerb representations of `S` with weights in `X` and carriers in the universe of `K`
form a monoidal category under the diagonal tensor product with sum grading.
The unit is `tensorUnit S ρ`, with underlying space `K` in weight zero. -/
instance instMonoidalCategory :
    MonoidalCategory (GerbRep.{f, k, x, e, k} S ρ) :=
  Monoidal.induced _ (inducingFunctorData S ρ)

/-- Forgetting the grading is monoidal. -/
instance instForgetToEquivariantMonoidal :
    (forgetToEquivariant.{f, k, x, e, k} S ρ).Monoidal :=
  Monoidal.fromInducedMonoidal _ (inducingFunctorData S ρ)

@[simp] theorem forgetToEquivariant_ε :
    ε (forgetToEquivariant.{f, k, x, e, k} S ρ) = 𝟙 (𝟙_ (GerbModule S)) := (rfl)

@[simp] theorem forgetToEquivariant_η :
    η (forgetToEquivariant.{f, k, x, e, k} S ρ) = 𝟙 (𝟙_ (GerbModule S)) := (rfl)

-- Apply the four composite formulas before the general composition rules for
-- monoidal functors expand the identity comparison on the bundled graded objects.
-- The image of the graded unit or tensor is definitionally the corresponding
-- equivariant object. State the cancellations there and use the forgetful functor's
-- identity law before passing to the underlying linear maps.
@[simp↓]
theorem forgetToEquivariant_comp_forget_ε :
    letI := MulSemiringAction.compHom K S.rightHom
    ε (forgetToEquivariant.{f, k, x, e, k} S ρ ⋙ EquivariantModuleCat.forget K E) =
      𝟙 (ModuleCat.of K K) := by
  let := MulSemiringAction.compHom K S.rightHom
  simp only [comp_ε, forgetToEquivariant_ε]
  let G := EquivariantModuleCat.forget.{k} K E
  have h : ε G ≫ G.map (𝟙 (𝟙_ _)) = ε G := by
    rw [G.map_id, Category.comp_id]
  exact h.trans (EquivariantModuleCat.forget_ε K E)

@[simp↓]
theorem forgetToEquivariant_comp_forget_η :
    letI := MulSemiringAction.compHom K S.rightHom
    η (forgetToEquivariant.{f, k, x, e, k} S ρ ⋙ EquivariantModuleCat.forget K E) =
      𝟙 (ModuleCat.of K K) := by
  let := MulSemiringAction.compHom K S.rightHom
  simp only [comp_η, forgetToEquivariant_η]
  let G := EquivariantModuleCat.forget.{k} K E
  have h : G.map (𝟙 (𝟙_ _)) ≫ η G = η G := by
    rw [G.map_id, Category.id_comp]
  exact h.trans (EquivariantModuleCat.forget_η K E)

variable {S ρ}

@[simp] theorem forgetToEquivariant_μ :
    μ (forgetToEquivariant S ρ) V W = 𝟙 (V.toEquivariant ⊗ W.toEquivariant) := (rfl)

@[simp] theorem forgetToEquivariant_δ :
    δ (forgetToEquivariant S ρ) V W = 𝟙 (V.toEquivariant ⊗ W.toEquivariant) := (rfl)

@[simp↓]
theorem forgetToEquivariant_comp_forget_μ_tmul (v : V.toEquivariant)
    (w : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (μ (forgetToEquivariant S ρ ⋙ EquivariantModuleCat.forget K E) V W).hom (v ⊗ₜ[K] w) =
      tmul K v w := by
  let := MulSemiringAction.compHom K S.rightHom
  simp only [comp_μ, forgetToEquivariant_μ]
  let G := EquivariantModuleCat.forget.{k} K E
  have h : μ G V.toEquivariant W.toEquivariant ≫ G.map (𝟙 (V.toEquivariant ⊗ W.toEquivariant)) =
      μ G V.toEquivariant W.toEquivariant := by
    rw [G.map_id, Category.comp_id]
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) _).trans
    (EquivariantModuleCat.forget_μ_tmul V.toEquivariant W.toEquivariant v w)

@[simp↓]
theorem forgetToEquivariant_comp_forget_δ_tmul (v : V.toEquivariant)
    (w : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (δ (forgetToEquivariant S ρ ⋙ EquivariantModuleCat.forget K E) V W).hom (tmul K v w) =
      v ⊗ₜ[K] w := by
  let := MulSemiringAction.compHom K S.rightHom
  simp only [comp_δ, forgetToEquivariant_δ]
  let G := EquivariantModuleCat.forget.{k} K E
  have h : G.map (𝟙 (V.toEquivariant ⊗ W.toEquivariant)) ≫ δ G V.toEquivariant W.toEquivariant =
      δ G V.toEquivariant W.toEquivariant := by
    rw [G.map_id, Category.id_comp]
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) _).trans
    (EquivariantModuleCat.forget_δ_tmul V.toEquivariant W.toEquivariant v w)

end GroupExtension.GerbRep
