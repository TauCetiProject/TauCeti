/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Shift
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Basic
public import TauCeti.CategoryTheory.Bicategory.Linear.LinCat
public import TauCeti.CategoryTheory.GrothendieckGroup.Split
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Ambient
public import TauCeti.CategoryTheory.Preadditive.Mat
public import TauCeti.RepresentationTheory.TwoKacMoody.Family

/-!
# Chevalley operators on split Grothendieck groups

For a family of linear categories indexed by weights, the raising and lowering functors
act on the direct sum of the split Grothendieck groups. Each inversion relation gives
a commutator identity on this group. In particular, the same-colour relations give
integral sl₂ triples, allowing the zero action. No exactness or local nilpotence is needed.

## References

* J. Chuang and R. Rouquier, *Derived equivalences for symmetric groups and sl₂-categorification*,
  Corollary 5.28.
* R. Rouquier, *2-Kac–Moody algebras*, §4.1.3 and Definition 5.1.
-/

public section

noncomputable section

universe w v u s

namespace TauCeti.TwoKacMoody.Family

open CategoryTheory Limits

variable {I X : Type*} [AddCommGroup X] {A : SymmetrizableDatum I} {D : KacMoodyRootDatum A X}
  {k : Type w} [Semiring k] (G : Family D (LinCat.{w, v, u} k))

/-- Evaluating the inversion matrix on an object gives the signed commutation
relation on its class, including at weights with negative pairing. -/
theorem splitK0_of_ef_sub_fe (i : I) {x y z : X} (h : x + D.root i = y)
    (h' : y + D.root i = z) [IsIso (G.rho i h h')]
    [EssentiallySmall.{s} (G.obj y).carrier] [HasBinaryBiproducts (G.obj y).carrier]
    (M : G.obj y) :
    SplitK0.of ((G.E i h).toFunctor.obj ((G.F i h).toFunctor.obj M)) -
      SplitK0.of ((G.F i h').toFunctor.obj ((G.E i h').toFunctor.obj M)) =
        D.coroot i y • SplitK0.of M := by
  let ev := LinCat.homToFunctor (G.obj y) (G.obj y) ⋙ (evaluation _ _).obj M
  let ι := Mat_.embedding (G.obj y).carrier
  have : PreservesBinaryBiproducts ι := preservesBinaryBiproducts_of_preservesBiproducts ι
  let L := ev ⋙ ι
  let v := SplitK0.ofInvariant (G.obj y).carrier
  have e := sum_eq_of_iso_biproduct ι.obj (fun X Y ↦ ⟨ι.mapBiprod X Y⟩) v.obj v.map_biprod
    (fun _ _ e ↦ v.map_iso (ι.preimageIso e))
    (ev.obj ∘ (G.rhoSource i h).X) (ev.obj ∘ (G.rhoTarget i h').X)
    ((L.liftToBiproductsObjIso _).symm ≪≫ L.liftToBiproducts.mapIso (asIso (G.rho i h h')) ≪≫
      L.liftToBiproductsObjIso _)
  simp only [v, SplitK0.ofInvariant_obj, Function.comp_apply, rhoSource, rhoTarget,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.card_unit, one_smul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ev, Functor.comp_obj, LinCat.homToFunctor_obj,
    evaluation_obj_obj, LinCat.comp_toFunctor, LinCat.id_toFunctor, Functor.id_obj] at e
  rw [← (D.coroot i y).toNat_sub_toNat_neg, sub_smul, natCast_zsmul, natCast_zsmul,
    sub_eq_sub_iff_add_eq_add]
  exact e.trans (add_comm _ _)

variable [∀ x, EssentiallySmall.{s} (G.obj x).carrier] [∀ x, HasBinaryBiproducts (G.obj x).carrier]

/-- The split Grothendieck group with finite support in the weight group. -/
abbrev TotalSplitK0 := DirectSum X (fun x ↦ SplitK0.{s} (G.obj x).carrier)

/-- The simple coroot acting diagonally by its pairing with the weight. -/
def splitK0H (i : I) : Module.End ℤ G.TotalSplitK0 :=
  DirectSum.lmap fun x ↦ D.coroot i x • LinearMap.id

@[simp]
theorem splitK0H_apply (i : I) (m : G.TotalSplitK0) (x : X) :
    G.splitK0H i m x = D.coroot i x • m x := by
  simp [splitK0H]

variable [DecidableEq X]

/-- Raising by a simple root on the split Grothendieck group. -/
def splitK0E (i : I) : Module.End ℤ G.TotalSplitK0 :=
  DirectSum.shiftLinearMap (D.root i) fun _ ↦
    (SplitK0.map (G.E i rfl).toFunctor).toIntLinearMap

/-- Lowering by a simple root on the split Grothendieck group. -/
def splitK0F (i : I) : Module.End ℤ G.TotalSplitK0 :=
  DirectSum.shiftLinearMap (-D.root i) fun y ↦
    (SplitK0.map (G.F i (neg_add_cancel_right y _)).toFunctor).toIntLinearMap

/-- The component of the raising operator at an explicitly identified target weight. -/
theorem splitK0E_apply_of_eq (i : I) {x y : X} (h : x + D.root i = y) (m : G.TotalSplitK0) :
    G.splitK0E i m y = SplitK0.map (G.E i h).toFunctor (m x) := by
  subst y
  simp [splitK0E]

@[simp]
theorem splitK0E_apply_add (i : I) (m : G.TotalSplitK0) (x : X) :
    G.splitK0E i m (x + D.root i) = SplitK0.map (G.E i rfl).toFunctor (m x) :=
  G.splitK0E_apply_of_eq i rfl m

/-- The component of the lowering operator with an explicitly identified source weight. -/
theorem splitK0F_apply_of_eq (i : I) {x y : X} (h : x + D.root i = y) (m : G.TotalSplitK0) :
    G.splitK0F i m x = SplitK0.map (G.F i h).toFunctor (m y) := by
  obtain rfl := ((eq_sub_iff_add_eq.mpr h).trans (sub_eq_add_neg _ _)).symm
  simp [splitK0F]

@[simp]
theorem splitK0F_apply (i : I) (m : G.TotalSplitK0) (x : X) :
    G.splitK0F i m x = SplitK0.map (G.F i rfl).toFunctor (m (x + D.root i)) :=
  G.splitK0F_apply_of_eq i rfl m

@[simp]
theorem splitK0E_lof (i : I) (x : X) (m : SplitK0 (G.obj x).carrier) :
    G.splitK0E i (DirectSum.lof ℤ X _ x m) =
      DirectSum.lof ℤ X _ (x + D.root i) (SplitK0.map (G.E i rfl).toFunctor m) := by
  simp [splitK0E]

/-- Lowering with an explicitly identified target weight. -/
theorem splitK0F_lof_of_eq (i : I) {x y : X} (h : x + D.root i = y)
    (m : SplitK0 (G.obj y).carrier) :
    G.splitK0F i (DirectSum.lof ℤ X _ y m) =
      DirectSum.lof ℤ X _ x (SplitK0.map (G.F i h).toFunctor m) := by
  obtain rfl := ((eq_sub_iff_add_eq.mpr h).trans (sub_eq_add_neg _ _)).symm
  simp [splitK0F]

@[simp]
theorem splitK0F_lof (i : I) (y : X) (m : SplitK0 (G.obj y).carrier) :
    G.splitK0F i (DirectSum.lof ℤ X _ y m) =
      DirectSum.lof ℤ X _ (y - D.root i)
        (SplitK0.map (G.F i (sub_add_cancel y _)).toFunctor m) := by
  exact G.splitK0F_lof_of_eq i (sub_add_cancel y _) m

@[simp]
theorem splitK0H_lof (i : I) (x : X) (m : SplitK0 (G.obj x).carrier) :
    G.splitK0H i (DirectSum.lof ℤ X _ x m) = D.coroot i x • DirectSum.lof ℤ X _ x m := by
  simp [splitK0H]

omit [DecidableEq X] in
/-- The coroot operators commute. -/
@[simp]
theorem lie_splitK0H_splitK0H (i j : I) : ⁅G.splitK0H i, G.splitK0H j⁆ = 0 := by
  classical
  rw [Ring.lie_def, sub_eq_zero]
  ext x m : 2
  simp [smul_comm (D.coroot i x) (D.coroot j x)]

/-- The weight of the raising operator is the corresponding simple root. -/
@[simp]
theorem lie_splitK0H_splitK0E (i j : I) :
    ⁅G.splitK0H i, G.splitK0E j⁆ = A.cartan i j • G.splitK0E j := by
  rw [Ring.lie_def]
  ext x m : 2
  simp [add_smul]

/-- The weight of the lowering operator is the negative simple root. -/
@[simp]
theorem lie_splitK0H_splitK0F (i j : I) :
    ⁅G.splitK0H i, G.splitK0F j⁆ = -A.cartan i j • G.splitK0F j := by
  rw [Ring.lie_def]
  ext x m : 2
  simp [sub_smul]

/-- Raising with an explicitly identified target weight. -/
theorem splitK0E_lof_of_eq (i : I) {x y : X} (h : x + D.root i = y)
    (m : SplitK0 (G.obj x).carrier) :
    G.splitK0E i (DirectSum.lof ℤ X _ x m) =
      DirectSum.lof ℤ X _ y (SplitK0.map (G.E i h).toFunctor m) := by
  subst y
  rw [splitK0E_lof]

/-- Inverting the sideways crossing gives commutation of raising and lowering.
The usual application is to different colours. -/
theorem lie_splitK0E_splitK0F_eq_zero (i j : I)
    (hσ : ∀ {x x' y y' : X} (hi : x + D.root i = y) (hj : x + D.root j = x')
      (hj' : y + D.root j = y') (hi' : x' + D.root i = y'),
      IsIso (G.sideways hi hj hj' hi')) :
    ⁅G.splitK0E j, G.splitK0F i⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero]
  ext y m : 2
  have hi := sub_add_cancel y (D.root i)
  have hi' : y - D.root i + D.root j + D.root i = y + D.root j := by abel
  have := hσ hi rfl rfl hi'
  have e := (LinCat.homToFunctor _ _).mapIso
    (asIso (G.sideways hi rfl rfl hi'))
  simp only [LinCat.homToFunctor_obj, LinCat.comp_toFunctor] at e
  simp only [LinearMap.comp_apply, mul_apply_eq_comp]
  rw [splitK0F_lof, splitK0E_lof, splitK0E_lof, splitK0F_lof_of_eq G i hi']
  simp only [← AddMonoidHom.comp_apply, ← SplitK0.map_comp]
  exact congrArg (DirectSum.lof ℤ X _ _) (DFunLike.congr_fun
    (SplitK0.map_congr (fun M ↦ ⟨e.app M⟩)) m)

/-- If ρ is invertible at every weight for colour `i`, the commutator of the raising and
lowering operators for `i` is the coroot operator. -/
theorem lie_splitK0E_splitK0F (i : I)
    (hρ : ∀ {x y z : X} (h : x + D.root i = y) (h' : y + D.root i = z),
      IsIso (G.rho i h h')) :
    ⁅G.splitK0E i, G.splitK0F i⁆ = G.splitK0H i := by
  rw [Ring.lie_def]
  apply DirectSum.linearMap_ext
  intro y
  apply LinearMap.toAddMonoidHom_injective
  apply SplitK0.hom_ext
  intro M
  have h := sub_add_cancel y (D.root i)
  have := hρ h rfl
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, LinearMap.sub_apply,
    mul_apply_eq_comp, splitK0H_lof]
  rw [splitK0F_lof, splitK0E_lof_of_eq G i h, splitK0E_lof, splitK0F_lof_of_eq G i rfl,
    ← map_sub, ← map_zsmul]
  simp only [SplitK0.map_of, G.splitK0_of_ef_sub_fe i h rfl]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- If ρ is invertible at every weight for colour `i`, the operators for `i` form an
integral sl₂ triple on split K₀, possibly zero. -/
theorem isSl2TripleOrZero_splitK0 (i : I)
    (hρ : ∀ {x y z : X} (h : x + D.root i = y) (h' : y + D.root i = z),
      IsIso (G.rho i h h')) :
    IsSl2TripleOrZero (G.splitK0H i) (G.splitK0E i) (G.splitK0F i) where
  lie_e_f := G.lie_splitK0E_splitK0F i hρ
  lie_h_e_nsmul := by rw [lie_splitK0H_splitK0E, A.cartan_apply_self]; simp
  lie_h_f_nsmul := by rw [lie_splitK0H_splitK0F, A.cartan_apply_self]; simp

end TauCeti.TwoKacMoody.Family
