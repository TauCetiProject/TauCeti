/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import TauCeti.RepresentationTheory.Continuous.TopRep.Coinduced
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Evaluation
import TauCeti.AlgebraicTopology.AlexanderSpanier.Homotopy
import TauCeti.Topology.Algebra.Group.Quotient.Section

/-!
# Shapiro's lemma for continuous coinduction on locally compact groups

Let `φ : J →ₜ* H` be a continuous homomorphism into a locally compact topological group `H`, and
let `X` be a topological `J`-representation over a topological ring `k`. Suppose `φ` admits a
continuous `J`-equivariant map `w : C(H, J)` satisfying `w (φ j * h) = j * w h`
(which automatically forces `J` to be locally compact); for any subgroup `J ≤ H`
whose quotient `H → H ⧸ J` has a continuous section `s : H ⧸ J → H`, such a `w` (normalized to
`w 1 = 1`) is supplied by `Subgroup.exists_continuous_rightCosetFactorization_of_section`.

The compatible pair `(φ, TopRep.coindEvalOne φ X)` induces the Shapiro cochain map

```text
ContinuousCohomology.cochainsResMap φ (TopRep.coindEvalOne φ X) :
  TopRep.homogeneousCochains (TopRep.coind φ X) ⟶ TopRep.homogeneousCochains X,
```

sending an invariant cochain `F` to `(j₀, …, jₙ) ↦ (F (φ j₀) ⋯ (φ jₙ)).val 1`.
Using `w`, we construct a continuous cochain map
`TauCeti.ContinuousCohomology.coindShapiroInvCochainMap` in the opposite direction by

```text
((ψ G) h₀ ⋯ hₙ).val x = G (w (x * h₀)) ⋯ (w (x * hₙ)),
```

whose composite with the forward Shapiro cochain map is strictly the identity on
`TopRep.homogeneousCochains X` when `w 1 = 1`. In the other direction, using the `J`-invariant
shift `τ(x, h) = x⁻¹ * φ (w (x * h))`, the Alexander–Spanier prism homotopy
(`TauCeti.AlexanderSpanier.prism`) contracts the identity of
`TopRep.homogeneousCochains (TopRep.coind φ X)` onto `Φ ≫ ψ`, yielding a homotopy equivalence of
cochain complexes (`TauCeti.ContinuousCohomology.coindShapiroHomotopyEquivOfEquivariantMap`).

Consequently, the Shapiro map `ContinuousCohomology.resMap φ (TopRep.coindEvalOne φ X) n` on
continuous cohomology is an isomorphism of topological `k`-modules in every degree `n`
(`TauCeti.ContinuousCohomology.isIso_map_coindEvalOne` for a subgroup `J ≤ H`, packaged as
`TauCeti.ContinuousCohomology.coindShapiroIso`). The same holds along an embedding `φ` onto the
kernel of a continuous homomorphism `p : H → Q` with a continuous section, not necessarily a
homomorphism (`TauCeti.ContinuousCohomology.isIso_map_coindEvalOne_of_range_eq_ker`); for instance
`SL_n(R) → GL_n(R)` with the determinant. No termwise isomorphism of cochain complexes is
needed (and none holds in general, e.g. for `J = ⊥` on a finite group of order `≥ 2`).

The constructions and most proofs are adapted from the closed Tau Ceti PR #50128 by chrisflav.

## References

* A. Borel and N. Wallach, *Continuous cohomology, discrete subgroups, and representations of
  reductive groups*, 2nd ed., Math. Surveys Monogr. 67, American Mathematical Society, 2000,
  Chapter IX, Proposition 2.3.
* P. Fust, *Continuous group cohomology and Ext-groups*, Münster J. Math. 15 (2022), 279–304,
  Lemma 2.1 and the continuous coinduction convention on p. 281.
-/

public section

open CategoryTheory TopRep

namespace TauCeti.ContinuousCohomology

/-! ### Coinduced Shapiro cochain equivalence from an equivariant map -/

section CoindShapiro

universe u v w

section ExtAndTau

private theorem resolutionX_coind_ext {k : Type u} {J H : Type v}
    [Ring k] [TopologicalSpace k]
    [Group J] [TopologicalSpace J]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {φ : J →ₜ* H} {X : TopRep.{max v w} k J} {n : ℕ}
    {F₁ F₂ : (resolutionX (TopRep.coind φ X) n).V}
    (h : ∀ a x,
      (resolutionEval (TopRep.coind φ X) n F₁ a).val x =
      (resolutionEval (TopRep.coind φ X) n F₂ a).val x) :
    F₁ = F₂ :=
  resolutionEval_injective (TopRep.coind φ X) n <| funext fun a ↦
    Subtype.ext <| ContinuousMap.ext fun x ↦ h a x

private theorem coind_cochain_ext {k : Type u} {J H : Type v}
    [Ring k] [TopologicalSpace k]
    [Group J] [TopologicalSpace J]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {φ : J →ₜ* H} {X : TopRep.{max v w} k J} {n : ℕ}
    {F₁ F₂ : (homogeneousCochains (TopRep.coind φ X)).X n}
    (h : ∀ a x,
      (resolutionEval (TopRep.coind φ X) (n + 1) F₁.val a).val x =
      (resolutionEval (TopRep.coind φ X) (n + 1) F₂.val a).val x) :
    F₁ = F₂ :=
  Subtype.ext <| resolutionX_coind_ext h

/-- Additivity of a coinduced cochain, checked pointwise after evaluation. -/
private theorem coind_cochain_add_ext {k : Type u} {J H : Type v}
    [Ring k] [TopologicalSpace k]
    [Group J] [TopologicalSpace J]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {φ : J →ₜ* H} {X : TopRep.{max v w} k J} {n : ℕ}
    {F F₁ F₂ : (homogeneousCochains (TopRep.coind φ X)).X n}
    (h : ∀ a x,
      (resolutionEval (TopRep.coind φ X) (n + 1) F.val a).val x =
      (resolutionEval (TopRep.coind φ X) (n + 1) F₁.val a).val x +
        (resolutionEval (TopRep.coind φ X) (n + 1) F₂.val a).val x) :
    F = F₁ + F₂ :=
  coind_cochain_ext fun a x ↦ by
    -- The carrier `(homogeneousCochains _).X n` adds as the invariants submodule.
    change _ = (resolutionEval _ (n + 1) (F₁.val + F₂.val) a).val x
    rw [h, map_add]
    -- Addition on `coindV` is pointwise addition of the underlying `ContinuousMap`s,
    -- so `Subtype.val` followed by evaluation at `x` is additive by definition.
    rfl

/-- Homogeneity of a coinduced cochain, checked pointwise after evaluation. -/
private theorem coind_cochain_smul_ext {k : Type u} {J H : Type v}
    [Ring k] [TopologicalSpace k]
    [Group J] [TopologicalSpace J]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {φ : J →ₜ* H} {X : TopRep.{max v w} k J} {n : ℕ} {c : k}
    {F F₁ : (homogeneousCochains (TopRep.coind φ X)).X n}
    (h : ∀ a x,
      (resolutionEval (TopRep.coind φ X) (n + 1) F.val a).val x =
      c • (resolutionEval (TopRep.coind φ X) (n + 1) F₁.val a).val x) :
    F = c • F₁ :=
  coind_cochain_ext fun a x ↦ by
    -- The carrier `(homogeneousCochains _).X n` scales as the invariants submodule.
    change _ = (resolutionEval _ (n + 1) (c • F₁.val) a).val x
    rw [h, map_smul]
    -- Scalar multiplication on `coindV` is pointwise on the underlying `ContinuousMap`s,
    -- so `Subtype.val` followed by evaluation at `x` commutes with `c •` by definition.
    rfl

/-- The coboundary of a coinduced cochain, evaluated at a tuple `b` and a point `x`. -/
private theorem resolutionEval_coind_d_apply_val {k : Type u} {J H : Type v}
    [Ring k] [TopologicalSpace k]
    [Group J] [TopologicalSpace J]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : J →ₜ* H) (X : TopRep.{max v w} k J) (n : ℕ)
    (F : (homogeneousCochains (TopRep.coind φ X)).X n) (b : Fin (n + 2) → H) (x : H) :
    (resolutionEval (TopRep.coind φ X) (n + 2)
      (((homogeneousCochains (TopRep.coind φ X)).d n (n + 1)) F).val b).val x =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        (resolutionEval (TopRep.coind φ X) (n + 1) F.val (b ∘ j.succAbove)).val x := by
  rw [homogeneousCochains.d_apply, resolutionEval_d_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]

/-- The shift `τ(x, h) = x⁻¹ * φ (w (x * h))` onto which the prism homotopy contracts. -/
private def τ {J H : Type v} [Group J] [Group H] (φ : J →* H) (w : H → J) (x h : H) : H :=
  x⁻¹ * φ (w (x * h))

private theorem continuous_τ {J H : Type v} [Group J] [TopologicalSpace J] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] (φ : J →ₜ* H) (w : C(H, J)) :
    Continuous fun p : H × H ↦ τ (φ : J →* H) w p.1 p.2 :=
  continuous_fst.inv.mul
    (φ.continuous.comp (w.continuous.comp (continuous_fst.mul continuous_snd)))

private theorem τ_mul_left {J H : Type v} [Group J] [Group H] (φ : J →* H) (w : H → J)
    (hw : ∀ (j : J) (h : H), w (φ j * h) = j * w h) (j : J) (x h : H) :
    τ φ w (φ j * x) h = τ φ w x h := by
  simp [τ, mul_assoc, hw]

private theorem τ_conj {J H : Type v} [Group J] [Group H] (φ : J →* H) (w : H → J)
    (x g h : H) :
    τ φ w (x * g) (g⁻¹ * h) = g⁻¹ * τ φ w x h := by
  simp [τ, mul_assoc]

end ExtAndTau

section InvCochainMap

variable {k : Type u} {J H : Type v} [Ring k] [TopologicalSpace k]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [LocallyCompactSpace J]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (φ : J →ₜ* H) (w : C(H, J)) (hw : ∀ (j : J) (h : H), w (φ j * h) = j * w h)
  (hw1 : w 1 = 1) (X : TopRep.{max v w} k J)

private noncomputable def coindInvCurryPre (n : ℕ) :
    C(((homogeneousCochains X).X n × (Fin (n + 1) → H)) × H, X.V) where
  toFun p := resolutionEval X (n + 1) p.1.1.val fun i ↦ w (p.2 * p.1.2 i)
  continuous_toFun := by
    have hev := continuous_resolutionEval_uncurry X (n + 1)
      (fun G : (homogeneousCochains X).X n ↦ G.val) continuous_subtypeVal
    refine hev.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) ?_)
    exact continuous_pi fun i ↦ w.continuous.comp
      (continuous_snd.mul ((continuous_apply i).comp (continuous_snd.comp continuous_fst)))

private noncomputable def coindInvMapV (n : ℕ) :
    C((homogeneousCochains X).X n, (resolutionX (TopRep.coind φ X) (n + 1)).V) :=
  resolutionCurryParam (TopRep.coind φ X) (n + 1)
    { toFun p :=
        ⟨ContinuousMap.curry (coindInvCurryPre w X n) p, fun j x ↦ by
          have h1 :
              (fun i ↦ w ((φ j * x) * p.2 i)) = fun i ↦ j * w (x * p.2 i) := by
            ext i
            rw [mul_assoc, hw]
          simp only [ContinuousMap.curry_apply]
          dsimp [coindInvCurryPre]
          rw [h1]
          exact resolutionEval_mul_left_of_forall_ρ_eq p.1.property j _⟩
      continuous_toFun :=
        (ContinuousMap.curry (coindInvCurryPre w X n)).continuous.subtype_mk _ }

private theorem resolutionEval_coindInvMapV_apply_val (n : ℕ) (G : (homogeneousCochains X).X n)
    (a : Fin (n + 1) → H) (x : H) :
    (resolutionEval (TopRep.coind φ X) (n + 1) (coindInvMapV φ w hw X n G) a).val x =
      resolutionEval X (n + 1) G.val fun i ↦ w (x * a i) := by
  rw [coindInvMapV, resolutionEval_resolutionCurryParam]
  rfl -- `ContinuousMap.curry` evaluated at `x` unfolds to `coindInvCurryPre`

private noncomputable def coindShapiroInvComponent (n : ℕ) :
    (homogeneousCochains X).X n ⟶ (homogeneousCochains (TopRep.coind φ X)).X n :=
  TopModuleCat.ofHom
    { toFun G :=
        ⟨coindInvMapV φ w hw X n G, fun g ↦ resolutionX_coind_ext fun a x ↦ by
          rw [resolutionEval_ρ_apply, ContRepresentation.coind_apply_coe_apply,
            resolutionEval_coindInvMapV_apply_val, resolutionEval_coindInvMapV_apply_val]
          simp [mul_assoc]⟩
      map_add' G₁ G₂ := coind_cochain_add_ext fun a x ↦ by
        rw [resolutionEval_coindInvMapV_apply_val, resolutionEval_coindInvMapV_apply_val,
          resolutionEval_coindInvMapV_apply_val]
        simp
      map_smul' c G := coind_cochain_smul_ext fun a x ↦ by
        rw [resolutionEval_coindInvMapV_apply_val, resolutionEval_coindInvMapV_apply_val]
        simp
      cont := (coindInvMapV φ w hw X n).continuous.subtype_mk _ }

private theorem coindShapiroInvComponent_apply_val (n : ℕ)
    (G : (homogeneousCochains X).X n) :
    ((coindShapiroInvComponent φ w hw X n) G).val = coindInvMapV φ w hw X n G :=
  rfl

/-- The homotopy inverse to the Shapiro cochain map `cochainsResMap φ (TopRep.coindEvalOne φ X)`,
constructed from a continuous `J`-equivariant map `w : C(H, J)` with `w (φ j * h) = j * w h`. -/
noncomputable def coindShapiroInvCochainMap :
    homogeneousCochains X ⟶ homogeneousCochains (TopRep.coind φ X) where
  f := coindShapiroInvComponent φ w hw X
  comm' i j hij := by
    subst hij
    refine ConcreteCategory.hom_ext _ _ fun G ↦ coind_cochain_ext fun a x ↦ ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      resolutionEval_coind_d_apply_val, coindShapiroInvComponent_apply_val,
      coindShapiroInvComponent_apply_val, resolutionEval_coindInvMapV_apply_val,
      homogeneousCochains.d_apply, resolutionEval_d_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [resolutionEval_coindInvMapV_apply_val]
    simp only [Function.comp_def]

-- Not `@[simp]`: `simp` rewrites the implicit carrier `(homogeneousCochains X).X n`
-- through `CategoryTheory.Functor.mapHomologicalComplex_obj_X`.
/-- Evaluating `coindShapiroInvCochainMap` at a tuple `a` and point `x` recovers `G` at
`i ↦ w (x * a i)`. -/
theorem resolutionEval_coindShapiroInvCochainMap_apply_val (n : ℕ)
    (G : (homogeneousCochains X).X n) (a : Fin (n + 1) → H) (x : H) :
    (resolutionEval (TopRep.coind φ X) (n + 1)
      ((coindShapiroInvCochainMap φ w hw X).f n G).val a).val x =
      resolutionEval X (n + 1) G.val fun i ↦ w (x * a i) :=
  resolutionEval_coindInvMapV_apply_val φ w hw X n G a x

omit [LocallyCompactSpace J] in
/-- Evaluating the Shapiro cochain map `cochainsResMap φ (TopRep.coindEvalOne φ X)` at a tuple `j`
recovers `F` at `φ ∘ j`, evaluated at `1`. -/
theorem resolutionEval_cochainsMap_coindEvalOne_apply (n : ℕ)
    (F : (homogeneousCochains (TopRep.coind φ X)).X n) (j : Fin (n + 1) → J) :
    resolutionEval X (n + 1)
      (((_root_.ContinuousCohomology.cochainsResMap φ (TopRep.coindEvalOne φ X)).f n) F).val j =
      (resolutionEval (TopRep.coind φ X) (n + 1) F.val (φ ∘ j)).val 1 := by
  rw [cochainsResMap_f_eq]
  dsimp only [invariantsResMap]
  rw [ConcreteCategory.hom_ofHom, ContIntertwiningMap.mapInvariantsOfRes_apply,
    resolutionEval_resolutionMap, TopRep.coindEvalOne_apply, Function.comp_def]

include hw1 in
/-- The cochain map `coindShapiroInvCochainMap` is a strict right inverse to the Shapiro cochain
map `ContinuousCohomology.cochainsResMap φ (TopRep.coindEvalOne φ X)`. -/
@[reassoc (attr := simp)]
theorem coindShapiroInvCochainMap_comp_cochainsMap :
    coindShapiroInvCochainMap φ w hw X ≫
      _root_.ContinuousCohomology.cochainsResMap φ (TopRep.coindEvalOne φ X) =
        𝟙 (homogeneousCochains X) := by
  ext n : 1
  refine ConcreteCategory.hom_ext _ _ fun G ↦ Subtype.ext <|
    resolutionEval_injective X (n + 1) <| funext fun j ↦ ?_
  rw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
    resolutionEval_cochainsMap_coindEvalOne_apply,
    resolutionEval_coindShapiroInvCochainMap_apply_val,
    HomologicalComplex.id_f, CategoryTheory.id_apply]
  have hwj : (fun i ↦ w (1 * (φ ∘ j) i)) = j := by
    ext i
    simpa [one_mul, mul_one, hw1] using hw (j i) 1
  rw [hwj]

private theorem cochainsMap_comp_coindShapiroInv_apply_val (n : ℕ)
    (F : (homogeneousCochains (TopRep.coind φ X)).X n) (a : Fin (n + 1) → H) (x : H) :
    (resolutionEval (TopRep.coind φ X) (n + 1)
      (((_root_.ContinuousCohomology.cochainsResMap φ (TopRep.coindEvalOne φ X) ≫
        coindShapiroInvCochainMap φ w hw X).f n) F).val a).val x =
      (resolutionEval (TopRep.coind φ X) (n + 1) F.val
        (fun k ↦ τ (φ : J →* H) w x (a k))).val x := by
  rw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
    resolutionEval_coindShapiroInvCochainMap_apply_val,
    resolutionEval_cochainsMap_coindEvalOne_apply]
  have hinv :
      (resolutionX (TopRep.coind φ X) (n + 1)).ρ x F.val = F.val := F.property x
  have hρ := congrArg
    (fun G ↦
      (resolutionEval (TopRep.coind φ X) (n + 1) G (fun k ↦ φ (w (x * a k)))).val 1) hinv
  rw [resolutionEval_ρ_apply, ContRepresentation.coind_apply_coe_apply, one_mul] at hρ
  exact hρ.symm

end InvCochainMap

/-! #### The prism homotopy on `TopRep.coind φ X` -/

section HomotopyEquiv

variable {k : Type u} {J H : Type v} [Ring k] [TopologicalSpace k]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  (φ : J →ₜ* H) (w : C(H, J)) (hw : ∀ (j : J) (h : H), w (φ j * h) = j * w h)
  (X : TopRep.{max v w} k J)

private noncomputable def coindHomotopyCurryPre (n : ℕ) :
    C(((homogeneousCochains (TopRep.coind φ X)).X (n + 1) × (Fin (n + 1) → H)) × H, X.V) where
  toFun p :=
    TauCeti.AlexanderSpanier.prism ℤ X.V (Prod.fst : H × H → H) Prod.snd n
      (fun b ↦ (resolutionEval (TopRep.coind φ X) (n + 2) p.1.1.val b).val p.2)
      fun k ↦ (τ (φ : J →* H) w p.2 (p.1.2 k), p.1.2 k)
  continuous_toFun := by
    simp only [TauCeti.AlexanderSpanier.prism_apply]
    refine continuous_finsetSum _ fun i _ ↦ Continuous.const_smul ?_ ((-1 : ℤ) ^ (i : ℕ))
    have hev := continuous_resolutionEval_uncurry (TopRep.coind φ X) (n + 2)
      (fun F : (homogeneousCochains (TopRep.coind φ X)).X (n + 1) ↦ F.val) continuous_subtypeVal
    have hpair : Continuous fun p : ((homogeneousCochains (TopRep.coind φ X)).X (n + 1) ×
        (Fin (n + 1) → H)) × H ↦
          TauCeti.AlexanderSpanier.prismTuple (Prod.fst : H × H → H) Prod.snd i
            fun k ↦ (τ (φ : J →* H) w p.2 (p.1.2 k), p.1.2 k) := by
      refine continuous_pi fun j ↦ ?_
      simp only [TauCeti.AlexanderSpanier.prismTuple_apply]
      split_ifs
      · exact (continuous_τ φ w).comp
          (continuous_snd.prodMk ((continuous_apply _).comp (continuous_snd.comp continuous_fst)))
      · exact (continuous_apply _).comp (continuous_snd.comp continuous_fst)
    exact (continuous_subtypeVal.comp
      (hev.comp ((continuous_fst.comp continuous_fst).prodMk hpair))).eval continuous_snd

private noncomputable def coindHomotopyMapV (n : ℕ) :
    C((homogeneousCochains (TopRep.coind φ X)).X (n + 1),
      (resolutionX (TopRep.coind φ X) (n + 1)).V) :=
  resolutionCurryParam (TopRep.coind φ X) (n + 1)
    { toFun p :=
        ⟨ContinuousMap.curry (coindHomotopyCurryPre φ w X n) p, fun j x ↦ by
          simp only [ContinuousMap.curry_apply]
          dsimp [coindHomotopyCurryPre]
          simp only [TauCeti.AlexanderSpanier.prism_apply, map_sum, map_zsmul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hτ :
              (fun k ↦ (τ (φ : J →* H) w (φ j * x) (p.2 k), p.2 k)) =
                fun k ↦ (τ (φ : J →* H) w x (p.2 k), p.2 k) :=
            funext fun k ↦ Prod.ext (τ_mul_left (φ : J →* H) w hw j x (p.2 k)) rfl
          rw [hτ]
          congr 1
          exact (resolutionEval (TopRep.coind φ X) (n + 2) p.1.val _).property j x⟩
      continuous_toFun :=
        (ContinuousMap.curry (coindHomotopyCurryPre φ w X n)).continuous.subtype_mk _ }

omit [IsTopologicalGroup J] in
private theorem resolutionEval_coindHomotopyMapV_apply_val (n : ℕ)
    (F : (homogeneousCochains (TopRep.coind φ X)).X (n + 1)) (a : Fin (n + 1) → H) (x : H) :
    (resolutionEval (TopRep.coind φ X) (n + 1) (coindHomotopyMapV φ w hw X n F) a).val x =
      TauCeti.AlexanderSpanier.prism ℤ X.V (Prod.fst : H × H → H) Prod.snd n
        (fun b ↦ (resolutionEval (TopRep.coind φ X) (n + 2) F.val b).val x)
        fun k ↦ (τ (φ : J →* H) w x (a k), a k) := by
  rw [coindHomotopyMapV, resolutionEval_resolutionCurryParam]
  rfl -- `ContinuousMap.curry` evaluated at `x` unfolds to `coindHomotopyCurryPre`

private noncomputable def coindHomotopyComponent (n : ℕ) :
    (homogeneousCochains (TopRep.coind φ X)).X (n + 1) ⟶
      (homogeneousCochains (TopRep.coind φ X)).X n :=
  TopModuleCat.ofHom
    { toFun F :=
        ⟨coindHomotopyMapV φ w hw X n F, fun g ↦ resolutionX_coind_ext fun a x ↦ by
          rw [resolutionEval_ρ_apply, ContRepresentation.coind_apply_coe_apply,
            resolutionEval_coindHomotopyMapV_apply_val,
            resolutionEval_coindHomotopyMapV_apply_val]
          simp only [TauCeti.AlexanderSpanier.prism_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          have hprism :
              TauCeti.AlexanderSpanier.prismTuple (Prod.fst : H × H → H) Prod.snd i
                (fun k ↦ (τ (φ : J →* H) w (x * g) (g⁻¹ * a k), g⁻¹ * a k)) =
                fun j ↦ g⁻¹ * TauCeti.AlexanderSpanier.prismTuple (Prod.fst : H × H → H) Prod.snd i
                  (fun k ↦ (τ (φ : J →* H) w x (a k), a k)) j := by
            ext j
            simp only [TauCeti.AlexanderSpanier.prismTuple_apply]
            split_ifs
            · exact τ_conj (φ : J →* H) w x g (a _)
            · rfl
          rw [hprism, resolutionEval_mul_left_of_forall_ρ_eq F.property g⁻¹,
            ContRepresentation.coind_apply_coe_apply, mul_assoc, mul_inv_cancel, mul_one]⟩
      map_add' F₁ F₂ := coind_cochain_add_ext fun a x ↦ by
        rw [resolutionEval_coindHomotopyMapV_apply_val, resolutionEval_coindHomotopyMapV_apply_val,
          resolutionEval_coindHomotopyMapV_apply_val]
        simp [TauCeti.AlexanderSpanier.prism_apply, smul_add, Finset.sum_add_distrib]
      map_smul' c F := coind_cochain_smul_ext fun a x ↦ by
        rw [resolutionEval_coindHomotopyMapV_apply_val, resolutionEval_coindHomotopyMapV_apply_val]
        simp [TauCeti.AlexanderSpanier.prism_apply, smul_comm c, Finset.smul_sum]
      cont := (coindHomotopyMapV φ w hw X n).continuous.subtype_mk _ }

omit [IsTopologicalGroup J] in
private theorem coindHomotopyComponent_apply_val (n : ℕ)
    (F : (homogeneousCochains (TopRep.coind φ X)).X (n + 1)) :
    ((coindHomotopyComponent φ w hw X n) F).val = coindHomotopyMapV φ w hw X n F :=
  rfl

omit [IsTopologicalGroup J] [LocallyCompactSpace H] in
private theorem fun_sum_succAbove_eq_resolutionEval_coind_d (n : ℕ)
    (F : (homogeneousCochains (TopRep.coind φ X)).X n) (x : H) :
    (fun y : Fin (n + 2) → H ↦ ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (resolutionEval (TopRep.coind φ X) (n + 1) F.val (fun j ↦ y (i.succAbove j))).val x) =
      fun b ↦ (resolutionEval (TopRep.coind φ X) (n + 2)
        (((homogeneousCochains (TopRep.coind φ X)).d n (n + 1)) F).val b).val x :=
  funext fun b ↦ (resolutionEval_coind_d_apply_val φ X n F b x).symm

section LocallyCompactJ

variable [LocallyCompactSpace J]

private theorem coindHomotopyIdToComp_zero
    (F : (homogeneousCochains (TopRep.coind φ X)).X 0) (a : Fin 1 → H) (x : H) :
    (resolutionEval (TopRep.coind φ X) 1 F.val a).val x =
      (resolutionEval (TopRep.coind φ X) 1
        ((coindHomotopyComponent φ w hw X 0)
          (((homogeneousCochains (TopRep.coind φ X)).d 0 1) F)).val a).val x +
        (resolutionEval (TopRep.coind φ X) 1
          (((_root_.ContinuousCohomology.cochainsResMap φ (TopRep.coindEvalOne φ X) ≫
            coindShapiroInvCochainMap φ w hw X).f 0) F).val a).val x := by
  -- Reduces to `prism_zero_apply_coboundary` on `ψ b = (resolutionEval … 1 F.val b).val x`.
  rw [coindHomotopyComponent_apply_val, resolutionEval_coindHomotopyMapV_apply_val,
    cochainsMap_comp_coindShapiroInv_apply_val]
  have h0 := TauCeti.AlexanderSpanier.prism_zero_apply_coboundary (R := ℤ)
    (Prod.fst : H × H → H) Prod.snd
    (fun b ↦ (resolutionEval (TopRep.coind φ X) 1 F.val b).val x)
    (fun k ↦ (τ (φ : J →* H) w x (a k), a k))
  simp only [Function.comp_def] at h0
  rw [fun_sum_succAbove_eq_resolutionEval_coind_d φ X 0 F x] at h0
  exact eq_add_of_sub_eq h0.symm

private theorem coindHomotopyIdToComp_succ (n : ℕ)
    (F : (homogeneousCochains (TopRep.coind φ X)).X (n + 1)) (a : Fin (n + 2) → H) (x : H) :
    (resolutionEval (TopRep.coind φ X) (n + 2) F.val a).val x =
      (resolutionEval (TopRep.coind φ X) (n + 2)
        ((coindHomotopyComponent φ w hw X (n + 1))
          (((homogeneousCochains (TopRep.coind φ X)).d (n + 1) (n + 2)) F)).val a).val x +
        (resolutionEval (TopRep.coind φ X) (n + 2)
          (((homogeneousCochains (TopRep.coind φ X)).d n (n + 1))
            ((coindHomotopyComponent φ w hw X n) F)).val a).val x +
          (resolutionEval (TopRep.coind φ X) (n + 2)
            (((_root_.ContinuousCohomology.cochainsResMap φ (TopRep.coindEvalOne φ X) ≫
              coindShapiroInvCochainMap φ w hw X).f (n + 1)) F).val a).val x := by
  -- Reduces to `coboundary_prism_add_prism_coboundary_apply` on `ψ b = (resolutionEval …).val x`.
  rw [coindHomotopyComponent_apply_val, resolutionEval_coindHomotopyMapV_apply_val,
    resolutionEval_coind_d_apply_val, cochainsMap_comp_coindShapiroInv_apply_val]
  have hid := TauCeti.AlexanderSpanier.coboundary_prism_add_prism_coboundary_apply (R := ℤ)
    (Prod.fst : H × H → H) Prod.snd
    (fun b ↦ (resolutionEval (TopRep.coind φ X) (n + 2) F.val b).val x)
    (fun k ↦ (τ (φ : J →* H) w x (a k), a k))
  simp only [Function.comp_def] at hid
  rw [fun_sum_succAbove_eq_resolutionEval_coind_d φ X (n + 1) F x] at hid
  have hsum :
      (∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        (resolutionEval (TopRep.coind φ X) (n + 1)
          ((coindHomotopyComponent φ w hw X n) F).val (a ∘ j.succAbove)).val x) =
        ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
          TauCeti.AlexanderSpanier.prism ℤ X.V (Prod.fst : H × H → H) Prod.snd n
            (fun b ↦ (resolutionEval (TopRep.coind φ X) (n + 2) F.val b).val x)
            fun k ↦ (τ (φ : J →* H) w x (a (j.succAbove k)), a (j.succAbove k)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [coindHomotopyComponent_apply_val, resolutionEval_coindHomotopyMapV_apply_val]
    simp only [Function.comp_apply]
  rw [hsum]
  have h := eq_add_of_sub_eq hid.symm
  rw [add_comm (∑ i : Fin (n + 2), _)] at h
  exact h

private noncomputable def coindHomotopyIdToComp :
    Homotopy (𝟙 (homogeneousCochains (TopRep.coind φ X)))
      (_root_.ContinuousCohomology.cochainsResMap φ (TopRep.coindEvalOne φ X) ≫
        coindShapiroInvCochainMap φ w hw X) where
  hom i j :=
    if h : j + 1 = i then
      eqToHom (by subst h; rfl) ≫ coindHomotopyComponent φ w hw X j
    else 0
  zero i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    exact dite_eq_right fun h ↦ absurd h hij
  comm i := by
    -- Both branches evaluate to the Alexander–Spanier prism identity on `(τ x (a k), a k)`.
    cases i with
    | zero =>
      rw [dNext_eq _ rfl, prevD_eq_zero _ 0 (by simp), add_zero]
      refine ConcreteCategory.hom_ext _ _ fun F ↦ coind_cochain_ext fun a x ↦ ?_
      simp only [HomologicalComplex.id_f, CategoryTheory.id_apply, TopModuleCat.hom_add,
        add_apply, ConcreteCategory.comp_apply, dite_eq_left rfl, eqToHom_refl,
        Category.id_comp]
      rw [AddMemClass.coe_add, map_add]
      simp only [Pi.add_apply, AddMemClass.coe_add, FunLike.coe_add]
      exact coindHomotopyIdToComp_zero φ w hw X F a x
    | succ n =>
      rw [dNext_eq _ rfl, prevD_eq _ rfl]
      refine ConcreteCategory.hom_ext _ _ fun F ↦ coind_cochain_ext fun a x ↦ ?_
      simp only [HomologicalComplex.id_f, CategoryTheory.id_apply, TopModuleCat.hom_add,
        add_apply, ConcreteCategory.comp_apply, dite_eq_left rfl, eqToHom_refl,
        Category.id_comp]
      rw [AddMemClass.coe_add, AddMemClass.coe_add, map_add, map_add]
      simp only [Pi.add_apply, AddMemClass.coe_add, FunLike.coe_add]
      exact coindHomotopyIdToComp_succ φ w hw X n F a x

end LocallyCompactJ

/-- **Shapiro's lemma on homogeneous cochain complexes (from a general equivariant map)**:
given `φ : J →ₜ* H` into a locally compact group `H` and a continuous `J`-equivariant map
`w : C(H, J)` with `w (φ j * h) = j * w h` and `w 1 = 1` (which automatically forces `J` to be
locally compact), the Shapiro cochain map
`ContinuousCohomology.cochainsResMap φ (TopRep.coindEvalOne φ X)` is part of a homotopy equivalence
of homogeneous cochain complexes. -/
noncomputable def coindShapiroHomotopyEquivOfEquivariantMap (hw1 : w 1 = 1) :
    HomotopyEquiv (homogeneousCochains (TopRep.coind φ X)) (homogeneousCochains X) :=
  haveI : LocallyCompactSpace J :=
    TauCeti.locallyCompactSpace_of_equivariant_map φ.continuous w.continuous hw
  { hom := _root_.ContinuousCohomology.cochainsResMap φ (TopRep.coindEvalOne φ X)
    inv := coindShapiroInvCochainMap φ w hw X
    homotopyHomInvId := (coindHomotopyIdToComp φ w hw X).symm
    homotopyInvHomId := Homotopy.ofEq (coindShapiroInvCochainMap_comp_cochainsMap φ w hw hw1 X) }

/-- The forward map of `coindShapiroHomotopyEquivOfEquivariantMap` is the Shapiro cochain map. -/
@[simp]
theorem coindShapiroHomotopyEquivOfEquivariantMap_hom (hw1 : w 1 = 1) :
    (coindShapiroHomotopyEquivOfEquivariantMap φ w hw X hw1).hom =
      _root_.ContinuousCohomology.cochainsResMap φ (TopRep.coindEvalOne φ X) :=
  (rfl)

/-- The inverse map of `coindShapiroHomotopyEquivOfEquivariantMap` is
`coindShapiroInvCochainMap`. -/
@[simp]
theorem coindShapiroHomotopyEquivOfEquivariantMap_inv [LocallyCompactSpace J] (hw1 : w 1 = 1) :
    (coindShapiroHomotopyEquivOfEquivariantMap φ w hw X hw1).inv =
      coindShapiroInvCochainMap φ w hw X :=
  (rfl)

include w hw in
/-- The Shapiro cochain map `cochainsResMap φ (TopRep.coindEvalOne φ X)` is a quasi-isomorphism when
`φ` admits a continuous `J`-equivariant map `w : C(H, J)`. -/
theorem quasiIso_cochainsMap_coindEvalOne_of_equivariant_map :
    QuasiIso (_root_.ContinuousCohomology.cochainsResMap φ (TopRep.coindEvalOne φ X)) :=
  (coindShapiroHomotopyEquivOfEquivariantMap φ
    ⟨fun h ↦ w h * (w 1)⁻¹, w.continuous.mul continuous_const⟩
    (fun j h ↦ by simp [hw j h, mul_assoc]) X (mul_inv_cancel _)).quasiIso_hom

include w hw in
/-- **Shapiro's lemma for continuous coinduction (from a general equivariant map)**: the map
`ContinuousCohomology.resMap φ (TopRep.coindEvalOne φ X) n` is an isomorphism in `TopModuleCat k`
for every degree `n`. -/
theorem isIso_map_coindEvalOne_of_equivariant_map (n : ℕ) :
    IsIso (_root_.ContinuousCohomology.resMap φ (TopRep.coindEvalOne φ X) n) :=
  have := quasiIso_cochainsMap_coindEvalOne_of_equivariant_map φ w hw X
  inferInstanceAs (IsIso (HomologicalComplex.homologyMap _ n))

/-- The Shapiro isomorphism `Hⁿ(H, Coind_φ X) ≅ Hⁿ(J, X)` in `TopModuleCat k` induced by a
continuous `J`-equivariant map `w : C(H, J)`. -/
noncomputable def coindShapiroIsoOfEquivariantMap (n : ℕ) :
    continuousCohomology n (TopRep.coind φ X) ≅ continuousCohomology n X :=
  haveI := isIso_map_coindEvalOne_of_equivariant_map φ w hw X n
  asIso (_root_.ContinuousCohomology.resMap φ (TopRep.coindEvalOne φ X) n)

/-- The forward morphism of `coindShapiroIsoOfEquivariantMap` is
`ContinuousCohomology.resMap φ (TopRep.coindEvalOne φ X) n`. -/
@[simp]
theorem coindShapiroIsoOfEquivariantMap_hom (n : ℕ) :
    (coindShapiroIsoOfEquivariantMap φ w hw X n).hom =
      _root_.ContinuousCohomology.resMap φ (TopRep.coindEvalOne φ X) n :=
  (rfl)

end HomotopyEquiv

end CoindShapiro

/-! ### Noncompact Shapiro for a subgroup with a continuous quotient section -/

section SubgroupShapiro

universe u v w

variable {k : Type u} {H : Type v} [Ring k] [TopologicalSpace k]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  (J : Subgroup H)

/-- **Shapiro's lemma on homogeneous cochain complexes**: for a subgroup `J ≤ H` of a locally
compact group `H` such that `H → H ⧸ J` admits a continuous section, the Shapiro cochain map
`cochainsResMap (subgroupSubtype J) (TopRep.coindEvalOne (subgroupSubtype J) X)` is a
quasi-isomorphism. -/
theorem quasiIso_cochainsMap_coindEvalOne
    (s : H ⧸ J → H) (hs : Continuous s)
    (hsec : ∀ x : H ⧸ J, (QuotientGroup.mk (s x) : H ⧸ J) = x)
    (X : TopRep.{max v w} k J) :
    QuasiIso (_root_.ContinuousCohomology.cochainsResMap
      (TauCeti.ContinuousMonoidHom.subgroupSubtype J)
      (TopRep.coindEvalOne (TauCeti.ContinuousMonoidHom.subgroupSubtype J) X)) := by
  obtain ⟨w, -, hw, -, -, hwm, -, -⟩ :=
    J.exists_continuous_rightCosetFactorization_of_section s hs hsec
  exact quasiIso_cochainsMap_coindEvalOne_of_equivariant_map
    (TauCeti.ContinuousMonoidHom.subgroupSubtype J) ⟨w, hw⟩ hwm X

/-- **Shapiro's lemma for continuous coinduction**: for a subgroup `J ≤ H` of a locally compact
group `H` such that `H → H ⧸ J` admits a continuous section, the compatible-pair map of the
inclusion `J ↪ H` and evaluation at `1` induces an isomorphism
`Hⁿ(H, Coind_J^H X) ≅ Hⁿ(J, X)` in `TopModuleCat k` in every degree `n`. -/
theorem isIso_map_coindEvalOne
    (s : H ⧸ J → H) (hs : Continuous s)
    (hsec : ∀ x : H ⧸ J, (QuotientGroup.mk (s x) : H ⧸ J) = x)
    (X : TopRep.{max v w} k J) (n : ℕ) :
    IsIso (_root_.ContinuousCohomology.resMap
      (TauCeti.ContinuousMonoidHom.subgroupSubtype J)
      (TopRep.coindEvalOne (TauCeti.ContinuousMonoidHom.subgroupSubtype J) X) n) :=
  have := quasiIso_cochainsMap_coindEvalOne J s hs hsec X
  inferInstanceAs (IsIso (HomologicalComplex.homologyMap _ n))

/-- **Shapiro's lemma for continuous coinduction**, packaged as an isomorphism
`continuousCohomology n (TopRep.coind (subgroupSubtype J) X) ≅ continuousCohomology n X` in
`TopModuleCat k`. -/
noncomputable def coindShapiroIso
    (s : H ⧸ J → H) (hs : Continuous s)
    (hsec : ∀ x : H ⧸ J, (QuotientGroup.mk (s x) : H ⧸ J) = x)
    (X : TopRep.{max v w} k J) (n : ℕ) :
    continuousCohomology n (TopRep.coind (TauCeti.ContinuousMonoidHom.subgroupSubtype J) X) ≅
      continuousCohomology n X :=
  haveI := isIso_map_coindEvalOne J s hs hsec X n
  asIso (_root_.ContinuousCohomology.resMap
    (TauCeti.ContinuousMonoidHom.subgroupSubtype J)
    (TopRep.coindEvalOne (TauCeti.ContinuousMonoidHom.subgroupSubtype J) X) n)

/-- The forward morphism of `coindShapiroIso` is `ContinuousCohomology.resMap` along
the subgroup inclusion and evaluation at `1`. -/
@[simp]
theorem coindShapiroIso_hom
    (s : H ⧸ J → H) (hs : Continuous s)
    (hsec : ∀ x : H ⧸ J, (QuotientGroup.mk (s x) : H ⧸ J) = x)
    (X : TopRep.{max v w} k J) (n : ℕ) :
    (coindShapiroIso J s hs hsec X n).hom =
      _root_.ContinuousCohomology.resMap
        (TauCeti.ContinuousMonoidHom.subgroupSubtype J)
        (TopRep.coindEvalOne (TauCeti.ContinuousMonoidHom.subgroupSubtype J) X) n :=
  (rfl)

end SubgroupShapiro

/-! ### Noncompact Shapiro along an extension with a continuous section -/

section KernelShapiro

universe u v w

variable {k : Type u} {J H : Type v} {Q : Type*} [Ring k] [TopologicalSpace k]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [Group Q] [TopologicalSpace Q]

/-- **Shapiro's lemma along an extension with a continuous section**: let `φ : J →ₜ* H` be a
topological embedding into a locally compact group `H` whose range is the kernel of a continuous
homomorphism `p : H →ₜ* Q`, and let `σ : Q → H` be a continuous map with `p (σ (p h)) = p h`, for
instance a continuous right inverse of `p` that need not be a homomorphism. Then the compatible-pair
map of `φ` and evaluation at `1` induces an isomorphism `Hⁿ(H, Coind_φ X) ≅ Hⁿ(J, X)` in
`TopModuleCat k` in every degree `n`. -/
theorem isIso_map_coindEvalOne_of_range_eq_ker (φ : J →ₜ* H) (hφ : Topology.IsEmbedding φ)
    (p : H →ₜ* Q) (hφp : (φ : J →* H).range = (p : H →* Q).ker) (σ : Q → H) (hσ : Continuous σ)
    (hpσ : ∀ h, p (σ (p h)) = p h) (X : TopRep.{max v w} k J) (n : ℕ) :
    IsIso (_root_.ContinuousCohomology.resMap φ (TopRep.coindEvalOne φ X) n) := by
  obtain ⟨w, hw, hwm, -⟩ := (φ : J →* H).exists_continuous_rightCosetFactorization_of_range_eq_ker
    hφ p p.continuous hφp σ hσ hpσ
  exact isIso_map_coindEvalOne_of_equivariant_map φ ⟨w, hw⟩ hwm X n

end KernelShapiro

/-! ### Naturality of the Shapiro map in coefficients -/

section Naturality

universe u v w

variable {k : Type u} {J H : Type v} [Ring k] [TopologicalSpace k]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The Shapiro map `ContinuousCohomology.resMap φ (TopRep.coindEvalOne φ X) n` is natural in `X`
with respect to morphisms in `TopRep k J`, without compactness or section hypotheses. -/
theorem map_coindEvalOne_naturality (φ : J →ₜ* H) {X Y : TopRep.{max v w} k J} (f : X ⟶ Y)
    (n : ℕ) :
    (continuousCohomologyFunctor _ _ n).map ((TopRep.coindFunctor k φ).map f) ≫
        _root_.ContinuousCohomology.resMap φ (TopRep.coindEvalOne φ Y) n =
      _root_.ContinuousCohomology.resMap φ (TopRep.coindEvalOne φ X) n ≫
        (continuousCohomologyFunctor _ _ n).map f :=
  (map_comp_coeffMap φ (TopRep.coindEvalOne φ X) (TopRep.coindEvalOne φ Y)
    ((TopRep.coindFunctor k φ).map f) f
    (TopRep.res_coindFunctor_map_comp_coindEvalOne φ f) n).symm

end Naturality

end TauCeti.ContinuousCohomology
