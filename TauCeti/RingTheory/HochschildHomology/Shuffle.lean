/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Algebra.Basic
public import TauCeti.AlgebraicTopology.SimplicialObject.EilenbergZilber

/-!
# The Hochschild shuffle map

Let `A` and `B` be associative unital algebras over a commutative ring `k`, and let `C(A)` be the
Hochschild chain complex of `A` with coefficients in `A`. The shuffle map
`TauCeti.hochschildShuffle k A B : C(A) ⊗ C(B) ⟶ C(A ⊗[k] B)` is a morphism of chain complexes, and
a chain homotopy equivalence (`TauCeti.hochschildShuffleHomotopyEquiv`). In particular it is a
quasi-isomorphism.

The Hochschild simplicial module of `A ⊗[k] B` is the degreewise tensor product of those of `A` and
`B` (`TauCeti.hochschildSimplicialTensorIso`), by

```text
(a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ) ⊗ (b₀ ⊗ b₁ ⊗ ⋯ ⊗ bₙ) ↦ (a₀ ⊗ b₀) ⊗ (a₁ ⊗ b₁) ⊗ ⋯ ⊗ (aₙ ⊗ bₙ),
```

so the statement is the Eilenberg–Zilber theorem for simplicial modules
(`CategoryTheory.SimplicialObject.eilenbergZilberHomotopyEquiv`). It holds without flatness, for the
tensor product `C(A) ⊗ C(B)` of complexes. When `A` or `B` is flat over `k`, this complex also
computes the derived tensor product.

The shuffle map commutes with the Hochschild boundary, but it does not in general commute with
Connes' operator.

## Main definitions

* `TauCeti.hochschildSimplicialTensorIso`: the Hochschild simplicial module of a tensor product.
* `TauCeti.hochschildShuffle`: the shuffle map.
* `TauCeti.hochschildShuffleHomotopyEquiv`: the shuffle map as a chain homotopy equivalence.

## Main results

* `TauCeti.quasiIso_hochschildShuffle`: the shuffle map is a quasi-isomorphism.
* `TauCeti.hochschildShuffle_naturality`: the shuffle map is natural in both algebras.
* `TauCeti.ιTensorObj_hochschildShuffle_f`: the shuffle map in bidegree `(p, q)`.
* `TauCeti.hochschildShuffle_f_zero_tmul`, `TauCeti.hochschildShuffle_f_one_one_tmul`: its values in
  bidegrees `(0, 0)` and `(1, 1)`.

## References

* J.-L. Loday, *Cyclic Homology*, §§1.6 and 4.2.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.4.
* A. Bauval, *Théorème de Eilenberg–Zilber en homologie cyclique entière*, arXiv:1611.08437, §I.1.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology HomologicalComplex PiTensorProduct Opposite
open scoped TensorProduct Simplicial

namespace TauCeti

open algebraCyclicBar

universe u

variable (k A B : Type u) [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-! ### The Hochschild simplicial module of a tensor product -/

/-- The isomorphism `TauCeti.algebraCyclicBar.tensorIso` of the underlying simplicial modules. The
simplicial module of a degreewise tensor product of cyclic modules is the tensor product of the
simplicial modules by definition. -/
private def toSimplicialTensorIso :
    (ConnesCyclicObject.toSimplicial _).obj (algebraCyclicBar k A) ⊗
        (ConnesCyclicObject.toSimplicial _).obj (algebraCyclicBar k B) ≅
      (ConnesCyclicObject.toSimplicial _).obj (algebraCyclicBar k (A ⊗[k] B)) :=
  (ConnesCyclicObject.toSimplicial _).mapIso (algebraCyclicBar.tensorIso k A B)

/-- **The Hochschild simplicial module of a tensor product.** The Hochschild simplicial module of
`A ⊗[k] B` is the degreewise tensor product of those of `A` and `B`. -/
def hochschildSimplicialTensorIso :
    hochschildSimplicial k A A ⊗ hochschildSimplicial k B B ≅
      hochschildSimplicial k (A ⊗[k] B) (A ⊗[k] B) :=
  (hochschildSimplicialIso k A ⊗ᵢ hochschildSimplicialIso k B) ≪≫
    toSimplicialTensorIso k A B ≪≫ (hochschildSimplicialIso k (A ⊗[k] B)).symm

variable {k A B}

/-- The isomorphism `TauCeti.hochschildSimplicialTensorIso` regroups the factors of pure tensors. -/
@[simp]
theorem hochschildSimplicialTensorIso_hom_app_tmul {n : ℕ} (a₀ : A) (a : Fin n → A) (b₀ : B)
    (b : Fin n → B) :
    ModuleCat.Hom.hom (A := (hochschildSimplicial k A A) _⦋n⦌ ⊗ (hochschildSimplicial k B B) _⦋n⦌)
        ((hochschildSimplicialTensorIso k A B).hom.app (op ⦋n⦌))
        ((a₀ ⊗ₜ[k] tprod k a) ⊗ₜ[k] (b₀ ⊗ₜ[k] tprod k b)) =
      (a₀ ⊗ₜ[k] b₀) ⊗ₜ[k] tprod k fun i ↦ a i ⊗ₜ[k] b i := by
  have h : (hochschildSimplicialTensorIso k A B).hom.app (op ⦋n⦌) =
      ((hochschildSimplicialIso k A).hom.app (op ⦋n⦌) ⊗ₘ
          (hochschildSimplicialIso k B).hom.app (op ⦋n⦌)) ≫
        (toSimplicialTensorIso k A B).hom.app (op ⦋n⦌) ≫
          (hochschildSimplicialIso k (A ⊗[k] B)).inv.app (op ⦋n⦌) := by
    simp only [hochschildSimplicialTensorIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
      MonoidalCategory.tensorIso_hom, Monoidal.tensorHom_app]
  rw [h, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  -- The three factors are evaluated through `Eq.trans` rather than by rewriting, since the terms of
  -- the simplicial modules are the tensor products in the three lemmas only by definition.
  refine (congrArg _ (congrArg _ ((ModuleCat.MonoidalCategory.tensorHom_tmul _ _ _ _).trans
    (congrArg₂ (· ⊗ₜ[k] ·) (hochschildSimplicialIso_hom_app_tmul_tprod a₀ a)
      (hochschildSimplicialIso_hom_app_tmul_tprod b₀ b))))).trans ?_
  exact (congrArg _ (tensorIso_hom_app_mk_tmul_mk _ _)).trans (hochschildSimplicialIso_inv_app_mk _)

/-- The Hochschild simplicial module of a tensor product is natural in both algebras. -/
@[reassoc]
theorem hochschildSimplicialTensorIso_hom_naturality {A' B' : Type u} [Ring A'] [Algebra k A']
    [Ring B'] [Algebra k B'] (φ : A →ₐ[k] A') (ψ : B →ₐ[k] B') :
    (hochschildSimplicialMap φ φ.toLinearMap (by simp) (by simp) ⊗ₘ
          hochschildSimplicialMap ψ ψ.toLinearMap (by simp) (by simp)) ≫
        (hochschildSimplicialTensorIso k A' B').hom =
      (hochschildSimplicialTensorIso k A B).hom ≫
        hochschildSimplicialMap (Algebra.TensorProduct.map φ ψ)
          (Algebra.TensorProduct.map φ ψ).toLinearMap
          (fun x y ↦ map_mul (Algebra.TensorProduct.map φ ψ) x y)
          (fun x y ↦ map_mul (Algebra.TensorProduct.map φ ψ) y x) := by
  have h : ((ConnesCyclicObject.toSimplicial _).map (algebraCyclicBarMap φ) ⊗ₘ
        (ConnesCyclicObject.toSimplicial _).map (algebraCyclicBarMap ψ)) ≫
          (toSimplicialTensorIso k A' B').hom =
      (toSimplicialTensorIso k A B).hom ≫ (ConnesCyclicObject.toSimplicial _).map
        (algebraCyclicBarMap (Algebra.TensorProduct.map φ ψ)) :=
    congrArg (ConnesCyclicObject.toSimplicial _).map (tensorIso_hom_naturality φ ψ)
  simp only [hochschildSimplicialTensorIso, Iso.trans_hom, MonoidalCategory.tensorIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, hochschildSimplicialIso_hom_naturality,
    hochschildSimplicialIso_hom_naturality, ← tensorHom_comp_tensorHom_assoc, reassoc_of% h,
    ← cancel_mono (hochschildSimplicialIso k (A' ⊗[k] B')).hom]
  simp only [Category.assoc, hochschildSimplicialIso_hom_naturality, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-! ### The shuffle map -/

variable (k A B) in
/-- **The Hochschild shuffle map** `C(A) ⊗ C(B) ⟶ C(A ⊗[k] B)`. It is the shuffle map of the
Hochschild simplicial modules of `A` and `B`, followed by the identification of their degreewise
tensor product with the Hochschild simplicial module of `A ⊗[k] B`. -/
def hochschildShuffle :
    hochschildChainComplex k A A ⊗ hochschildChainComplex k B B ⟶
      hochschildChainComplex k (A ⊗[k] B) (A ⊗[k] B) :=
  SimplicialObject.shuffle (hochschildSimplicial k A A) (hochschildSimplicial k B B) ≫
    (alternatingFaceMapComplex _).map (hochschildSimplicialTensorIso k A B).hom

variable (k A B) in
/-- The Hochschild shuffle map in terms of the shuffle map of simplicial modules. -/
theorem hochschildShuffle_def :
    hochschildShuffle k A B =
      SimplicialObject.shuffle (hochschildSimplicial k A A) (hochschildSimplicial k B B) ≫
        (alternatingFaceMapComplex _).map (hochschildSimplicialTensorIso k A B).hom :=
  (rfl)

variable (k A B) in
/-- The Hochschild shuffle map in bidegree `(p, q)`: the shuffle chain of `Δ[p] × Δ[q]`, evaluated
by sending a simplex `(f, g)` to the tensor product of the operators `f` and `g` on the Hochschild
simplicial modules of `A` and `B`, followed by the regrouping of the factors. -/
@[reassoc]
theorem ιTensorObj_hochschildShuffle_f (p q n : ℕ) (h : p + q = n) :
    ιTensorObj (hochschildChainComplex k A A) (hochschildChainComplex k B B) p q n h ≫
        (hochschildShuffle k A B).f n =
      SSet.shuffleChain (hochschildSimplicial k A A _⦋p⦌ ⊗ hochschildSimplicial k B B _⦋q⦌)
          p q n h ≫
        (SimplicialObject.evalProdChains (hochschildSimplicial k A A)
          (hochschildSimplicial k B B) p q).f n ≫
          (hochschildSimplicialTensorIso k A B).hom.app (op ⦋n⦌) := by
  rw [hochschildShuffle_def, HomologicalComplex.comp_f, alternatingFaceMapComplex_map_f]
  -- `TauCeti.hochschildChainComplex` is an alternating face map complex by definition
  exact SimplicialObject.ιTensorObj_shuffle_f_assoc _ _ p q n h _

variable (k A B) in
/-- **The Eilenberg–Zilber theorem for Hochschild chains**: the shuffle map
`C(A) ⊗ C(B) ⟶ C(A ⊗[k] B)` is a chain homotopy equivalence. Its homotopy inverse is the
Alexander–Whitney map of the Hochschild simplicial modules of `A` and `B`. -/
def hochschildShuffleHomotopyEquiv :
    HomotopyEquiv (hochschildChainComplex k A A ⊗ hochschildChainComplex k B B)
      (hochschildChainComplex k (A ⊗[k] B) (A ⊗[k] B)) :=
  (SimplicialObject.eilenbergZilberHomotopyEquiv (hochschildSimplicial k A A)
      (hochschildSimplicial k B B)).symm.trans
    (HomotopyEquiv.ofIso
      ((alternatingFaceMapComplex _).mapIso (hochschildSimplicialTensorIso k A B)))

@[simp]
theorem hochschildShuffleHomotopyEquiv_hom :
    (hochschildShuffleHomotopyEquiv k A B).hom = hochschildShuffle k A B :=
  -- the morphisms of a composite of homotopy equivalences are the composites by definition
  congrArg (· ≫ (alternatingFaceMapComplex _).map (hochschildSimplicialTensorIso k A B).hom)
    (SimplicialObject.eilenbergZilberHomotopyEquiv_inv _ _)

@[simp]
theorem hochschildShuffleHomotopyEquiv_inv :
    (hochschildShuffleHomotopyEquiv k A B).inv =
      (alternatingFaceMapComplex _).map (hochschildSimplicialTensorIso k A B).inv ≫
        SimplicialObject.alexanderWhitney (hochschildSimplicial k A A)
          (hochschildSimplicial k B B) :=
  -- the morphisms of a composite of homotopy equivalences are the composites by definition
  congrArg ((alternatingFaceMapComplex _).map (hochschildSimplicialTensorIso k A B).inv ≫ ·)
    (SimplicialObject.eilenbergZilberHomotopyEquiv_hom _ _)

/-- The Hochschild shuffle map is a quasi-isomorphism. -/
instance quasiIso_hochschildShuffle : QuasiIso (hochschildShuffle k A B) := by
  rw [← hochschildShuffleHomotopyEquiv_hom]
  infer_instance

/-- The Hochschild shuffle map is natural in both algebras. -/
@[reassoc]
theorem hochschildShuffle_naturality {A' B' : Type u} [Ring A'] [Algebra k A'] [Ring B']
    [Algebra k B'] (φ : A →ₐ[k] A') (ψ : B →ₐ[k] B') :
    (hochschildChainComplexMap φ φ.toLinearMap (by simp) (by simp) ⊗ₘ
          hochschildChainComplexMap ψ ψ.toLinearMap (by simp) (by simp)) ≫
        hochschildShuffle k A' B' =
      hochschildShuffle k A B ≫
        hochschildChainComplexMap (Algebra.TensorProduct.map φ ψ)
          (Algebra.TensorProduct.map φ ψ).toLinearMap
          (fun x y ↦ map_mul (Algebra.TensorProduct.map φ ψ) x y)
          (fun x y ↦ map_mul (Algebra.TensorProduct.map φ ψ) y x) := by
  have h := congrArg (alternatingFaceMapComplex _).map
    (hochschildSimplicialTensorIso_hom_naturality φ ψ)
  rw [Functor.map_comp, Functor.map_comp] at h
  rw [hochschildChainComplexMap_def, hochschildChainComplexMap_def]
  -- `TauCeti.hochschildChainComplex` is an alternating face map complex by definition
  exact (SimplicialObject.shuffle_naturality_assoc _ _ _).trans <|
    (congrArg (SimplicialObject.shuffle _ _ ≫ ·) h).trans <| (Category.assoc _ _ _).symm.trans <|
      congrArg (hochschildShuffle k A B ≫ ·) (hochschildChainComplexMap_def _ _ _ _).symm

/-! ### Low degrees -/

/-- In bidegree `(0, 0)` the shuffle map sends `a₀ ⊗ b₀` to `a₀ ⊗ b₀`. -/
theorem hochschildShuffle_f_zero_tmul (a₀ : A) (a : Fin 0 → A) (b₀ : B) (b : Fin 0 → B) :
    ((hochschildShuffle k A B).f 0).hom
        ((ιTensorObj (hochschildChainComplex k A A) (hochschildChainComplex k B B) 0 0 0 rfl).hom
          ((a₀ ⊗ₜ[k] tprod k a) ⊗ₜ[k] (b₀ ⊗ₜ[k] tprod k b))) =
      (a₀ ⊗ₜ[k] b₀) ⊗ₜ[k] tprod k fun i ↦ a i ⊗ₜ[k] b i := by
  have h : ιTensorObj (hochschildChainComplex k A A) (hochschildChainComplex k B B) 0 0 0 rfl ≫
      (hochschildShuffle k A B).f 0 = (hochschildSimplicialTensorIso k A B).hom.app (op ⦋0⦌) := by
    rw [hochschildShuffle_def, HomologicalComplex.comp_f, alternatingFaceMapComplex_map_f]
    -- `TauCeti.hochschildChainComplex` is an alternating face map complex by definition
    exact SimplicialObject.ιTensorObj_shuffle_f_zero_assoc _ _ _
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, h]
  exact hochschildSimplicialTensorIso_hom_app_tmul a₀ a b₀ b

/-- In bidegree `(1, 1)` the shuffle map sends `(a₀ ⊗ a₁) ⊗ (b₀ ⊗ b₁)` to
`(a₀ ⊗ b₀) ⊗ (a₁ ⊗ 1) ⊗ (1 ⊗ b₁) - (a₀ ⊗ b₀) ⊗ (1 ⊗ b₁) ⊗ (a₁ ⊗ 1)`. -/
theorem hochschildShuffle_f_one_one_tmul (a₀ a₁ : A) (b₀ b₁ : B) :
    ((hochschildShuffle k A B).f 2).hom
        ((ιTensorObj (hochschildChainComplex k A A) (hochschildChainComplex k B B) 1 1 2 rfl).hom
          ((a₀ ⊗ₜ[k] tprod k ![a₁]) ⊗ₜ[k] (b₀ ⊗ₜ[k] tprod k ![b₁]))) =
      (a₀ ⊗ₜ[k] b₀) ⊗ₜ[k] tprod k ![a₁ ⊗ₜ[k] (1 : B), (1 : A) ⊗ₜ[k] b₁] -
        (a₀ ⊗ₜ[k] b₀) ⊗ₜ[k] tprod k ![(1 : A) ⊗ₜ[k] b₁, a₁ ⊗ₜ[k] (1 : B)] := by
  have h : ιTensorObj (hochschildChainComplex k A A) (hochschildChainComplex k B B) 1 1 2 rfl ≫
      (hochschildShuffle k A B).f 2 =
        ((hochschildSimplicial k A A).σ 1 ⊗ₘ (hochschildSimplicial k B B).σ 0 -
          (hochschildSimplicial k A A).σ 0 ⊗ₘ (hochschildSimplicial k B B).σ 1) ≫
            (hochschildSimplicialTensorIso k A B).hom.app (op ⦋2⦌) := by
    rw [hochschildShuffle_def, HomologicalComplex.comp_f, alternatingFaceMapComplex_map_f]
    -- `TauCeti.hochschildChainComplex` is an alternating face map complex by definition
    exact SimplicialObject.ιTensorObj_shuffle_f_one_one_assoc _ _ _
  have hσ (i j : Fin 2) :
      ((hochschildSimplicialTensorIso k A B).hom.app (op ⦋2⦌)).hom
        (((hochschildSimplicial k A A).σ i ⊗ₘ (hochschildSimplicial k B B).σ j).hom
          ((a₀ ⊗ₜ[k] tprod k ![a₁]) ⊗ₜ[k] (b₀ ⊗ₜ[k] tprod k ![b₁]))) =
        (a₀ ⊗ₜ[k] b₀) ⊗ₜ[k] tprod k fun l ↦
          i.insertNth (α := fun _ ↦ A) 1 ![a₁] l ⊗ₜ[k] j.insertNth (α := fun _ ↦ B) 1 ![b₁] l := by
    rw [hochschildSimplicial_σ, hochschildSimplicial_σ]
    -- not rewrites, since the terms of the Hochschild simplicial modules are the modules
    -- `TauCeti.hochschildChains` only by definition
    refine (congrArg _ ((ModuleCat.MonoidalCategory.tensorHom_tmul _ _ _ _).trans (congrArg₂
      (fun (x : hochschildChains k A A 2) (y : hochschildChains k B B 2) ↦ x ⊗ₜ[k] y)
      (hochschildChainDegeneracy_tmul_tprod i a₀ ![a₁])
      (hochschildChainDegeneracy_tmul_tprod j b₀ ![b₁])))).trans ?_
    exact hochschildSimplicialTensorIso_hom_app_tmul _ _ _ _
  have h₀ {R : Type u} [Ring R] (r : R) :
      (0 : Fin 2).insertNth (α := fun _ ↦ R) 1 ![r] = ![1, r] := Fin.insertNth_zero' 1 ![r]
  have h₁ {R : Type u} [Ring R] (r : R) :
      (1 : Fin 2).insertNth (α := fun _ ↦ R) 1 ![r] = ![r, 1] := by
    ext l
    fin_cases l
    · simpa using Fin.insertNth_apply_succAbove (α := fun _ ↦ R) (1 : Fin 2) 1 ![r] 0
    · simp
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, h]
  -- not a rewrite, since `h` identifies the terms of the complexes with those of the simplicial
  -- modules; a difference of morphisms is evaluated pointwise by definition
  refine (map_sub ((hochschildSimplicialTensorIso k A B).hom.app (op ⦋2⦌)).hom _ _).trans ?_
  refine congrArg₂ (· - ·) ((hσ 1 0).trans ?_) ((hσ 0 1).trans ?_) <;>
    · congr 2
      ext l
      fin_cases l <;> simp [h₀, h₁]

end TauCeti
