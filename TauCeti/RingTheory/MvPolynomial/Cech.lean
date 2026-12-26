/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import TauCeti.AlgebraicTopology.CosimplicialObject.BaseChange
public import TauCeti.RingTheory.MvPolynomial.Expand

/-!
# Relative Frobenius on the polynomial Čech nerve

For an arbitrary set of variables `σ`, the Čech nerve of `k → k[σ]` in degree `n` is
the polynomial algebra on `Fin (n + 1) × σ`. The extension of scalars along the
endomorphism raising all variables to the same positive power induces a quasi-isomorphism
of unnormalized cochains for every cosimplicial module. In characteristic `p`, using the
`p`-th power gives the relative Frobenius of Bhatt–Scholze, *Prisms and prismatic
cohomology*, Lemma 5.4, in polynomial coordinates on the twist.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology
open scoped Simplicial TensorProduct

universe u v

namespace Finsupp

variable {σ S M : Type*} [Zero S] [AddCommMonoid M] {n : ℕ}

/-- Regroup the coordinates of a finitely supported exponent by vertex. -/
def vertexEquiv : (Fin n × σ →₀ S) ≃ (Fin n → σ →₀ S) :=
  curryEquiv.trans equivFunOnFinite

@[simp]
lemma vertexEquiv_symm_apply (a : Fin n → σ →₀ S) (i : Fin n) (s : σ) :
    vertexEquiv.symm a (i, s) = a i s := by
  change (equivFunOnFinite.symm a).uncurry (i, s) = _
  rw [Finsupp.uncurry_apply, equivFunOnFinite_symm_apply_apply]

@[simp]
lemma vertexEquiv_symm_zero : vertexEquiv.symm (0 : Fin n → σ →₀ S) = 0 := by
  ext ⟨i, s⟩
  simp

/-- An injection skipping a vertex inserts a zero there, also after converting
the entries by an arbitrary pointed map. -/
lemma mapDomain_vertexEquiv_symm (i : Fin (n + 1)) (a : Fin n → σ →₀ S)
    (f : S → M) (hf : f 0 = 0) :
    mapDomain (Prod.map i.succAbove id) ((vertexEquiv.symm a).mapRange f hf) =
      (vertexEquiv.symm (i.insertNth 0 a)).mapRange f hf := by
  ext ⟨j, s⟩
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨j, rfl⟩
  · rw [mapDomain_of_notMem_range]
    · simp [hf]
    · rintro ⟨⟨j, t⟩, h⟩
      exact Fin.succAbove_ne _ _ (congrArg Prod.fst h)
  · have hinj := (Fin.succAbove_right_injective (p := i)).prodMap
      (Function.injective_id (α := σ))
    refine (mapDomain_apply_of_injective hinj _ (j, s)).trans ?_
    simp

end Finsupp

namespace MvPolynomial

variable (k : Type u) [CommRing k] (σ : Type v)

/-- The polynomial Čech nerve in coordinates, one copy of the variables per vertex. -/
@[expose] def cech : CosimplicialObject (CommAlgCat.{max u v} k) where
  obj i := CommAlgCat.of k (MvPolynomial (Fin (i.len + 1) × σ) k)
  map f := CommAlgCat.ofHom (rename (Prod.map f.toOrderHom id))
  map_id i := CommAlgCat.hom_ext rename_id
  map_comp {i j l} f g := by
    apply CommAlgCat.hom_ext
    exact (rename_comp_rename (R := k) (Prod.map f.toOrderHom (id : σ → σ))
      (Prod.map g.toOrderHom id)).symm

/-- The coproduct property of a term of the polynomial Čech nerve.
The forward map restricts an algebra homomorphism to each copy of the variables. -/
def cechHomEquiv (i : SimplexCategory) (D : Type*) [CommRing D] [Algebra k D] :
    (MvPolynomial (Fin (i.len + 1) × σ) k →ₐ[k] D) ≃
      (Fin (i.len + 1) → MvPolynomial σ k →ₐ[k] D) where
  toFun φ j := φ.comp (rename (Prod.mk j))
  invFun f := aeval (fun a ↦ f a.1 (X a.2))
  left_inv φ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨j, s⟩
    simp only [aeval_X, AlgHom.comp_apply, rename_X]
  right_inv f := by
    funext j
    apply MvPolynomial.algHom_ext
    intro s
    simp only [AlgHom.comp_apply, rename_X, aeval_X]

/-- The cosimplicial structure is dual to precomposition of the tuple of maps. -/
lemma cechHomEquiv_comp {i j : SimplexCategory} (f : i ⟶ j) {D : Type*}
    [CommRing D] [Algebra k D] (φ : (cech k σ).obj j →ₐ[k] D) :
    cechHomEquiv k σ i D (φ.comp ((cech k σ).map f).hom) =
      cechHomEquiv k σ j D φ ∘ f.toOrderHom := by
  funext l
  apply MvPolynomial.algHom_ext
  intro s
  change φ (rename (Prod.map f.toOrderHom id) (rename (Prod.mk l) (X s))) =
    φ (rename (Prod.mk (f.toOrderHom l)) (X s))
  rw [rename_X, rename_X, rename_X]
  rfl

/-- The endomorphism raising each variable to the `p`-th power, fixing coefficients. -/
@[expose] def cechExpand (p : ℕ) : cech k σ ⟶ cech k σ where
  app _ := CommAlgCat.ofHom (expand p)
  naturality i j f := by
    apply CommAlgCat.hom_ext
    exact (rename_comp_expand p (Prod.map f.toOrderHom id)).symm

variable {k σ}

lemma cechExpand_app (p : ℕ) (i : SimplexCategory)
    (x : MvPolynomial (Fin (i.len + 1) × σ) k) :
    ((cechExpand k σ p).app i).hom x = expand p x := rfl

/-- In the polynomial coordinates on the Frobenius twist the relative Frobenius
sends `a ⊗ x` to `a • x ^ p`. No perfectness assumption on the base is used. -/
lemma expand_frobenius_tmul (p : ℕ) [ExpChar k p] (a : k) (x : MvPolynomial σ k) :
    expand p (@algebraTensorAlgEquiv k _ σ k _ (frobenius k p).toAlgebra
      (@TensorProduct.tmul k _ k _ _ _ (frobenius k p).toAlgebra.toModule _ a x)) =
      a • x ^ p := by
  rw [@algebraTensorAlgEquiv_tmul k _ σ k _ (frobenius k p).toAlgebra]
  change expand p (a • MvPolynomial.map (frobenius k p) x) = _
  rw [map_smul, ← map_expand, map_frobenius_expand]

open CosimplicialObject

variable (k σ) (p : ℕ) [NeZero p]

/-- The basis over expansion, indexed by a word of finitely supported residues. -/
def cechBasis (n : ℕ) :
    @Module.Basis (Fin (n + 1) → σ →₀ Fin p) ((cech k σ).obj ⦋n⦌) ((cech k σ).obj ⦋n⦌)
      _ _ (moduleVia (cechExpand k σ p) ⦋n⦌) :=
  @Module.Basis.reindex _ _ _ _ _ _ (moduleVia (cechExpand k σ p) ⦋n⦌)
    (TauCeti.MvPolynomial.basisExpand (Fin (n + 1) × σ) k p) Finsupp.vertexEquiv

lemma cechBasis_apply (n : ℕ) (a : Fin (n + 1) → σ →₀ Fin p) :
    cechBasis k σ p n a =
      monomial ((Finsupp.vertexEquiv.symm a).mapRange Fin.val (Fin.val_zero p)) (1 : k) := by
  exact (@Module.Basis.reindex_apply _ _ _ _ _ _ (moduleVia (cechExpand k σ p) ⦋n⦌)
    (TauCeti.MvPolynomial.basisExpand (Fin (n + 1) × σ) k p) Finsupp.vertexEquiv a).trans
      (TauCeti.MvPolynomial.basisExpand_apply (Finsupp.vertexEquiv.symm a))

lemma cechBasis_zero (n : ℕ) : cechBasis k σ p n 0 = 1 := by
  rw [cechBasis_apply, Finsupp.vertexEquiv_symm_zero, Finsupp.mapRange_zero]
  exact C_1

/-- A coface simply inserts the zero residue. -/
lemma cech_δ_basis (n : ℕ) (i : Fin (n + 2)) (a : Fin (n + 1) → σ →₀ Fin p) :
    ((cech k σ).δ i).hom (cechBasis k σ p n a) =
      cechBasis k σ p (n + 1) (i.insertNth 0 a) := by
  change rename (Prod.map i.succAbove id) (cechBasis k σ p n a) = _
  rw [cechBasis_apply, cechBasis_apply, rename_monomial, Finsupp.mapDomain_vertexEquiv_symm]

/-- **Bhatt–Scholze, Lemma 5.4**, in polynomial coordinates on the twist.
The comparison `x ↦ x ⊗ 1` along the relative Frobenius is a quasi-isomorphism for
arbitrary cosimplicial coefficients. In fact any positive expansion works over any base. -/
theorem quasiIso_cechExpand {N : CosimplicialObject (ModuleCat.{max u v} k)}
    [∀ i, Module ((cech k σ).obj i) (N.obj i)]
    [∀ i, IsScalarTower k ((cech k σ).obj i) (N.obj i)]
    (hN : (cech k σ).IsSemilinearOver N) :
    QuasiIso ((alternatingCofaceMapComplex _).map (hN.toBaseChange (cechExpand k σ p))) :=
  hN.quasiIso_toBaseChange _ (cechBasis k σ p) (cech_δ_basis k σ p) (cechBasis_zero k σ p)

end MvPolynomial
