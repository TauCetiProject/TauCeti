/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.Algebra.Homology.UniversalCoefficient.Chain
public import TauCeti.RepresentationTheory.Rep.Trivial
import TauCeti.RepresentationTheory.Homological.GroupHomology.InhomogeneousChains

/-!
# The universal coefficient sequence for group homology

Let `G` be a group, `k` a commutative ring and `A` a `k`-module with trivial action of `G`. Suppose
that every `k`-module has projective dimension at most one, for example that `k` is a principal
ideal domain (`ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing`). Then

`0 ⟶ Hₙ₊₁(G, k) ⊗ A ⟶ Hₙ₊₁(G, A) ⟶ Tor₁(Hₙ(G, k), A) ⟶ 0`

is exact and splits. The splitting depends on choices.

The inhomogeneous chains `C(G; k)` are free `k`-modules, and the inhomogeneous chains with values in
`A` are `C(G; k) ⊗ A` (`groupHomology.trivialChainsTensorIso`). The sequence is the algebraic
universal coefficient sequence of `TauCeti.Algebra.Homology.UniversalCoefficient.Chain` for this
complex. Two statements hold over every commutative ring `k`: the first map is an isomorphism in
degree `0`, and it is an isomorphism in all degrees when `A` is flat.

## Main declarations

* `groupHomology.trivialChainsTensorIso`: the isomorphism `C(G; k) ⊗ A ≅ C(G; A)`.
* `groupHomology.tensorToHomology`: the map `Hₙ(G, k) ⊗ A ⟶ Hₙ(G, A)`. It sends `x ⊗ a` to the image
  of `x` under the map of coefficients `r ↦ r • a` (`groupHomology.tensorToHomology_tmul`), and it
  is natural in `A` (`groupHomology.tensorToHomology_naturality`). It is the map of the algebraic
  sequence (`groupHomology.tensorToHomology_eq_homologyTensorToHomology`).
* `groupHomology.homologyToTor`: the map `Hₙ₊₁(G, A) ⟶ Tor₁(Hₙ(G, k), A)`. It is the map of the
  algebraic sequence (`groupHomology.homologyToTor_eq_homologyTensorToTor`).
* `groupHomology.universalCoefficient_homology` and `groupHomology.universalCoefficientSplitting`:
  the sequence is exact and splits.
* `groupHomology.isIso_tensorToHomology_zero` and `groupHomology.isIso_tensorToHomology_of_flat`:
  the two cases in which `Hₙ(G, k) ⊗ A ⟶ Hₙ(G, A)` is an isomorphism.

## References

* C. Löh, *Group Cohomology*, lecture notes (2019), Corollary 3.2.20 and Corollary 3.2.21.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Theorem 3.6.2.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

open scoped TensorProduct

universe u

variable (k G : Type u) [CommRing k] [Group G]

namespace groupHomology

section

variable {k} {A : Type u} [AddCommGroup A] [Module k A]

open scoped Classical in
variable (k A) in
/-- The isomorphism `(Gⁿ →₀ k) ⊗ A ≃ (Gⁿ →₀ A)`. -/
private def chainsTensorLEquiv (n : ℕ) : ((Fin n → G) →₀ k) ⊗[k] A ≃ₗ[k] ((Fin n → G) →₀ A) :=
  TensorProduct.finsuppScalarLeft k A (Fin n → G)

/-- The isomorphism `(Gⁿ →₀ k) ⊗ A ≃ (Gⁿ →₀ A)` sends `c ⊗ a` to the image of `c` under
`r ↦ r • a`. -/
private lemma chainsTensorLEquiv_tmul (n : ℕ) (c : (Fin n → G) →₀ k) (a : A) :
    chainsTensorLEquiv k G A n (c ⊗ₜ[k] a) =
      (chainsMap (A := Rep.trivial k G k) (B := Rep.trivial k G A) (MonoidHom.id G)
        (Rep.trivialToSpanSingleton G a)).f n c := by
  classical
  -- in the coordinate `i` both sides are `c i • a`
  refine Finsupp.ext fun i ↦ (TensorProduct.finsuppScalarLeft_apply_tmul_apply c a i).trans ?_
  exact (congrArg (fun F : ((Fin n → G) →₀ k) →ₗ[k] ((Fin n → G) →₀ A) ↦ F c i)
    (chainsMap_id_f_hom_eq_mapRange (A := Rep.trivial k G k) (B := Rep.trivial k G A) n
      (Rep.trivialToSpanSingleton G a))).symm

variable (A)

/-- The isomorphisms `(Gⁿ →₀ k) ⊗ A ≃ (Gⁿ →₀ A)` commute with the differentials. -/
private lemma chainsTensorLEquiv_comp_d (n : ℕ) :
    (chainsTensorLEquiv k G A (n + 1)).toModuleIso.hom ≫
        (inhomogeneousChains (Rep.trivial k G A)).d (n + 1) n =
      ((inhomogeneousChains (Rep.trivial k G k)).d (n + 1) n ▷ ModuleCat.of k A) ≫
        (chainsTensorLEquiv k G A n).toModuleIso.hom := by
  refine ModuleCat.hom_ext <| TensorProduct.ext' (M := (Fin (n + 1) → G) →₀ k) (N := A)
    fun c a ↦ ?_
  -- For fixed `a`, both sides are the chain map induced by `r ↦ r • a`. The value of a composite on
  -- `c ⊗ₜ a` and the rule `(g ▷ A) (c ⊗ₜ a) = g c ⊗ₜ a`, which is
  -- `ModuleCat.MonoidalCategory.whiskerRight_apply`, hold by definition. A rewrite does not match
  -- them, because the terms of `inhomogeneousChains` are the modules `(Fin n → G) →₀ k` only after
  -- unfolding.
  refine (congrArg ((inhomogeneousChains (Rep.trivial k G A)).d (n + 1) n)
    (chainsTensorLEquiv_tmul G (n + 1) c a)).trans ?_
  exact (ConcreteCategory.congr_hom ((chainsMap (A := Rep.trivial k G k)
    (B := Rep.trivial k G A) (MonoidHom.id G) (Rep.trivialToSpanSingleton G a)).comm (n + 1) n)
      c).trans (chainsTensorLEquiv_tmul G n _ a).symm

variable (k)

/-- **Chains with trivial coefficients**: the inhomogeneous chains with values in a module `A` with
trivial action are `C(G; k) ⊗ A`. -/
def trivialChainsTensorIso :
    ((tensorRight (ModuleCat.of k A)).mapHomologicalComplex _).obj
        (inhomogeneousChains (Rep.trivial k G k)) ≅
      inhomogeneousChains (Rep.trivial k G A) :=
  Hom.isoOfComponents (fun n ↦ (chainsTensorLEquiv k G A n).toModuleIso) <| by
    rintro _ n rfl
    exact chainsTensorLEquiv_comp_d G A n

variable {k A}

/-- The chain `c ⊗ a` corresponds to the image of the chain `c` under `r ↦ r • a`. -/
theorem trivialChainsTensorIso_hom_f_tmul (n : ℕ) (c : (Fin n → G) →₀ k) (a : A) :
    (trivialChainsTensorIso k G A).hom.f n (c ⊗ₜ[k] a) =
      (chainsMap (A := Rep.trivial k G k) (B := Rep.trivial k G A) (MonoidHom.id G)
        (Rep.trivialToSpanSingleton G a)).f n c :=
  chainsTensorLEquiv_tmul G n c a

/-- The isomorphism `C(G; k) ⊗ A ≅ C(G; A)` is natural in `A`. -/
@[reassoc]
theorem trivialChainsTensorIso_hom_naturality {B : Type u} [AddCommGroup B] [Module k B]
    (f : A →ₗ[k] B) :
    (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} k)).map (ModuleCat.ofHom f))
        (ComplexShape.down ℕ)).app (inhomogeneousChains (Rep.trivial k G k)) ≫
          (trivialChainsTensorIso k G B).hom =
      (trivialChainsTensorIso k G A).hom ≫
        chainsMap (A := Rep.trivial k G A) (B := Rep.trivial k G B) (MonoidHom.id G)
          ((Rep.trivialFunctor k G).map (ModuleCat.ofHom f)) := by
  refine hom_ext _ _ fun n ↦ ModuleCat.hom_ext <|
    TensorProduct.ext' (M := (Fin n → G) →₀ k) (N := A) fun c a ↦ ?_
  have h : chainsMap (A := Rep.trivial k G k) (B := Rep.trivial k G B) (MonoidHom.id G)
        (Rep.trivialToSpanSingleton G (f a)) =
      chainsMap (A := Rep.trivial k G k) (B := Rep.trivial k G A) (MonoidHom.id G)
          (Rep.trivialToSpanSingleton G a) ≫
        chainsMap (A := Rep.trivial k G A) (B := Rep.trivial k G B) (MonoidHom.id G)
          ((Rep.trivialFunctor k G).map (ModuleCat.ofHom f)) :=
    (congrArg (fun φ : Rep.trivial k G k ⟶ Rep.trivial k G B ↦
      chainsMap (A := Rep.trivial k G k) (B := Rep.trivial k G B) (MonoidHom.id G) φ)
        (Rep.trivialToSpanSingleton_map G f a)).trans (chainsMap_id_comp _ _)
  -- The left side is the value on `c ⊗ₜ f a` by the definition of a composite and by
  -- `ModuleCat.MonoidalCategory.whiskerLeft_apply`.
  refine (trivialChainsTensorIso_hom_f_tmul G n c (f a)).trans ?_
  refine (ConcreteCategory.congr_hom (congr_hom h n) c).trans ?_
  exact (congrArg ((chainsMap (A := Rep.trivial k G A) (B := Rep.trivial k G B) (MonoidHom.id G)
    ((Rep.trivialFunctor k G).map (ModuleCat.ofHom f))).f n)
      (trivialChainsTensorIso_hom_f_tmul G n c a)).symm

variable (k A)

/-- The map `Hₙ(G, k) ⊗ A ⟶ Hₙ(G, A)` of the universal coefficient sequence. It sends `x ⊗ a` to the
image of `x` under `r ↦ r • a`; see `groupHomology.tensorToHomology_tmul`. -/
def tensorToHomology (n : ℕ) :
    groupHomology (Rep.trivial k G k) n ⊗ ModuleCat.of k A ⟶
      groupHomology (Rep.trivial k G A) n :=
  homologyTensorToHomology (inhomogeneousChains (Rep.trivial k G k)) (ModuleCat.of k A) n ≫
    homologyMap (trivialChainsTensorIso k G A).hom n

/-- The map `groupHomology.tensorToHomology` is the map
`HomologicalComplex.homologyTensorToHomology` of the chains `C(G; k)`, under the identification
`groupHomology.trivialChainsTensorIso`. -/
theorem tensorToHomology_eq_homologyTensorToHomology (n : ℕ) :
    tensorToHomology k G A n =
      homologyTensorToHomology (inhomogeneousChains (Rep.trivial k G k)) (ModuleCat.of k A) n ≫
        homologyMap (trivialChainsTensorIso k G A).hom n :=
  (rfl)

variable {k G A}

/-- The class `x ⊗ a` goes to the image of `x` under the map of coefficients `r ↦ r • a`. -/
@[simp]
theorem tensorToHomology_tmul (n : ℕ) (x : groupHomology (Rep.trivial k G k) n) (a : A) :
    tensorToHomology k G A n (x ⊗ₜ[k] a) =
      map (A := Rep.trivial k G k) (B := Rep.trivial k G A) (MonoidHom.id G)
        (Rep.trivialToSpanSingleton G a) n x :=
  homologyMap_homologyTensorToHomology_tmul (M := ModuleCat.of k A)
    (trivialChainsTensorIso k G A).hom
    (chainsMap (A := Rep.trivial k G k) (B := Rep.trivial k G A) (MonoidHom.id G)
      (Rep.trivialToSpanSingleton G a)) n a
    (fun c ↦ trivialChainsTensorIso_hom_f_tmul G n c a) x

/-- The map `Hₙ(G, k) ⊗ A ⟶ Hₙ(G, A)` is natural in `A`. -/
@[reassoc]
theorem tensorToHomology_naturality {B : Type u} [AddCommGroup B] [Module k B] (f : A →ₗ[k] B)
    (n : ℕ) :
    (groupHomology (Rep.trivial k G k) n ◁ ModuleCat.ofHom f) ≫ tensorToHomology k G B n =
      tensorToHomology k G A n ≫
        map (A := Rep.trivial k G A) (B := Rep.trivial k G B) (MonoidHom.id G)
          ((Rep.trivialFunctor k G).map (ModuleCat.ofHom f)) n := by
  have h : homologyMap ((NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} k)).map
          (ModuleCat.ofHom f)) (ComplexShape.down ℕ)).app
            (inhomogeneousChains (Rep.trivial k G k))) n ≫
        homologyMap (trivialChainsTensorIso k G B).hom n =
      homologyMap (trivialChainsTensorIso k G A).hom n ≫
        homologyMap (chainsMap (A := Rep.trivial k G A) (B := Rep.trivial k G B) (MonoidHom.id G)
          ((Rep.trivialFunctor k G).map (ModuleCat.ofHom f))) n := by
    rw [← homologyMap_comp, trivialChainsTensorIso_hom_naturality, homologyMap_comp]
  rw [tensorToHomology_eq_homologyTensorToHomology, tensorToHomology_eq_homologyTensorToHomology]
  -- `groupHomology _ n` is by definition the homology of `inhomogeneousChains _`
  exact (homologyTensorToHomology_naturality_right_assoc _ (ModuleCat.ofHom f) n _).trans
    ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)

/-- **Degree zero**: over every commutative ring, `H₀(G, k) ⊗ A ⟶ H₀(G, A)` is an isomorphism. -/
instance isIso_tensorToHomology_zero : IsIso (tensorToHomology k G A 0) := by
  have := isIso_homologyTensorToHomology_of_d_eq_zero
    (inhomogeneousChains (Rep.trivial k G k)) (ModuleCat.of k A) 0 (shape _ _ _ (by simp))
  rw [tensorToHomology_eq_homologyTensorToHomology]
  infer_instance

/-- **Flat coefficients**: over every commutative ring, if `A` is a flat module, then
`Hₙ(G, k) ⊗ A ⟶ Hₙ(G, A)` is an isomorphism in every degree. -/
instance isIso_tensorToHomology_of_flat [Module.Flat k A] (n : ℕ) :
    IsIso (tensorToHomology k G A n) := by
  have : Module.Flat k (ModuleCat.of k A) := ‹Module.Flat k A›
  have := isIso_homologyTensorToHomology_of_flat
    (inhomogeneousChains (Rep.trivial k G k)) (ModuleCat.of k A) n
  rw [tensorToHomology_eq_homologyTensorToHomology]
  infer_instance

end

section Hereditary

variable (A : Type u) [AddCommGroup A] [Module k A]
  [∀ V : ModuleCat.{u} k, HasProjectiveDimensionLE V 1]

/-- The map `Hₙ₊₁(G, A) ⟶ Tor₁(Hₙ(G, k), A)` of the universal coefficient sequence: the map
`HomologicalComplex.homologyTensorToTor` for the inhomogeneous chains. -/
def homologyToTor (n : ℕ) :
    groupHomology (Rep.trivial k G A) (n + 1) ⟶
      ((Tor (ModuleCat.{u} k) 1).obj (groupHomology (Rep.trivial k G k) n)).obj
        (ModuleCat.of k A) :=
  homologyMap (trivialChainsTensorIso k G A).inv (n + 1) ≫
    homologyTensorToTor (inhomogeneousChains (Rep.trivial k G k)) (ModuleCat.of k A) n

/-- The map `groupHomology.homologyToTor` is the map `HomologicalComplex.homologyTensorToTor` of the
chains `C(G; k)`, under the identification `groupHomology.trivialChainsTensorIso`. -/
theorem homologyToTor_eq_homologyTensorToTor (n : ℕ) :
    homologyToTor k G A n = homologyMap (trivialChainsTensorIso k G A).inv (n + 1) ≫
      homologyTensorToTor (inhomogeneousChains (Rep.trivial k G k)) (ModuleCat.of k A) n :=
  (rfl)

/-- The composite `Hₙ₊₁(G, k) ⊗ A ⟶ Hₙ₊₁(G, A) ⟶ Tor₁(Hₙ(G, k), A)` is zero. -/
@[reassoc (attr := simp)]
theorem tensorToHomology_homologyToTor (n : ℕ) :
    tensorToHomology k G A (n + 1) ≫ homologyToTor k G A n = 0 := by
  have h : homologyMap (trivialChainsTensorIso k G A).hom (n + 1) ≫
      homologyMap (trivialChainsTensorIso k G A).inv (n + 1) = 𝟙 _ :=
    (homologyMapIso (trivialChainsTensorIso k G A) (n + 1)).hom_inv_id
  rw [tensorToHomology_eq_homologyTensorToHomology, homologyToTor_eq_homologyTensorToTor]
  simp [reassoc_of% h]

/-- **The universal coefficient short complex**
`Hₙ₊₁(G, k) ⊗ A ⟶ Hₙ₊₁(G, A) ⟶ Tor₁(Hₙ(G, k), A)`. -/
abbrev universalCoefficientShortComplex (n : ℕ) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk _ _ (tensorToHomology_homologyToTor k G A n)

/-- The universal coefficient short complex of the chains `C(G; k)` is that of `G`. -/
private def tensorShortComplexIso (n : ℕ) :
    homologyTensorShortComplex (inhomogeneousChains (Rep.trivial k G k)) (ModuleCat.of k A) n ≅
      universalCoefficientShortComplex k G A n :=
  ShortComplex.isoMk (Iso.refl _) (homologyMapIso (trivialChainsTensorIso k G A) (n + 1))
    (Iso.refl _) (Category.id_comp _)
    ((Iso.hom_inv_id_assoc (homologyMapIso (trivialChainsTensorIso k G A) (n + 1)) _).trans
      (Category.comp_id _).symm)

/-- **The universal coefficient theorem for group homology**: if every `k`-module has projective
dimension at most one and `G` acts trivially on `A`, then
`0 ⟶ Hₙ₊₁(G, k) ⊗ A ⟶ Hₙ₊₁(G, A) ⟶ Tor₁(Hₙ(G, k), A) ⟶ 0` is exact. It splits by
`groupHomology.universalCoefficientSplitting`. -/
theorem universalCoefficient_homology (n : ℕ) :
    (universalCoefficientShortComplex k G A n).ShortExact :=
  ShortComplex.shortExact_of_iso (tensorShortComplexIso k G A n)
    (homologyTensorShortComplex_shortExact (inhomogeneousChains (Rep.trivial k G k))
      (ModuleCat.of k A) n)

/-- **The universal coefficient sequence for group homology splits.** The splitting is built from
chosen splittings of the cycles of `C(G; k)` and need not be natural. -/
def universalCoefficientSplitting (n : ℕ) :
    (universalCoefficientShortComplex k G A n).Splitting :=
  (homologyTensorShortComplexSplitting (inhomogeneousChains (Rep.trivial k G k))
    (ModuleCat.of k A) n).ofIso (tensorShortComplexIso k G A n)

/-- The hypothesis on projective dimension holds for `k = ℤ`, by instance search. -/
example (G A : Type) [Group G] [AddCommGroup A] (n : ℕ) :
    (universalCoefficientShortComplex ℤ G A n).ShortExact :=
  universalCoefficient_homology ℤ G A n

end Hereditary

end groupHomology
