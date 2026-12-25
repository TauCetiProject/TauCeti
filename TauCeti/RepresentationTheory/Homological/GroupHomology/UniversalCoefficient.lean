/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.Algebra.Homology.UniversalCoefficient.Chain
public import TauCeti.RepresentationTheory.Homological.GroupHomology.InhomogeneousChains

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
  algebraic sequence (`groupHomology.homologyToTor_eq_homologyTensorToTor`), and it is natural in
  `A` (`groupHomology.homologyToTor_naturality`).
* `groupHomology.universalCoefficientShortComplexMap`: the morphism of universal coefficient
  sequences induced by a linear map `A ⟶ B`.
* `groupHomology.homologyUniversalCoefficientShortComplexIso`: the isomorphism with the
  algebraic sequence of the chains `C(G; k)`.
* `groupHomology.universalCoefficientShortComplex_shortExact` and
  `groupHomology.universalCoefficientShortComplexSplitting`: the sequence is exact and splits.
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

variable (A : Type u) [AddCommGroup A] [Module k A]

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

variable {k G A} in
/-- The map `Hₙ₊₁(G, A) ⟶ Tor₁(Hₙ(G, k), A)` is natural in `A`. -/
@[reassoc]
theorem homologyToTor_naturality {B : Type u} [AddCommGroup B] [Module k B] (f : A →ₗ[k] B)
    (n : ℕ) :
    map (A := Rep.trivial k G A) (B := Rep.trivial k G B) (MonoidHom.id G)
        ((Rep.trivialFunctor k G).map (ModuleCat.ofHom f)) (n + 1) ≫ homologyToTor k G B n =
      homologyToTor k G A n ≫
        ((Tor (ModuleCat.{u} k) 1).obj (groupHomology (Rep.trivial k G k) n)).map
          (ModuleCat.ofHom f) := by
  have h : chainsMap (A := Rep.trivial k G A) (B := Rep.trivial k G B) (MonoidHom.id G)
          ((Rep.trivialFunctor k G).map (ModuleCat.ofHom f)) ≫ (trivialChainsTensorIso k G B).inv =
      (trivialChainsTensorIso k G A).inv ≫
        (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} k)).map (ModuleCat.ofHom f))
          (ComplexShape.down ℕ)).app (inhomogeneousChains (Rep.trivial k G k)) := by
    rw [Iso.comp_inv_eq, Category.assoc, trivialChainsTensorIso_hom_naturality,
      Iso.inv_hom_id_assoc]
  rw [homologyToTor_eq_homologyTensorToTor, homologyToTor_eq_homologyTensorToTor, Category.assoc]
  -- `groupHomology.map _ _ n` is by definition the map induced by `chainsMap _ _` on homology
  refine (homologyMap_comp_assoc _ _ _ _).symm.trans ?_
  rw [h, homologyMap_comp_assoc]
  exact congrArg (_ ≫ ·) (homologyTensorToTor_naturality_right (ModuleCat.ofHom f) n)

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

section Map

variable {k G A} {B : Type u} [AddCommGroup B] [Module k B] (f : A →ₗ[k] B) (n : ℕ)

/-- **Naturality of the universal coefficient sequence in the coefficients**: a linear map
`f : A ⟶ B` induces a morphism of the universal coefficient short complexes. -/
def universalCoefficientShortComplexMap :
    universalCoefficientShortComplex k G A n ⟶ universalCoefficientShortComplex k G B n where
  τ₁ := groupHomology (Rep.trivial k G k) (n + 1) ◁ ModuleCat.ofHom f
  τ₂ := map (A := Rep.trivial k G A) (B := Rep.trivial k G B) (MonoidHom.id G)
    ((Rep.trivialFunctor k G).map (ModuleCat.ofHom f)) (n + 1)
  τ₃ := ((Tor (ModuleCat.{u} k) 1).obj (groupHomology (Rep.trivial k G k) n)).map
    (ModuleCat.ofHom f)
  comm₁₂ := tensorToHomology_naturality f (n + 1)
  comm₂₃ := homologyToTor_naturality f n

/-- On `Hₙ₊₁(G, k) ⊗ A`, the morphism of universal coefficient sequences is `Hₙ₊₁(G, k) ⊗ f`. -/
@[simp]
lemma universalCoefficientShortComplexMap_τ₁ :
    (universalCoefficientShortComplexMap (G := G) f n).τ₁ =
      groupHomology (Rep.trivial k G k) (n + 1) ◁ ModuleCat.ofHom f :=
  (rfl)

/-- On `Hₙ₊₁(G, A)`, the morphism of universal coefficient sequences is the map induced by `f`. -/
@[simp]
lemma universalCoefficientShortComplexMap_τ₂ :
    (universalCoefficientShortComplexMap (G := G) f n).τ₂ =
      map (A := Rep.trivial k G A) (B := Rep.trivial k G B) (MonoidHom.id G)
        ((Rep.trivialFunctor k G).map (ModuleCat.ofHom f)) (n + 1) :=
  (rfl)

/-- On `Tor₁(Hₙ(G, k), A)`, the morphism of universal coefficient sequences is
`Tor₁(Hₙ(G, k), f)`. -/
@[simp]
lemma universalCoefficientShortComplexMap_τ₃ :
    (universalCoefficientShortComplexMap (G := G) f n).τ₃ =
      ((Tor (ModuleCat.{u} k) 1).obj (groupHomology (Rep.trivial k G k) n)).map
        (ModuleCat.ofHom f) :=
  (rfl)

end Map

/-- The universal coefficient short complex
`HomologicalComplex.homologyUniversalCoefficientShortComplex` of the chains `C(G; k)` is isomorphic
to that of `G`, through `groupHomology.trivialChainsTensorIso`. -/
def homologyUniversalCoefficientShortComplexIso (n : ℕ) :
    homologyUniversalCoefficientShortComplex (inhomogeneousChains (Rep.trivial k G k))
        (ModuleCat.of k A) n ≅
      universalCoefficientShortComplex k G A n :=
  ShortComplex.isoMk (Iso.refl _) (homologyMapIso (trivialChainsTensorIso k G A) (n + 1))
    (Iso.refl _) (Category.id_comp _)
    ((Iso.hom_inv_id_assoc (homologyMapIso (trivialChainsTensorIso k G A) (n + 1)) _).trans
      (Category.comp_id _).symm)

/-- On `Hₙ₊₁(G, k) ⊗ A`, `groupHomology.homologyUniversalCoefficientShortComplexIso` is the
identity. -/
@[simp]
lemma homologyUniversalCoefficientShortComplexIso_hom_τ₁ (n : ℕ) :
    (homologyUniversalCoefficientShortComplexIso k G A n).hom.τ₁ = 𝟙 _ :=
  (rfl)

/-- On the middle terms, `groupHomology.homologyUniversalCoefficientShortComplexIso` is induced by
`groupHomology.trivialChainsTensorIso`. -/
@[simp]
lemma homologyUniversalCoefficientShortComplexIso_hom_τ₂ (n : ℕ) :
    (homologyUniversalCoefficientShortComplexIso k G A n).hom.τ₂ =
      homologyMap (trivialChainsTensorIso k G A).hom (n + 1) :=
  (rfl)

/-- On `Tor₁(Hₙ(G, k), A)`, `groupHomology.homologyUniversalCoefficientShortComplexIso` is the
identity. -/
@[simp]
lemma homologyUniversalCoefficientShortComplexIso_hom_τ₃ (n : ℕ) :
    (homologyUniversalCoefficientShortComplexIso k G A n).hom.τ₃ = 𝟙 _ :=
  (rfl)

/-- **The universal coefficient theorem for group homology**: if every `k`-module has projective
dimension at most one and `G` acts trivially on `A`, then
`0 ⟶ Hₙ₊₁(G, k) ⊗ A ⟶ Hₙ₊₁(G, A) ⟶ Tor₁(Hₙ(G, k), A) ⟶ 0` is exact. It splits by
`groupHomology.universalCoefficientShortComplexSplitting`. -/
theorem universalCoefficientShortComplex_shortExact (n : ℕ) :
    (universalCoefficientShortComplex k G A n).ShortExact :=
  ShortComplex.shortExact_of_iso (homologyUniversalCoefficientShortComplexIso k G A n)
    (homologyUniversalCoefficientShortComplex_shortExact (inhomogeneousChains (Rep.trivial k G k))
      (ModuleCat.of k A) n)

/-- **The universal coefficient sequence for group homology splits.** The splitting is built from
chosen splittings of the cycles of `C(G; k)` and need not be natural. -/
def universalCoefficientShortComplexSplitting (n : ℕ) :
    (universalCoefficientShortComplex k G A n).Splitting :=
  (homologyUniversalCoefficientShortComplexSplitting (inhomogeneousChains (Rep.trivial k G k))
    (ModuleCat.of k A) n).ofIso (homologyUniversalCoefficientShortComplexIso k G A n)

/-- The hypothesis on projective dimension holds for `k = ℤ`, by instance search. -/
example (G A : Type) [Group G] [AddCommGroup A] (n : ℕ) :
    (universalCoefficientShortComplex ℤ G A n).ShortExact :=
  universalCoefficientShortComplex_shortExact ℤ G A n

end Hereditary

end groupHomology
