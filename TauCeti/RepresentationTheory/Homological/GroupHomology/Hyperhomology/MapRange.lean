/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Configuration
import TauCeti.Algebra.Homology.TotalComplex.RowAugmentation.MapRange

/-!
# Classes of group homology which come from a map of groups

Let `H` act on an infinite set `X`. As the complex `C_*(X)` of ordered configurations resolves `k`,
the homology `H_n(H, k)` is the hyperhomology `H_n(H; C_*(X))`, which maps to the homology of the
coinvariants `C_*(X)_H`. This file gives a condition under which every class in the kernel of this
map comes from `H_n(G, k)`, for a homomorphism `φ : G →* H`. It uses an injection `i : P → X`
equivariant along `φ`, where `P` is typically a small set, such as a finite orbit of a subgroup `G`.

The condition concerns the first page `E¹_(p,q) = H_q(H, C_p(X))` of the spectral sequence of
hyperhomology. A class which vanishes in the coinvariants, the row `q = 0`, has a representative
without a component in that row. If the rows `q > 0` are exact at the columns `p ≥ 2`, the
representative can be moved into the columns `0` and `1`. These two columns may then be compared
with those of the complex `C_*(P)` for the group `G`. That complex need not resolve `k`: its
augmentation suffices to pass from its hyperhomology to `H_n(G, k)`.

If the rows `q > 0` are exact at the column `1` as well, the representative can be moved into the
column `0`, and only this column has to be compared. Here `P` may be a single point fixed by `G`.

## Main results

* `MonoidHom.mem_range_groupHyperhomologyMap_of_groupHyperhomologyToCoinvariants_eq_zero`: the
  statement for the hyperhomology of arbitrary complexes of representations.
* `TauCeti.configurationComplex.mem_range_groupHomologyMap_of_groupHomologyToCoinvariants_eq_zero`:
  the statement for the homology of the groups, through complexes of ordered configurations.
* `MonoidHom.mem_range_groupHyperhomologyMap_of_epi_map_zero` and
  `TauCeti.configurationComplex.mem_range_groupHomologyMap_of_epi_map_configurationMap_one`: the
  variants in which only the terms in degree `0` are compared.

## References

* A. A. Suslin, *K₃ of a field and the Bloch group*, Proc. Steklov Inst. Math. 183 (1991),
  217–239, Section 2, where the method is applied to `GL₂(F)` and its monomial matrices.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Section VII.5, for the spectral sequence of hyperhomology.
-/

public section

open CategoryTheory HomologicalComplex

universe u

variable {k G H : Type u} [CommRing k] [Group G] [Group H]
  {C : ChainComplex (Rep.{u} k G) ℕ} {D : ChainComplex (Rep.{u} k H) ℕ}

namespace MonoidHom

/-- The map induced by `φ` on the homology of a column of the bicomplex of group hyperhomology, read
as a map of group homology. -/
private lemma homologyMap_groupHyperhomologyBicomplexMap_f_eq (f : G →* H)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) (p q : ℕ) :
    homologyMap ((f.groupHyperhomologyBicomplexMap φ).f p) q =
      (C.groupHyperhomologyBicomplexColumnHomologyIso p q).hom ≫ groupHomology.map f (φ.f p) q ≫
        (D.groupHyperhomologyBicomplexColumnHomologyIso p q).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact f.homologyMap_groupHyperhomologyBicomplexMap_f φ p q

/-- Exactness of the maps induced on group homology by the differentials of `D` is exactness of the
homology of the columns of the bicomplex of group hyperhomology. -/
private lemma exact_homologyMap_groupHyperhomologyBicomplex_d {p q : ℕ}
    (h : Function.Exact (groupHomology.map (MonoidHom.id H) (D.d (p + 2) (p + 1)) q).hom
      (groupHomology.map (MonoidHom.id H) (D.d (p + 1) p) q).hom) :
    Function.Exact (homologyMap (D.groupHyperhomologyBicomplex.d (p + 2) (p + 1)) q).hom
      (homologyMap (D.groupHyperhomologyBicomplex.d (p + 1) p) q).hom :=
  (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := (D.groupHyperhomologyBicomplexColumnHomologyIso (p + 2) q).toLinearEquiv)
    (e₂ := (D.groupHyperhomologyBicomplexColumnHomologyIso (p + 1) q).toLinearEquiv)
    (e₃ := (D.groupHyperhomologyBicomplexColumnHomologyIso p q).toLinearEquiv)
    (congrArg ModuleCat.Hom.hom (D.homologyMap_groupHyperhomologyBicomplex_d ..).symm)
    (congrArg ModuleCat.Hom.hom (D.homologyMap_groupHyperhomologyBicomplex_d ..).symm)).1 h

/-- **Classes of group hyperhomology which come from a map of groups.** Let `f : G →* H` be a
homomorphism and `φ : C ⟶ D` a map, along `f`, of complexes of representations of `G` and `H`. A
class of `H_(n+1)(H; D)` whose image in the homology of the coinvariants of `D` vanishes comes from
`H_(n+1)(G; C)`, provided that

* `H_q(H, D_(p+1)) ⟶ H_q(H, D_p) ⟶ H_q(H, D_(p-1))` is exact for `p + q = n + 1` with `p ≥ 2` and
  `q ≥ 1`;
* `H_n(G, C_1) ⟶ H_n(H, D_1)` and `H_(n+1)(G, C_0) ⟶ H_(n+1)(H, D_0)` are epimorphisms, and
  `H_n(G, C_0) ⟶ H_n(H, D_0)` is a monomorphism.

There is no condition on the terms of `C` in the degrees above `1`. -/
theorem mem_range_groupHyperhomologyMap_of_groupHyperhomologyToCoinvariants_eq_zero (f : G →* H)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) {n : ℕ}
    (hrow : ∀ p q, p + q + 2 = n → Function.Exact
      (groupHomology.map (MonoidHom.id H) (D.d (p + 3) (p + 2)) (q + 1)).hom
      (groupHomology.map (MonoidHom.id H) (D.d (p + 2) (p + 1)) (q + 1)).hom)
    (h₁ : Epi (groupHomology.map f (φ.f 1) n)) (h₀ : Mono (groupHomology.map f (φ.f 0) n))
    (h₀' : Epi (groupHomology.map f (φ.f 0) (n + 1))) {y : D.groupHyperhomology (n + 1)}
    (hy : D.groupHyperhomologyToCoinvariants (n + 1) y = 0) :
    y ∈ LinearMap.range (f.groupHyperhomologyMap φ (n + 1)).hom := by
  rw [groupHyperhomologyToCoinvariants_def] at hy
  rw [groupHyperhomologyMap_def]
  refine
    HomologicalComplex₂.mem_range_homologyMap_total_map_of_homologyMap_totalRowAugmentation_eq_zero
    _ _ _ D.exact_d_groupHyperhomologyRowAugmentation
    D.groupHyperhomologyRowAugmentation_f_surjective (fun p q h ↦ ?_) ?_ ?_ ?_ hy
  · exact exact_homologyMap_groupHyperhomologyBicomplex_d (hrow p q h)
  · refine (ModuleCat.epi_iff_surjective _).1 ?_
    rw [homologyMap_groupHyperhomologyBicomplexMap_f_eq]
    infer_instance
  · refine (ModuleCat.mono_iff_injective _).1 ?_
    rw [homologyMap_groupHyperhomologyBicomplexMap_f_eq]
    infer_instance
  · refine (ModuleCat.epi_iff_surjective _).1 ?_
    rw [homologyMap_groupHyperhomologyBicomplexMap_f_eq]
    infer_instance

/-- **Classes of group hyperhomology which come from the term in degree `0`.** Let `f : G →* H` be a
homomorphism and `φ : C ⟶ D` a map, along `f`, of complexes of representations of `G` and `H`. A
class of `H_(n+1)(H; D)` whose image in the homology of the coinvariants of `D` vanishes comes from
`H_(n+1)(G; C)`, provided that

* `H_q(H, D_(p+1)) ⟶ H_q(H, D_p) ⟶ H_q(H, D_(p-1))` is exact for `p + q = n + 1` with `p ≥ 1` and
  `q ≥ 1`;
* `H_(n+1)(G, C_0) ⟶ H_(n+1)(H, D_0)` is an epimorphism. -/
theorem mem_range_groupHyperhomologyMap_of_epi_map_zero (f : G →* H)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) {n : ℕ}
    (hrow : ∀ p q, p + q + 1 = n → Function.Exact
      (groupHomology.map (MonoidHom.id H) (D.d (p + 2) (p + 1)) (q + 1)).hom
      (groupHomology.map (MonoidHom.id H) (D.d (p + 1) p) (q + 1)).hom)
    (h₀ : Epi (groupHomology.map f (φ.f 0) (n + 1))) {y : D.groupHyperhomology (n + 1)}
    (hy : D.groupHyperhomologyToCoinvariants (n + 1) y = 0) :
    y ∈ LinearMap.range (f.groupHyperhomologyMap φ (n + 1)).hom := by
  rw [groupHyperhomologyToCoinvariants_def] at hy
  rw [groupHyperhomologyMap_def]
  refine HomologicalComplex₂.mem_range_homologyMap_total_map_of_surjective_column_zero _ _ _
    D.exact_d_groupHyperhomologyRowAugmentation D.groupHyperhomologyRowAugmentation_f_surjective
    (fun p q h ↦ exact_homologyMap_groupHyperhomologyBicomplex_d (hrow p q h))
    ((ModuleCat.epi_iff_surjective _).1 ?_) hy
  rw [homologyMap_groupHyperhomologyBicomplexMap_f_eq]
  infer_instance

end MonoidHom

namespace TauCeti.configurationComplex

section Exact

variable (k H) {X : Type u} [MulAction H X]

/-- Exactness of the maps `homologyDifferential` is exactness of the maps induced by the
differentials of the complex of ordered configurations. -/
private lemma exact_map_d {n q : ℕ}
    (h : Function.Exact (homologyDifferential k H X (n + 2) q).hom
      (homologyDifferential k H X (n + 1) q).hom) :
    Function.Exact
      (groupHomology.map (MonoidHom.id H) ((configurationComplex k H X).d (n + 2) (n + 1)) q).hom
      (groupHomology.map (MonoidHom.id H) ((configurationComplex k H X).d (n + 1) n) q).hom := by
  let e (r : ℕ) : groupHomology (Rep.ofMulAction k H (Fin (r + 1) ↪ X)) q ≅
      groupHomology ((configurationComplex k H X).X r) q :=
    eqToIso (congrArg (groupHomology · q) (configurationComplex_X k H X r).symm)
  have hd (r : ℕ) : (e (r + 1)).hom ≫
      groupHomology.map (MonoidHom.id H) ((configurationComplex k H X).d (r + 1) r) q =
        homologyDifferential k H X (r + 1) q ≫ (e r).hom := by
    rw [groupHomologyMap_configurationComplex_d]
    simp [e]
  exact (Function.Exact.iff_of_ladder_linearEquiv (e₁ := (e (n + 2)).toLinearEquiv)
    (e₂ := (e (n + 1)).toLinearEquiv) (e₃ := (e n).toLinearEquiv)
    (congrArg ModuleCat.Hom.hom (hd (n + 1))) (congrArg ModuleCat.Hom.hom (hd n))).2 h

end Exact

variable {P X : Type u} [MulAction G P] [MulAction H X] {φ : G →* H}

/-- To see that the classes of `H_n(H, k)` which vanish in the coinvariants come from `H_n(G, k)`,
it suffices to see this in the hyperhomology of the complexes of ordered configurations. -/
private lemma mem_range_groupHomologyMap_of_forall_mem_range [Infinite X] (i : P →ₑ[φ] X)
    (hi : Function.Injective i) {n : ℕ}
    (h : ∀ z, (configurationComplex k H X).groupHyperhomologyToCoinvariants n z = 0 →
      z ∈ LinearMap.range (φ.groupHyperhomologyMap (configurationComplex.map k i hi) n).hom)
    {y : groupHomology (Rep.trivial k H k) n} (hy : groupHomologyToCoinvariants k H X n y = 0) :
    y ∈ LinearMap.range (groupHomology.map φ (𝟙 (Rep.trivial k G k)) n).hom := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective
    (groupHyperhomologyAugmentation k H X n)).1 inferInstance y
  rw [groupHyperhomologyAugmentation_comp_groupHomologyToCoinvariants_apply] at hy
  obtain ⟨z, rfl⟩ := h y hy
  exact ⟨_, (ConcreteCategory.congr_hom
    (groupHyperhomologyMap_comp_groupHyperhomologyAugmentation i hi n) z).symm⟩

/-- **Classes of group homology which come from a map of groups.** Let `H` act on an infinite set
`X`, let `φ : G →* H` be a homomorphism and `i : P → X` an injection equivariant along `φ`. A class
of `H_(n+1)(H, k)` whose image in the homology of the ordered configurations of `X` modulo `H`
vanishes comes from `H_(n+1)(G, k)`, provided that, for the representations `C_p` spanned by the
injective words of length `p + 1`,

* `H_q(H, C_(p+1)(X)) ⟶ H_q(H, C_p(X)) ⟶ H_q(H, C_(p-1)(X))` is exact for `p + q = n + 1` with
  `p ≥ 2` and `q ≥ 1`;
* `H_n(G, C_1(P)) ⟶ H_n(H, C_1(X))` and `H_(n+1)(G, C_0(P)) ⟶ H_(n+1)(H, C_0(X))` are epimorphisms,
  and `H_n(G, C_0(P)) ⟶ H_n(H, C_0(X))` is a monomorphism. -/
theorem mem_range_groupHomologyMap_of_groupHomologyToCoinvariants_eq_zero [Infinite X]
    (i : P →ₑ[φ] X) (hi : Function.Injective i) {n : ℕ}
    (hrow : ∀ p q, p + q + 2 = n → Function.Exact
      (homologyDifferential k H X (p + 3) (q + 1)).hom
      (homologyDifferential k H X (p + 2) (q + 1)).hom)
    (h₁ : Epi (groupHomology.map φ (configurationMap k 2 i hi) n))
    (h₀ : Mono (groupHomology.map φ (configurationMap k 1 i hi) n))
    (h₀' : Epi (groupHomology.map φ (configurationMap k 1 i hi) (n + 1)))
    {y : groupHomology (Rep.trivial k H k) (n + 1)}
    (hy : groupHomologyToCoinvariants k H X (n + 1) y = 0) :
    y ∈ LinearMap.range (groupHomology.map φ (𝟙 (Rep.trivial k G k)) (n + 1)).hom :=
  mem_range_groupHomologyMap_of_forall_mem_range i hi (fun _ hz ↦
    φ.mem_range_groupHyperhomologyMap_of_groupHyperhomologyToCoinvariants_eq_zero
      (configurationComplex.map k i hi) (fun p q h ↦ exact_map_d k H (hrow p q h))
      (by rw [groupHomologyMap_configurationComplex_map_f]; infer_instance)
      (by rw [groupHomologyMap_configurationComplex_map_f]; infer_instance)
      (by rw [groupHomologyMap_configurationComplex_map_f]; infer_instance) hz) hy

/-- **Classes of group homology which come from the homology of a point.** Let `H` act on an
infinite set `X`, let `φ : G →* H` be a homomorphism and `i : P → X` an injection equivariant along
`φ`, for instance the inclusion of a point fixed by `G`. A class of `H_(n+1)(H, k)` whose image in
the homology of the ordered configurations of `X` modulo `H` vanishes comes from `H_(n+1)(G, k)`,
provided that, for the representations `C_p` spanned by the injective words of length `p + 1`,

* `H_q(H, C_(p+1)(X)) ⟶ H_q(H, C_p(X)) ⟶ H_q(H, C_(p-1)(X))` is exact for `p + q = n + 1` with
  `p ≥ 1` and `q ≥ 1`;
* `H_(n+1)(G, C_0(P)) ⟶ H_(n+1)(H, C_0(X))` is an epimorphism. -/
theorem mem_range_groupHomologyMap_of_epi_map_configurationMap_one [Infinite X]
    (i : P →ₑ[φ] X) (hi : Function.Injective i) {n : ℕ}
    (hrow : ∀ p q, p + q + 1 = n → Function.Exact
      (homologyDifferential k H X (p + 2) (q + 1)).hom
      (homologyDifferential k H X (p + 1) (q + 1)).hom)
    (h₀ : Epi (groupHomology.map φ (configurationMap k 1 i hi) (n + 1)))
    {y : groupHomology (Rep.trivial k H k) (n + 1)}
    (hy : groupHomologyToCoinvariants k H X (n + 1) y = 0) :
    y ∈ LinearMap.range (groupHomology.map φ (𝟙 (Rep.trivial k G k)) (n + 1)).hom :=
  mem_range_groupHomologyMap_of_forall_mem_range i hi (fun _ hz ↦
    φ.mem_range_groupHyperhomologyMap_of_epi_map_zero (configurationComplex.map k i hi)
      (fun p q h ↦ exact_map_d k H (hrow p q h))
      (by rw [groupHomologyMap_configurationComplex_map_f]; infer_instance) hz) hy

end TauCeti.configurationComplex
