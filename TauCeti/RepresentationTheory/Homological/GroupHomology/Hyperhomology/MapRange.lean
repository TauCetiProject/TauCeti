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

## Main results

* `MonoidHom.mem_range_groupHyperhomologyMap_of_groupHyperhomologyToCoinvariants_eq_zero`: the
  statement for the hyperhomology of arbitrary complexes of representations.
* `TauCeti.configurationComplex.mem_range_map_of_groupHomologyToCoinvariants_eq_zero`: the statement
  for the homology of the groups, through complexes of ordered configurations.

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

namespace HomologicalComplex

/-- The homology of the column `p` of the bicomplex computing group hyperhomology is the homology of
the group with coefficients in the term of degree `p`. -/
private noncomputable def columnHomologyIso (C : ChainComplex (Rep.{u} k G) ℕ) (p q : ℕ) :
    (C.groupHyperhomologyBicomplex.X p).homology q ≅ groupHomology (C.X p) q :=
  homologyMapIso (C.groupHyperhomologyBicomplexXIso p) q ≪≫
    (homologyMapIso (groupHomology.inhomogeneousChainsIso (C.X p)) q).symm

end HomologicalComplex

namespace MonoidHom

/-- The map induced on the homology of a column by a change of groups. -/
private lemma homologyMap_f_comp_columnHomologyIso_hom (f : G →* H)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) (p q : ℕ) :
    homologyMap ((f.groupHyperhomologyBicomplexMap φ).f p) q ≫ (columnHomologyIso D p q).hom =
      (columnHomologyIso C p q).hom ≫ groupHomology.map f (φ.f p) q := by
  rw [columnHomologyIso, columnHomologyIso, groupHomology.map]
  simp only [homologyMapIso_hom, homologyMapIso_inv, ← homologyMap_comp, Iso.trans_hom,
    Iso.symm_hom, groupHyperhomologyBicomplexMap_f, Category.assoc, Iso.inv_hom_id_assoc]
  rw [f.barCoinvariantsMap_inhomogeneousChainsIso_inv]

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
  have hφ (p q : ℕ) : homologyMap ((f.groupHyperhomologyBicomplexMap φ).f p) q =
      (columnHomologyIso C p q).hom ≫ groupHomology.map f (φ.f p) q ≫
        (columnHomologyIso D p q).inv := by
    rw [← Category.assoc, ← homologyMap_f_comp_columnHomologyIso_hom, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [groupHyperhomologyToCoinvariants_def] at hy
  rw [groupHyperhomologyMap_def]
  refine
    HomologicalComplex₂.mem_range_homologyMap_total_map_of_homologyMap_totalRowAugmentation_eq_zero
    _ _ _ D.exact_d_groupHyperhomologyRowAugmentation
    D.groupHyperhomologyRowAugmentation_f_surjective (fun p q h ↦ ?_) ?_ ?_ ?_ hy
  · exact (Function.Exact.iff_of_ladder_linearEquiv
      (e₁ := (columnHomologyIso D (p + 3) (q + 1)).toLinearEquiv)
      (e₂ := (columnHomologyIso D (p + 2) (q + 1)).toLinearEquiv)
      (e₃ := (columnHomologyIso D (p + 1) (q + 1)).toLinearEquiv)
      (congrArg ModuleCat.Hom.hom (D.homologyMap_groupHyperhomologyBicomplex_d ..).symm)
      (congrArg ModuleCat.Hom.hom (D.homologyMap_groupHyperhomologyBicomplex_d ..).symm)).1
        (hrow p q h)
  · refine (ModuleCat.epi_iff_surjective _).1 ?_
    rw [hφ]
    infer_instance
  · refine (ModuleCat.mono_iff_injective _).1 ?_
    rw [hφ]
    infer_instance
  · refine (ModuleCat.epi_iff_surjective _).1 ?_
    rw [hφ]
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
    (groupHomology.functor k H q).mapIso (eqToIso (configurationComplex_X k H X r).symm)
  have hd (r : ℕ) : (e (r + 1)).hom ≫
      groupHomology.map (MonoidHom.id H) ((configurationComplex k H X).d (r + 1) r) q =
        homologyDifferential k H X (r + 1) q ≫ (e r).hom := by
    simp only [e, Functor.mapIso_hom, eqToIso.hom, groupHomology.functor_map,
      ← groupHomology.map_id_comp, configurationComplex_d]
    simp
  exact (Function.Exact.iff_of_ladder_linearEquiv (e₁ := (e (n + 2)).toLinearEquiv)
    (e₂ := (e (n + 1)).toLinearEquiv) (e₃ := (e n).toLinearEquiv)
    (congrArg ModuleCat.Hom.hom (hd (n + 1))) (congrArg ModuleCat.Hom.hom (hd n))).2 h

end Exact

variable {P X : Type u} [MulAction G P] [MulAction H X] {φ : G →* H}

/-- The map induced on homology by a term of the chain map of an equivariant injection `i` is the
map induced by `i` on words, up to the identifications of the terms. -/
private lemma map_configurationComplex_map_f (i : P →ₑ[φ] X) (hi : Function.Injective i) (p n : ℕ) :
    groupHomology.map φ ((configurationComplex.map k i hi).f p) n =
      eqToHom (congrArg (groupHomology · n) (configurationComplex_X k G P p)) ≫
        groupHomology.map φ (configurationMap k (p + 1) i hi) n ≫
          eqToHom (congrArg (groupHomology · n) (configurationComplex_X k H X p).symm) := by
  have h {A A' : Rep k G} {B B' : Rep k H} (hA : A = A') (hB : B' = B) (F : A' ⟶ Rep.res φ B') :
      groupHomology.map φ (eqToHom hA ≫ F ≫ eqToHom (congrArg (Rep.res φ) hB)) n =
        eqToHom (congrArg (groupHomology · n) hA) ≫ groupHomology.map φ F n ≫
          eqToHom (congrArg (groupHomology · n) hB) := by
    subst hA hB
    simp
  rw [map_f]
  exact h _ (configurationComplex_X k H X p).symm _

/-- **Classes of group homology which come from a map of groups.** Let `H` act on an infinite set
`X`, let `φ : G →* H` be a homomorphism and `i : P → X` an injection equivariant along `φ`. A class
of `H_(n+1)(H, k)` whose image in the homology of the ordered configurations of `X` modulo `H`
vanishes comes from `H_(n+1)(G, k)`, provided that, for the representations `C_p` spanned by the
injective words of length `p + 1`,

* `H_q(H, C_(p+1)(X)) ⟶ H_q(H, C_p(X)) ⟶ H_q(H, C_(p-1)(X))` is exact for `p + q = n + 1` with
  `p ≥ 2` and `q ≥ 1`;
* `H_n(G, C_1(P)) ⟶ H_n(H, C_1(X))` and `H_(n+1)(G, C_0(P)) ⟶ H_(n+1)(H, C_0(X))` are epimorphisms,
  and `H_n(G, C_0(P)) ⟶ H_n(H, C_0(X))` is a monomorphism. -/
theorem mem_range_map_of_groupHomologyToCoinvariants_eq_zero [Infinite X] (i : P →ₑ[φ] X)
    (hi : Function.Injective i) {n : ℕ} (hrow : ∀ p q, p + q + 2 = n → Function.Exact
      (homologyDifferential k H X (p + 3) (q + 1)).hom
      (homologyDifferential k H X (p + 2) (q + 1)).hom)
    (h₁ : Epi (groupHomology.map φ (configurationMap k 2 i hi) n))
    (h₀ : Mono (groupHomology.map φ (configurationMap k 1 i hi) n))
    (h₀' : Epi (groupHomology.map φ (configurationMap k 1 i hi) (n + 1)))
    {y : groupHomology (Rep.trivial k H k) (n + 1)}
    (hy : groupHomologyToCoinvariants k H X (n + 1) y = 0) :
    y ∈ LinearMap.range (groupHomology.map φ (𝟙 (Rep.trivial k G k)) (n + 1)).hom := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective
    (groupHyperhomologyAugmentation k H X (n + 1))).1 inferInstance y
  rw [groupHyperhomologyAugmentation_comp_groupHomologyToCoinvariants_apply] at hy
  obtain ⟨z, rfl⟩ :=
    φ.mem_range_groupHyperhomologyMap_of_groupHyperhomologyToCoinvariants_eq_zero
      (configurationComplex.map k i hi) (fun p q h ↦ exact_map_d k H (hrow p q h))
      (by rw [map_configurationComplex_map_f]; infer_instance)
      (by rw [map_configurationComplex_map_f]; infer_instance)
      (by rw [map_configurationComplex_map_f]; infer_instance) hy
  exact ⟨_, (ConcreteCategory.congr_hom
    (groupHyperhomologyMap_comp_groupHyperhomologyAugmentation i hi (n + 1)) z).symm⟩

end TauCeti.configurationComplex
