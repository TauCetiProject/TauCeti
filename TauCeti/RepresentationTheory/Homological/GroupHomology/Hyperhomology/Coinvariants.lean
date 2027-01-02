/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Homology.TotalComplex.RowAugmentation
import TauCeti.Algebra.Homology.ChainComplex.Exact
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.TotalComplex.RowAugmentation.ModuleCat
public import TauCeti.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
# From group hyperhomology to the homology of the coinvariants

Let `C` be a chain complex of representations of a group `G`, concentrated in degrees `≥ 0`, and
`P` the bar resolution of the trivial representation `k`. The augmentation `P ⟶ k` sends the total
complex of `(C_p ⊗ P_q)_G`, which computes the group hyperhomology `H_n(G; C)`, onto the complex of
coinvariants `C_G`: it is `a ⊗ r[g] ↦ r • a` for `q = 0` and zero for `q > 0`. This file constructs
the induced map `H_n(G; C) ⟶ H_n(C_G)`
(`HomologicalComplex.groupHyperhomologyToCoinvariants`) and proves that it is natural for group
homomorphisms `f : G →* H` and chain maps `C ⟶ res f D`
(`MonoidHom.groupHyperhomologyMap_comp_groupHyperhomologyToCoinvariants`).

The normalization is that of group homology: for a representation `A` placed in degree `0`, the map
in degree `0` is the canonical isomorphism `H_0(G, A) ≅ A_G`
(`Rep.groupHyperhomologyToCoinvariants_single_zero`).

If every `C_p` is acyclic for the homology of `G`, that is `H_q(G, C_p) = 0` for `q > 0`, then the
map is an isomorphism (`HomologicalComplex.isIso_groupHyperhomologyToCoinvariants_of_isZero`):
complexes of acyclic representations compute hyperhomology by their coinvariants.

The image of this map in degrees `n + 1` is described by zigzags of inhomogeneous chains
(`HomologicalComplex.mem_range_groupHyperhomologyToCoinvariants_iff`).

## Main definitions

* `HomologicalComplex.zeroChainsToCoinvariants`: for a complex `C` whose terms are identified with
  representations `M n`, the map from the `0`-chains of `G` with coefficients in `M n` to the term
  `(C_G)_n` of the coinvariants. It is surjective, and its kernel is the image of the bar
  differential (`HomologicalComplex.exact_d_zeroChainsToCoinvariants`).
* `HomologicalComplex.groupHyperhomologyRowAugmentation`: the augmentation of the row `0` of the
  bicomplex by `C_G`. It is exact in every column
  (`HomologicalComplex.exact_d_groupHyperhomologyRowAugmentation`,
  `HomologicalComplex.groupHyperhomologyRowAugmentation_f_surjective`).
* `MonoidHom.coinvariantsMap`: the map `C_G ⟶ D_H` induced by `f : G →* H` and
  `C ⟶ res f D`.
* `HomologicalComplex.groupHyperhomologyToCoinvariants`: the map `H_n(G; C) ⟶ H_n(C_G)`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Section VII.5.
* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Section VI.5.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]

namespace HomologicalComplex

variable (C : ChainComplex (Rep.{u} k G) ℕ)

/-- The augmentation of the row `0` of the bicomplex `(C_p ⊗ P_q)_G` computing group hyperhomology
by the complex of coinvariants `C_G`. -/
def groupHyperhomologyRowAugmentation :
    C.groupHyperhomologyBicomplex.flip.X 0 ⟶
      ((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C where
  f p := (C.groupHyperhomologyBicomplexXIso p).hom.f 0 ≫ Rep.barCoinvariantsAugmentation (C.X p)
  comm' p p' _ := by
    rw [HomologicalComplex₂.flip_X_d, groupHyperhomologyBicomplex_d,
      Functor.mapHomologicalComplex_obj_d, Category.assoc,
      ← Rep.coinvariantsTensorFunctor_map_f_zero_comp_barCoinvariantsAugmentation]
    simp only [comp_f, Category.assoc, inv_hom_id_f_assoc]

/-- In degree `p`, the augmentation of the row `0` is the augmentation of the bar coinvariants of
`C_p`. -/
@[simp]
lemma groupHyperhomologyRowAugmentation_f (p : ℕ) :
    C.groupHyperhomologyRowAugmentation.f p =
      (C.groupHyperhomologyBicomplexXIso p).hom.f 0 ≫ Rep.barCoinvariantsAugmentation (C.X p) :=
  (rfl)

/-- The augmentation of the row `0` by the complex of coinvariants vanishes on the image of the
vertical differential. -/
@[reassoc (attr := simp)]
lemma flip_d_comp_groupHyperhomologyRowAugmentation :
    C.groupHyperhomologyBicomplex.flip.d 1 0 ≫ C.groupHyperhomologyRowAugmentation = 0 := by
  ext p : 1
  rw [comp_f, HomologicalComplex₂.flip_d_f, groupHyperhomologyRowAugmentation, ← Hom.comm_assoc,
    Rep.d_comp_barCoinvariantsAugmentation, comp_zero, zero_f]

/-- **The map from group hyperhomology to the homology of the coinvariants**,
`H_n(G; C) ⟶ H_n(C_G)`, induced by the augmentation `P ⟶ k` of the bar resolution. -/
def groupHyperhomologyToCoinvariants (n : ℕ) :
    C.groupHyperhomology n ⟶
      (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).homology n :=
  homologyMap (C.groupHyperhomologyBicomplex.totalRowAugmentation
    C.groupHyperhomologyRowAugmentation C.flip_d_comp_groupHyperhomologyRowAugmentation) n

/-- The map from group hyperhomology to the homology of the coinvariants is induced by the
augmentation of the row `0` of the bicomplex `(C_p ⊗ P_q)_G`. -/
lemma groupHyperhomologyToCoinvariants_def (n : ℕ) :
    C.groupHyperhomologyToCoinvariants n =
      homologyMap (C.groupHyperhomologyBicomplex.totalRowAugmentation
        C.groupHyperhomologyRowAugmentation C.flip_d_comp_groupHyperhomologyRowAugmentation) n :=
  (rfl)

section Zigzag

open groupHomology

variable {M : ℕ → Rep.{u} k G} (e : ∀ p, C.X p ≅ M p)
  (δ : ∀ p, M (p + 1) ⟶ M p) (hδ : ∀ p, C.d (p + 1) p = (e (p + 1)).hom ≫ δ p ≫ (e p).inv)

/-- The map from the inhomogeneous `0`-chains of `G` with coefficients in the representation `M n`,
which is identified with the term `C.X n`, to the coinvariants of that term. -/
def zeroChainsToCoinvariants (n : ℕ) :
    (inhomogeneousChains (M n)).X 0 ⟶
      (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).X n :=
  (chainsIso₀ (M n)).hom ≫ (Rep.coinvariantsMk k G).app (M n) ≫
    (Rep.coinvariantsFunctor k G).map (e n).inv

/-- The map `HomologicalComplex.zeroChainsToCoinvariants` through Mathlib's identification of the
`0`-chains with the coefficients. -/
lemma zeroChainsToCoinvariants_def (n : ℕ) :
    C.zeroChainsToCoinvariants e n = (chainsIso₀ (M n)).hom ≫ (Rep.coinvariantsMk k G).app (M n) ≫
      (Rep.coinvariantsFunctor k G).map (e n).inv :=
  (rfl)

/-- The kernel of the map from `0`-chains to coinvariants is the image of the bar differential. -/
lemma exact_d_zeroChainsToCoinvariants (n : ℕ) :
    Function.Exact ((inhomogeneousChains (M n)).d 1 0).hom
      (C.zeroChainsToCoinvariants e n).hom := by
  have hinj : Function.Injective ((Rep.coinvariantsFunctor k G).map (e n).inv).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  intro y
  rw [zeroChainsToCoinvariants, ← Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply,
    map_eq_zero_iff _ hinj]
  exact TauCeti.groupHomology.exact_d_chainsIso₀_hom_comp_coinvariantsMk _ y

/-- Every element of the coinvariants comes from a `0`-chain. -/
lemma zeroChainsToCoinvariants_surjective (n : ℕ) :
    Function.Surjective (C.zeroChainsToCoinvariants e n).hom := by
  rw [zeroChainsToCoinvariants, ← Category.assoc, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact ((ModuleCat.epi_iff_surjective _).1 inferInstance).comp
    (TauCeti.groupHomology.chainsIso₀_hom_comp_coinvariantsMk_surjective _)

include hδ in
/-- The map from `0`-chains to coinvariants commutes with the differentials. -/
lemma chainsMap_f_comp_zeroChainsToCoinvariants (n : ℕ) :
    (chainsMap (MonoidHom.id G) (δ n)).f 0 ≫ C.zeroChainsToCoinvariants e n =
      C.zeroChainsToCoinvariants e (n + 1) ≫
        (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).d (n + 1) n := by
  rw [zeroChainsToCoinvariants, zeroChainsToCoinvariants, chainsMap_f_0_comp_chainsIso₀_assoc,
    Functor.mapHomologicalComplex_obj_d, hδ, Category.assoc, Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id_assoc, Functor.map_comp]
  exact congrArg (_ ≫ ·) ((Rep.coinvariantsMk k G).naturality_assoc (δ n) _)

/-- The columns of the bicomplex computing group hyperhomology, as inhomogeneous chains. -/
private def columnIso (p : ℕ) :
    C.groupHyperhomologyBicomplex.X p ≅ inhomogeneousChains (M p) :=
  C.groupHyperhomologyBicomplexXIso p ≪≫
    (Rep.barComplex k G).coinvariantsTensorFunctor.mapIso (e p) ≪≫
      (inhomogeneousChainsIso (M p)).symm

include hδ in
/-- The horizontal differential of the bicomplex is induced by `δ` on inhomogeneous chains. -/
private lemma d_comp_columnIso_hom (p : ℕ) :
    C.groupHyperhomologyBicomplex.d (p + 1) p ≫ (C.columnIso e p).hom =
      (C.columnIso e (p + 1)).hom ≫ chainsMap (MonoidHom.id G) (δ p) := by
  have h : C.d (p + 1) p ≫ (e p).hom = (e (p + 1)).hom ≫ δ p := by simp [hδ]
  have hc (p : ℕ) : (C.columnIso e p).hom = (C.groupHyperhomologyBicomplexXIso p).hom ≫
      (Rep.barComplex k G).coinvariantsTensorFunctor.map (e p).hom ≫
        (inhomogeneousChainsIso (M p)).inv := by simp [columnIso]
  -- Move `δ` through `inhomogeneousChainsIso`, then compare the two maps of coefficients by `h`.
  rw [hc, hc, Category.assoc, Category.assoc,
    ← MonoidHom.barCoinvariantsMap_inhomogeneousChainsIso_inv,
    MonoidHom.barCoinvariantsMap_id_eq_coinvariantsTensorFunctor_map, ← Functor.map_comp_assoc, ← h,
    Functor.map_comp_assoc, groupHyperhomologyBicomplex_d]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The augmentation of the row `0` is the projection to the coinvariants on inhomogeneous
`0`-chains. -/
private lemma columnIso_inv_f_comp_groupHyperhomologyRowAugmentation (p : ℕ) :
    (C.columnIso e p).inv.f 0 ≫ C.groupHyperhomologyRowAugmentation.f p =
      C.zeroChainsToCoinvariants e p := by
  simp only [zeroChainsToCoinvariants, columnIso, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv,
    comp_f, Category.assoc, groupHyperhomologyRowAugmentation_f, inv_hom_id_f_assoc]
  rw [Rep.coinvariantsTensorFunctor_map_f_zero_comp_barCoinvariantsAugmentation,
    ← Rep.inhomogeneousChainsIso_hom_f_zero_comp_barCoinvariantsAugmentation_assoc]

/-- The augmentation of the row `0` by the complex of coinvariants is exact in every column: an
element of bidegree `(p, 0)` goes to zero in the coinvariants of `C_p` if and only if it is a
vertical boundary. -/
lemma exact_d_groupHyperhomologyRowAugmentation (p : ℕ) :
    Function.Exact ((C.groupHyperhomologyBicomplex.X p).d 1 0).hom
      (C.groupHyperhomologyRowAugmentation.f p).hom := by
  let i := C.columnIso (fun p ↦ Iso.refl (C.X p)) p
  have h : i.hom.f 0 ≫ C.zeroChainsToCoinvariants (fun p ↦ Iso.refl (C.X p)) p =
      C.groupHyperhomologyRowAugmentation.f p := by
    rw [← columnIso_inv_f_comp_groupHyperhomologyRowAugmentation, hom_inv_id_f_assoc]
  refine (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := ((eval _ _ 1).mapIso i).toLinearEquiv) (e₂ := ((eval _ _ 0).mapIso i).toLinearEquiv)
    (e₃ := LinearEquiv.refl k _) (g₂₃ := (C.zeroChainsToCoinvariants _ p).hom)
    (congrArg ModuleCat.Hom.hom (i.hom.comm 1 0))
    (LinearMap.ext fun x ↦ ConcreteCategory.congr_hom h x)).1
      (C.exact_d_zeroChainsToCoinvariants _ p)

/-- The augmentation of the row `0` by the complex of coinvariants is onto. -/
lemma groupHyperhomologyRowAugmentation_f_surjective (p : ℕ) :
    Function.Surjective (C.groupHyperhomologyRowAugmentation.f p).hom := by
  have h := C.zeroChainsToCoinvariants_surjective (fun p ↦ Iso.refl (C.X p)) p
  rw [← columnIso_inv_f_comp_groupHyperhomologyRowAugmentation, ModuleCat.hom_comp,
    LinearMap.coe_comp] at h
  exact h.of_comp

include hδ in
/-- **The image of the map to coinvariants, through zigzags.** Let the terms of `C` be identified
with representations `M p` by isomorphisms `e p`, under which the differential of `C` becomes `δ`. A
class of `H_(n+1)(C_G)` comes from the group hyperhomology `H_(n+1)(G; C)` if and only if it is the
class of `c (n + 1) 0` for a family of inhomogeneous chains `c p q ∈ C_q(G, M p)` such that `δ`
sends `c (p + 1) q` to the bar differential of `c p (q + 1)` whenever `p + q = n`. -/
theorem mem_range_groupHyperhomologyToCoinvariants_iff (n : ℕ)
    (x : (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).homology (n + 1)) :
    x ∈ LinearMap.range (C.groupHyperhomologyToCoinvariants (n + 1)).hom ↔
      ∃ (c : ∀ p q, (inhomogeneousChains (M p)).X q)
        (z : LinearMap.ker
          ((((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).d (n + 1) n).hom),
        (∀ p q, p + q = n → ((chainsMap (MonoidHom.id G) (δ p)).f q).hom (c (p + 1) q) =
          ((inhomogeneousChains (M p)).d (q + 1) q).hom (c p (q + 1))) ∧
        (C.zeroChainsToCoinvariants e (n + 1)).hom (c (n + 1) 0) =
          (z : (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).X (n + 1)) ∧
        moduleCatKerHomologyClass _ (by simp) z = x := by
  rw [groupHyperhomologyToCoinvariants_def,
    HomologicalComplex₂.mem_range_homologyMap_totalRowAugmentation_iff]
  constructor
  · rintro ⟨c, z, hc, hz, hx⟩
    refine ⟨fun p q ↦ ((C.columnIso e p).hom.f q).hom (c p q), z, fun p q h ↦ ?_, ?_, hx⟩
    · have h₁ := congrArg (fun f ↦ (f.f q).hom (c (p + 1) q)) (C.d_comp_columnIso_hom e δ hδ p)
      have h₂ := congrArg (fun f ↦ f.hom (c p (q + 1))) ((C.columnIso e p).hom.comm (q + 1) q)
      simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h₁ h₂
      rw [← h₁, hc p q h, h₂]
    · rw [← hz, ← columnIso_inv_f_comp_groupHyperhomologyRowAugmentation, ← LinearMap.comp_apply,
        ← ModuleCat.hom_comp, hom_inv_id_f_assoc]
  · rintro ⟨c, z, hc, hz, hx⟩
    refine ⟨fun p q ↦ ((C.columnIso e p).inv.f q).hom (c p q), z, fun p q h' ↦ ?_, ?_, hx⟩
    · have h := (C.columnIso e (p + 1)).inv ≫= C.d_comp_columnIso_hom e δ hδ p =≫
        (C.columnIso e p).inv
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h
      have h₁ := congrArg (fun f ↦ (f.f q).hom (c (p + 1) q)) h
      have h₂ := congrArg (fun f ↦ f.hom (c p (q + 1))) ((C.columnIso e p).inv.comm (q + 1) q)
      simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h₁ h₂
      rw [h₁, hc p q h', h₂]
    · rw [← hz, ← columnIso_inv_f_comp_groupHyperhomologyRowAugmentation,
        ModuleCat.hom_comp, LinearMap.comp_apply]

end Zigzag

/-- **Complexes of acyclic representations compute group hyperhomology by their coinvariants.** If
`H_q(G, C_p) = 0` for all `p` and all `q > 0`, then the map `H_n(G; C) ⟶ H_n(C_G)` is an isomorphism
in every degree `n`. -/
theorem isIso_groupHyperhomologyToCoinvariants_of_isZero
    (hC : ∀ p q, IsZero (groupHomology (C.X p) (q + 1))) (n : ℕ) :
    IsIso (C.groupHyperhomologyToCoinvariants n) := by
  have : QuasiIso (C.groupHyperhomologyBicomplex.totalRowAugmentation
      C.groupHyperhomologyRowAugmentation C.flip_d_comp_groupHyperhomologyRowAugmentation) := by
    rw [HomologicalComplex₂.quasiIso_totalRowAugmentation_iff]
    -- It suffices that each column `(C_p ⊗ P_•)_G` resolves the coinvariants of `C_p`.
    refine HomologicalComplex₂.quasiIso_totalAugmentation_of_quasiIso_rows _ _ _ fun p ↦ ?_
    have : Epi (C.groupHyperhomologyRowAugmentation.f p) :=
      (ModuleCat.epi_iff_surjective _).2 (C.groupHyperhomologyRowAugmentation_f_surjective p)
    refine ChainComplex.quasiIso_toSingle₀Equiv_symm _ _ _ ?_ fun n ↦ ?_
    · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
        (C.exact_d_groupHyperhomologyRowAugmentation p)
    · exact (exactAt_iff_isZero_homology _ _).2 ((hC p n).of_iso
        (homologyMapIso (C.groupHyperhomologyBicomplex.flipRowIso p) (n + 1) ≪≫
          C.groupHyperhomologyBicomplexColumnHomologyIso p (n + 1)))
  rw [groupHyperhomologyToCoinvariants_def]
  infer_instance

end HomologicalComplex

namespace MonoidHom

open HomologicalComplex

variable {C C' : ChainComplex (Rep.{u} k G) ℕ} {D : ChainComplex (Rep.{u} k H) ℕ}
  {E : ChainComplex (Rep.{u} k K) ℕ}

/-- The map of complexes of coinvariants `C_G ⟶ D_H` induced by a group homomorphism `f : G →* H`
and a chain map `φ : C ⟶ res f D`. -/
def coinvariantsMap (f : G →* H) (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) :
    ((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C ⟶
      ((Rep.coinvariantsFunctor k H).mapHomologicalComplex _).obj D :=
  ((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).map φ ≫
    (NatTrans.mapHomologicalComplex (Rep.coinvariantsCoresNatTrans f) _).app D

/-- In degree `p`, the map of complexes of coinvariants is the change-of-group map on the
coinvariants of the terms of degree `p`. -/
@[simp]
lemma coinvariantsMap_f (f : G →* H) (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D)
    (p : ℕ) :
    (f.coinvariantsMap φ).f p =
      (Rep.coinvariantsFunctor k G).map (φ.f p) ≫ (Rep.coinvariantsCoresNatTrans f).app (D.X p) :=
  (rfl)

/-- Along the identity homomorphism, the map of complexes of coinvariants is the functorial one. -/
lemma coinvariantsMap_id (φ : C ⟶ C') :
    (MonoidHom.id G).coinvariantsMap φ =
      ((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).map φ :=
  hom_ext _ _ fun p ↦ by
    refine (coinvariantsMap_f (MonoidHom.id G) φ p).trans ?_
    rw [Rep.coinvariantsCoresNatTrans_id_app]
    exact Category.comp_id _

/-- The map of complexes of coinvariants of a composite is the composite of the induced maps. -/
lemma coinvariantsMap_comp (f : G →* H) (g : H →* K)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D)
    (ψ : D ⟶ ((Rep.resFunctor g).mapHomologicalComplex _).obj E) :
    (g.comp f).coinvariantsMap (D := E)
        (φ ≫ ((Rep.resFunctor f).mapHomologicalComplex _).map ψ) =
      f.coinvariantsMap φ ≫ g.coinvariantsMap ψ :=
  hom_ext _ _ fun p ↦ by
    calc
      _ = (Rep.coinvariantsFunctor k G).map (φ.f p ≫ (Rep.resFunctor f).map (ψ.f p)) ≫
          (Rep.coinvariantsCoresNatTrans f).app (Rep.res g (E.X p)) ≫
            (Rep.coinvariantsCoresNatTrans g).app (E.X p) :=
        -- Restriction along `g.comp f` is by definition restriction along `g`, then along `f`.
        congrArg (_ ≫ ·) (Rep.coinvariantsCoresNatTrans_comp_app f g (E.X p))
      _ = _ := by
        have h := (Rep.coinvariantsCoresNatTrans f).naturality_assoc (ψ.f p)
          ((Rep.coinvariantsCoresNatTrans g).app (E.X p))
        simpa using (Rep.coinvariantsFunctor k G).map (φ.f p) ≫= h

/-- **Naturality of the map to coinvariants** for a group homomorphism `f : G →* H` and a chain map
`φ : C ⟶ res f D`. -/
@[reassoc]
lemma groupHyperhomologyMap_comp_groupHyperhomologyToCoinvariants (f : G →* H)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) (n : ℕ) :
    f.groupHyperhomologyMap φ n ≫ D.groupHyperhomologyToCoinvariants n =
      C.groupHyperhomologyToCoinvariants n ≫ homologyMap (f.coinvariantsMap φ) n := by
  have h : HomologicalComplex₂.total.map (f.groupHyperhomologyBicomplexMap φ)
        (ComplexShape.down ℕ) ≫ D.groupHyperhomologyBicomplex.totalRowAugmentation _
          D.flip_d_comp_groupHyperhomologyRowAugmentation =
      C.groupHyperhomologyBicomplex.totalRowAugmentation _
        C.flip_d_comp_groupHyperhomologyRowAugmentation ≫ f.coinvariantsMap φ := by
    rw [HomologicalComplex₂.total_map_totalRowAugmentation,
      HomologicalComplex₂.totalRowAugmentation_comp]
    congr 1
    ext p : 1
    rw [comp_f, comp_f, HomologicalComplex₂.flipFunctor_map_f_f, groupHyperhomologyBicomplexMap_f]
    simp only [groupHyperhomologyRowAugmentation, coinvariantsMap_f, comp_f, Category.assoc,
      inv_hom_id_f_assoc,
      Rep.barCoinvariantsMap_f_zero_comp_barCoinvariantsAugmentation]
  have hn := congrArg (homologyMap · n) h
  simp only [homologyMap_comp] at hn
  rw [groupHyperhomologyMap_def]
  exact hn

end MonoidHom

namespace HomologicalComplex

variable {C C' : ChainComplex (Rep.{u} k G) ℕ}

/-- The map to coinvariants is natural in the complex of representations. -/
@[reassoc]
lemma groupHyperhomologyFunctor_map_comp_groupHyperhomologyToCoinvariants (φ : C ⟶ C') (n : ℕ) :
    (groupHyperhomologyFunctor k G n).map φ ≫ C'.groupHyperhomologyToCoinvariants n =
      C.groupHyperhomologyToCoinvariants n ≫
        homologyMap (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).map φ) n := by
  rw [← MonoidHom.groupHyperhomologyMap_id, ← MonoidHom.coinvariantsMap_id]
  exact MonoidHom.groupHyperhomologyMap_comp_groupHyperhomologyToCoinvariants (MonoidHom.id G) φ n

end HomologicalComplex

namespace Rep

open HomologicalComplex

/-- **The map to coinvariants in degree `0`.** For a representation `A` placed in degree `0`, the
map `H_0(G; A[0]) ⟶ H_0(A[0]_G) = A_G` is the canonical isomorphism `H_0(G, A) ≅ A_G`. -/
@[reassoc]
lemma groupHyperhomologyToCoinvariants_single_zero (A : Rep.{u} k G) :
    ((single _ (ComplexShape.down ℕ) 0).obj A).groupHyperhomologyToCoinvariants 0 ≫
        homologyMap ((singleMapHomologicalComplex (coinvariantsFunctor k G) _ 0).hom.app A) 0 ≫
          (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _).hom =
      (groupHyperhomologySingleIso A 0).hom ≫ (groupHomology.H0Iso A).hom := by
  rw [← TauCeti.groupHomology.homologyMap_inhomogeneousChainsToCoinvariants,
    groupHyperhomologySingleIso_hom, groupHyperhomologyToCoinvariants]
  have h : HomologicalComplex₂.totalRowAugmentation _ _
        (flip_d_comp_groupHyperhomologyRowAugmentation
          ((single _ (ComplexShape.down ℕ) 0).obj A)) ≫
        (singleMapHomologicalComplex (coinvariantsFunctor k G) _ 0).hom.app A =
      groupHyperhomologySingleToInhomogeneousChains A ≫
        TauCeti.groupHomology.inhomogeneousChainsToCoinvariants A := by
    rw [groupHyperhomologySingleToInhomogeneousChains_def]
    refine to_single_hom_ext (HomologicalComplex₂.total.hom_ext _ fun p q hpq ↦ ?_)
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by simpa using hpq
    rw [comp_f, HomologicalComplex₂.ιTotal_totalRowAugmentation_f_zero_assoc, comp_f,
      HomologicalComplex₂.ιTotal_totalAugmentation_f_zero_assoc]
    have hA : (groupHomology.inhomogeneousChainsIso A).inv.f 0 ≫
        (TauCeti.groupHomology.inhomogeneousChainsToCoinvariants A).f 0 =
          barCoinvariantsAugmentation A ≫ (singleObjXSelf (ComplexShape.down ℕ) 0 _).inv := by
      rw [TauCeti.groupHomology.inhomogeneousChainsToCoinvariants_f_zero,
        ← inhomogeneousChainsIso_hom_f_zero_comp_barCoinvariantsAugmentation,
        inv_hom_id_f_assoc]
      simp
    simp only [comp_f, Category.assoc, hA,
      singleMapHomologicalComplex_hom_app_self, groupHyperhomologyRowAugmentation]
    rw [coinvariantsTensorFunctor_map_f_zero_comp_barCoinvariantsAugmentation_assoc]
  have hn := congrArg (homologyMap · 0) h
  rw [homologyMap_comp, homologyMap_comp] at hn
  exact ((reassoc_of% hn) _).trans (Category.assoc _ _ _).symm

end Rep
