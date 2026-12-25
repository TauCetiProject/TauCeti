/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.LowDegree
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.RepresentationTheory.Homological.Resolution
import TauCeti.RepresentationTheory.Rep.CoinvariantsTensor

/-!
# Group homology from a projective resolution, through a comparison map

For a projective resolution `P` of the trivial representation `k` of `G`, Mathlib's
`groupHomologyIso A n P : Hₙ(G, A) ≅ Hₙ((A ⊗ P)_G)` is defined through `Tor`. This file makes it
explicit: given a chain map `φ` from the bar resolution of `G` to `P` lying over the identity of
`k`, it is the map induced on homology by

`Cₙ(G, A) ≅ (A ⊗ bar)_G ⟶ (A ⊗ P)_G`,

the identification of the inhomogeneous chains with the bar coinvariants followed by `A ⊗ φ`.
This is the homological counterpart of `TauCeti.Rep.groupCohomologyIso_inv_eq_homologyMap`.

In degree one the file evaluates `groupHomologyIso A 1 P` on the `1`-cycles `a [h]`, for `a : A`
fixed by `h : G`. Choose `e : P₀` with augmentation `1` and `c : P₁` with `d c = h • e - e`. Then
the class of `a [h]` goes to the class of `a ⊗ c`. In the singular chains of a contractible free
`G`-space one can choose a point for `e` and a path from `e` to `h • e` for `c`.

## Main results

* `TauCeti.groupHomology.inhomogeneousChainsIso_hom_f_single`: the isomorphism with the coinvariants
  of the bar resolution sends the chain `a [g₁, …, gₙ]` to the class of `a ⊗ [g₁, …, gₙ]`.
* `TauCeti.groupHomology.inhomogeneousChainsIso_hom_f_one_chainsIso₁_inv_single`: the isomorphism
  with the coinvariants of the bar resolution sends the `1`-chain `a [g]` to the class of `a ⊗ [g]`.
* `Rep.groupHomologyIso_hom_eq_homologyMap`: `groupHomologyIso A n P` is the map on
  homology induced by a comparison map from the bar resolution to `P`.
* `Rep.groupHomologyIso_barResolution_hom`: for the bar resolution itself, this is the map
  induced by the inhomogeneous chain isomorphism.
* `ProjectiveResolution.homologyπ_eq_of_iCycles_eq_coinvariantsTensorMk`: the class of `a ⊗ c`
  does not depend on `c`, and depends on `e` only through its augmentation.
* `Rep.groupHomologyIso_hom_H1π_single`: `groupHomologyIso A 1 P` sends the class of `a [h]` to the
  class of `a ⊗ c`.
* `groupHomology.projective_inhomogeneousChains_X`: the inhomogeneous chains with coefficients in a
  representation that is projective over `k` are projective `k`-modules.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter I, §7 (comparison of projective resolutions), Chapter II, §3 and Chapter III, §1.

The comparisons `groupHomologyIso` and `groupHomology.inhomogeneousChainsIso` are Mathlib's
constructions by Amelia Livingston; the proof uses Mathlib's computation of left derived functors
by projective resolutions, `ProjectiveResolution.isoLeftDerivedObj_hom_naturality`.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.groupHomology

open Finsupp _root_.groupHomology

variable {k G : Type u} [CommRing k] [Group G] {A : Rep k G}

/-- `inhomogeneousChainsIso A` sends the `n`-chain `a [g₁, …, gₙ]` to the class of
`a ⊗ [g₁, …, gₙ]` in the coinvariants of `A` tensored with the bar resolution. -/
theorem inhomogeneousChainsIso_hom_f_single (n : ℕ) (g : Fin n → G) (a : A) :
    (inhomogeneousChainsIso A).hom.f n (single g a) =
      Rep.coinvariantsTensorMk A ((Rep.barComplex k G).X n) a
        (single g (MonoidAlgebra.single 1 1)) :=
  -- The degree `n` component is `finsuppToCoinvariantsTensorFree A _` by definition.
  Rep.finsuppToCoinvariantsTensorFree_single g a

/-- `inhomogeneousChainsIso A` sends the `1`-chain `a [g]` to the class of `a ⊗ [g]` in the
coinvariants of `A` tensored with the bar resolution. -/
theorem inhomogeneousChainsIso_hom_f_one_chainsIso₁_inv_single (g : G) (a : A) :
    (inhomogeneousChainsIso A).hom.f 1 ((chainsIso₁ A).inv (single g a)) =
      Rep.coinvariantsTensorMk A ((Rep.barComplex k G).X 1) a
        (single (fun _ : Fin 1 ↦ g) (MonoidAlgebra.single 1 1)) := by
  refine Eq.trans (congrArg _ ?_) (inhomogeneousChainsIso_hom_f_single 1 (fun _ ↦ g) a)
  -- `chainsIso₁ A` relabels the one-entry tuples by their entry.
  simp only [chainsIso₁, LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, domLCongr_symm,
    LinearEquiv.coe_toLinearMap]
  rw [domLCongr_single, Equiv.funUnique_symm_apply, funext (uniqueElim_const (ι := Fin 1) g)]

end TauCeti.groupHomology

namespace Rep

variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G)

/-- **Group homology from a projective resolution, through a comparison map.** For a projective
resolution `P` of the trivial representation `k` and a chain map `φ` from the bar resolution to `P`
lying over the identity of `k`, `groupHomologyIso A n P` is the map on homology induced by the
identification of the inhomogeneous chains with `(A ⊗ bar)_G` followed by `A ⊗ φ`. -/
theorem groupHomologyIso_hom_eq_homologyMap (P : ProjectiveResolution (Rep.trivial k G k))
    (φ : Rep.barComplex k G ⟶ P.complex)
    (comm : φ.f 0 ≫ P.π.f 0 = (Rep.barResolution k G).π.f 0) (n : ℕ) :
    (groupHomologyIso A n P).hom = HomologicalComplex.homologyMap
      ((groupHomology.inhomogeneousChainsIso A).hom ≫
        (((Rep.coinvariantsTensor k G).obj A).mapHomologicalComplex _).map φ) n := by
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (𝟙 _)
    (Rep.barResolution k G) P φ (comm.trans (Category.comp_id _).symm)
    ((Rep.coinvariantsTensor k G).obj A) n
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  -- `groupHomologyIso` is `groupHomologyIsoTor` followed by the `Tor` computation from `P`,
  -- and `groupHomologyIsoTor` is the inhomogeneous chain isomorphism followed by the inverse
  -- `Tor` computation from the bar resolution.
  have h₁ : (groupHomologyIso A n P).hom = _ := Iso.trans_hom _ _
  have h₂ : (groupHomologyIsoTor A n).hom = _ := Iso.trans_hom _ _
  rw [h₁, h₂, Iso.symm_hom, isoOfQuasiIsoAt_hom, HomologicalComplex.homologyMap_comp]
  -- The homotopy equivalence `HomotopyEquiv.ofIso e` has forward map `e.hom` by definition, and
  -- `groupHomology A n` is the homology of the inhomogeneous chains by definition; `exact`
  -- compares these presentations up to unfolding.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Iso.inv_comp_eq _).2 h))

/-- For the bar resolution, the group homology isomorphism is induced by the identification of
inhomogeneous chains with the coinvariants of the bar complex tensored with `A`. -/
theorem groupHomologyIso_barResolution_hom (n : ℕ) :
    (groupHomologyIso A n (barResolution k G)).hom =
      HomologicalComplex.homologyMap (groupHomology.inhomogeneousChainsIso A).hom n := by
  let X : ChainComplex (Rep.{u} k G) ℕ := barComplex k G
  have h₀ : HomologicalComplex.Hom.f (𝟙 X) 0 ≫ (barResolution k G).π.f 0 =
      (barResolution k G).π.f 0 := Category.id_comp _
  let t := (groupHomology.inhomogeneousChainsIso A).hom
  have hid := (((coinvariantsTensor k G).obj A).mapHomologicalComplex
    (ComplexShape.down ℕ)).map_id X
  exact (A.groupHomologyIso_hom_eq_homologyMap (barResolution k G) (𝟙 X) h₀ n).trans
    ((congrArg (fun f ↦ HomologicalComplex.homologyMap (t ≫ f) n) hid).trans
      (congrArg (HomologicalComplex.homologyMap · n) (Category.comp_id t)))

section LowDegree

open Finsupp groupHomology

/-! ### Classes in degree one -/

variable {A} in
/-- Let `P` be a projective resolution and let `a : A` be fixed by `h`. Take `c c' : P₁` with
`d c = h • e - e` and `d c' = h • e' - e'`, where `e` and `e'` have the same augmentation. Then the
cycles `a ⊗ c` and `a ⊗ c'` of `(A ⊗ P)_G` are homologous. -/
theorem _root_.CategoryTheory.ProjectiveResolution.homologyπ_eq_of_iCycles_eq_coinvariantsTensorMk
    {Z : Rep.{u} k G} (P : ProjectiveResolution Z)
    {h : G} {a : A} (ha : A.ρ h a = a) {e e' : P.complex.X 0}
    (he : (P.π.f 0).hom e = (P.π.f 0).hom e') {c c' : P.complex.X 1}
    (hc : (P.complex.d 1 0).hom c = (P.complex.X 0).ρ h e - e)
    (hc' : (P.complex.d 1 0).hom c' = (P.complex.X 0).ρ h e' - e')
    {z z' : (P.complex.coinvariantsTensorObj A).cycles 1}
    (hz : (P.complex.coinvariantsTensorObj A).iCycles 1 z =
      coinvariantsTensorMk A (P.complex.X 1) a c)
    (hz' : (P.complex.coinvariantsTensorObj A).iCycles 1 z' =
      coinvariantsTensorMk A (P.complex.X 1) a c') :
    (P.complex.coinvariantsTensorObj A).homologyπ 1 z =
      (P.complex.coinvariantsTensorObj A).homologyπ 1 z' := by
  -- `e - e' = d b`, and `c - c' - (h • b - b)` is a cycle, so it is `d t`.
  obtain ⟨b, hb⟩ := ((exact_iff_function_exact _).1 P.exact₀ (e - e')).1
    (by rw [map_sub, he, sub_self])
  obtain ⟨t, ht⟩ := ((exact_iff_function_exact _).1 (P.exact_succ 0)
      (c - c' - ((P.complex.X 1).ρ h b - b))).1 (by
    simp only [map_sub, hc, hc', Rep.hom_comm_apply, hb]
    abel)
  -- In the coinvariants `a ⊗ h • b = a ⊗ b`, so `a ⊗ c - a ⊗ c'` is the boundary of `a ⊗ t`.
  refine (P.complex.coinvariantsTensorObj A).moduleCat_homologyπ_eq_of_iCycles_sub_eq_d
    (coinvariantsTensorMk A (P.complex.X 2) a t) ?_
  rw [Functor.mapHomologicalComplex_obj_d, coinvariantsTensor_obj_map_coinvariantsTensorMk, hz,
    hz', ht]
  simp only [map_sub, A.coinvariantsTensorMk_ρ_right ha, sub_self, sub_zero]

/-- **A degree-one class of group homology in a projective resolution.** Let `P` be a projective
resolution of the trivial representation `k`, let `e : P₀` have augmentation `1`, and let `c : P₁`
satisfy `d c = h • e - e`. For `a : A` fixed by `h`, `groupHomologyIso A 1 P` sends the class of the
`1`-cycle `a [h]` to the class of the cycle `a ⊗ c` of `(A ⊗ P)_G`. -/
theorem groupHomologyIso_hom_H1π_single
    (P : ProjectiveResolution (Rep.trivial k G k)) {h : G} {a : A} (ha : A.ρ h a = a)
    {e : P.complex.X 0} (he : (P.π.f 0).hom e = (1 : k)) {c : P.complex.X 1}
    (hc : (P.complex.d 1 0).hom c = (P.complex.X 0).ρ h e - e)
    {z : (P.complex.coinvariantsTensorObj A).cycles 1}
    (hz : (P.complex.coinvariantsTensorObj A).iCycles 1 z =
      coinvariantsTensorMk A (P.complex.X 1) a c) :
    (groupHomologyIso A 1 P).hom (H1π A (TauCeti.groupHomology.cycles₁Single ha)) =
      (P.complex.coinvariantsTensorObj A).homologyπ 1 z := by
  -- The complex of `barResolution k G` is `barComplex k G` by definition.
  let φ : barComplex k G ⟶ P.complex := ProjectiveResolution.lift (𝟙 _) (barResolution k G) P
  have hφ : φ.f 0 ≫ P.π.f 0 = (barResolution k G).π.f 0 :=
    (ProjectiveResolution.lift_commutes_zero (𝟙 _) (barResolution k G) P).trans
      (Category.comp_id _)
  let ψ := (inhomogeneousChainsIso A).hom ≫
    (((coinvariantsTensor k G).obj A).mapHomologicalComplex _).map φ
  let x : cycles₁ A := TauCeti.groupHomology.cycles₁Single ha
  -- In the bar resolution `[]` has augmentation `1` and `d [h] = h • [] - []`.
  let e₀ : (barComplex k G).X 0 := single (default : Fin 0 → G) (MonoidAlgebra.single 1 1)
  let c₀ : (barComplex k G).X 1 := single (fun _ : Fin 1 ↦ h) (MonoidAlgebra.single 1 1)
  have hd : ((barComplex k G).d 1 0).hom c₀ = ((barComplex k G).X 0).ρ h e₀ - e₀ :=
    TauCeti.Rep.barComplex.d_one_zero_single h
  have hx : (P.complex.coinvariantsTensorObj A).iCycles 1
      (HomologicalComplex.cyclesMap ψ 1 ((isoCycles₁ A).inv x)) =
        coinvariantsTensorMk A (P.complex.X 1) a ((φ.f 1).hom c₀) := by
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, HomologicalComplex.comp_f,
      ModuleCat.comp_apply,
      isoCycles₁_inv_comp_iCycles_apply, TauCeti.groupHomology.coe_cycles₁Single,
      TauCeti.groupHomology.inhomogeneousChainsIso_hom_f_one_chainsIso₁_inv_single,
      Functor.mapHomologicalComplex_map_f, coinvariantsTensor_obj_map_coinvariantsTensorMk]
  have hH : (groupHomologyIso A 1 P).hom (H1π A x) =
      (P.complex.coinvariantsTensorObj A).homologyπ 1
        (HomologicalComplex.cyclesMap ψ 1 ((isoCycles₁ A).inv x)) := by
    rw [groupHomologyIso_hom_eq_homologyMap A P φ hφ 1, H1π, ModuleCat.comp_apply]
    exact HomologicalComplex.moduleCat_homologyMap_homologyπ ψ 1 _
  rw [hH]
  refine P.homologyπ_eq_of_iCycles_eq_coinvariantsTensorMk ha (e := (φ.f 0).hom e₀) ?_ ?_ hc hx hz
  · have hε := congr($(hφ).hom e₀)
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hε
    rw [he]
    exact hε.trans (TauCeti.Rep.barResolution_π_f_zero_single _ _ _)
  · rw [φ.comm_apply 1 0 c₀, hd, map_sub, Rep.hom_comm_apply]

end LowDegree

end Rep

namespace groupHomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- The inhomogeneous chains with coefficients in a representation that is projective over `k` are
projective `k`-modules. -/
instance projective_inhomogeneousChains_X (A : Rep.{u} k G) [Module.Projective k A] (n : ℕ) :
    Projective ((inhomogeneousChains A).X n) := by
  -- The `n`-chains are `ModuleCat.of k ((Fin n → G) →₀ A)` by definition of `inhomogeneousChains`;
  -- `exact` relies on this.
  have h : Projective (ModuleCat.of k ((Fin n → G) →₀ A)) := inferInstance
  exact h

end groupHomology
