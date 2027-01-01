/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Kronecker
public import TauCeti.RepresentationTheory.Rep.Ihom
public import TauCeti.Algebra.Homology.Embedding.Regrade
public import TauCeti.Algebra.Homology.Kronecker
public import Mathlib.Algebra.Category.ModuleCat.Injective

/-!
# Linear duality of Tate cohomology

For a finite group, the Tate complex of the contragredient `Homₖ(M, V)`, with trivial action
on the target module `V`, is the `V`-valued dual of the original Tate complex with the indices
related by `i ↦ -1 - i`. The two sides of the norm splice exchange roles. If `V` is injective,
this gives the corresponding duality on Tate cohomology. The coefficients are the internal
hom into the trivial representation on `V`. For `V = k`,
`Representation.linHom_trivial_eq_dual` identifies these coefficients with the scalar
contragredient, giving ordinary linear duality when `k` is self-injective, for example a field.

The comparison uses Mathlib's inhomogeneous chain and cochain complexes,
`Rep.sum_inhomogeneousCochains_d_eq_sum_inhomogeneousChains_d` for their adjointness, and the
Kronecker equivalence `TauCeti.ChainComplex.kroneckerEquiv` for homology with
injective coefficients.
It is natural under change of coefficients and group isomorphisms, with the contragredient
map on the dual coefficient modules.

## Main results

* `tateComplexDualIso`: the reflected duality isomorphism of Tate complexes.
* `tateCohomologyDualEquiv`: cohomology of the dual representation identifies with the
  module of linear maps from cohomology of the original representation in complementary degree.
* `tateCohomologyDualEquiv_map`: naturality of the cohomology pairing under transpose
  morphisms and inverse group isomorphisms.
-/

public noncomputable section

open CategoryTheory HomologicalComplex ComplexShape Finsupp TauCeti

namespace Rep

universe u

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] (M : Rep k G)
  (V : Type u) [AddCommGroup V] [Module k V]

-- Compute the reflected degree in constructor form so the two component types reduce directly.
private def tateDualDegree : ℤ → ℤ
  | .ofNat n => .negSucc n
  | .negSucc n => .ofNat n

private theorem add_tateDualDegree (i : ℤ) : i + tateDualDegree i = -1 := by
  cases i <;> simp only [tateDualDegree, Int.ofNat_eq_natCast] <;> omega

private theorem eq_tateDualDegree {i j : ℤ} (h : i + j = -1) : j = tateDualDegree i := by
  have := add_tateDualDegree i
  omega

private def tateComplexDualEquivAt : (i : ℤ) →
    (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).X i ≃ₗ[k]
      ((tateComplex M).X (tateDualDegree i) ⟶ ModuleCat.of k V)
  | .ofNat n => by
    classical
    exact Finsupp.lsum k ≪≫ₗ (ModuleCat.homLinearEquiv
      (M := ModuleCat.of k ((Fin n → G) →₀ M)) (N := ModuleCat.of k V)).symm
  | .negSucc n => by
    classical
    exact Finsupp.linearEquivFunOnFinite k (M →ₗ[k] V) (Fin n → G) ≪≫ₗ
      LinearMap.lsum k (fun _ : Fin n → G ↦ M) k ≪≫ₗ
      (ModuleCat.homLinearEquiv (M := ModuleCat.of k ((Fin n → G) → M))
        (N := ModuleCat.of k V)).symm

/-- In each degree the Tate complex of the contragredient `Homₖ(M, V)` identifies with the
`V`-valued dual of the original complex in complementary degree. In nonnegative degrees this
is the dual of a direct sum, and in negative degrees it is the dual of a finite product. -/
def tateComplexDualEquiv (i j : ℤ) (h : i + j = -1) :
    (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).X i ≃ₗ[k]
      ((tateComplex M).X j ⟶ ModuleCat.of k V) :=
  (eq_tateDualDegree h).symm ▸ tateComplexDualEquivAt M V i

-- At the computed complementary degrees the transport is along reflexivity.
private theorem tateComplexDualEquiv_ofNat_hom_apply (n : ℕ)
    (f : (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).X (n : ℤ))
    (c : (tateComplex M).X (-(n + 1 : ℤ))) :
    (tateComplexDualEquiv M V (n : ℤ) (-(n + 1 : ℤ)) (by omega) f).hom c =
      Finsupp.lsum k f c :=
  rfl

open scoped Classical in
private theorem tateComplexDualEquiv_negSucc_hom_apply (n : ℕ)
    (f : (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).X (-(n + 1 : ℤ)))
    (x : (tateComplex M).X (n : ℤ)) :
    (tateComplexDualEquiv M V (-(n + 1 : ℤ)) (n : ℤ) (by omega) f).hom x =
      (LinearMap.lsum k (fun _ : Fin n → G ↦ M) k
        (Finsupp.linearEquivFunOnFinite k (M →ₗ[k] V) (Fin n → G) f)) x :=
  rfl

/-- In nonnegative degree the pairing evaluates an inhomogeneous cochain on a single bar chain. -/
@[simp↓]
theorem tateComplexDualEquiv_ofNat_single (n : ℕ)
    (f : (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).X (n : ℤ))
    (g : Fin n → G) (x : M) :
    (tateComplexDualEquiv M V (n : ℤ) (-(n + 1 : ℤ))
      (by omega) f).hom
        (Finsupp.single g x) = f g x := by
  classical
  rw [tateComplexDualEquiv_ofNat_hom_apply, Finsupp.lsum_single]

/-- In negative degree the pairing evaluates a single bar chain on an inhomogeneous cochain. -/
@[simp↓]
theorem tateComplexDualEquiv_negSucc_single (n : ℕ)
    (g : Fin n → G) (f : M →ₗ[k] V)
    (x : (tateComplex M).X (n : ℤ)) :
    (tateComplexDualEquiv M V (-(n + 1 : ℤ)) (n : ℤ)
      (by omega) (Finsupp.single g f)).hom x =
        f (x g) := by
  classical
  rw [tateComplexDualEquiv_negSucc_hom_apply, Finsupp.linearEquivFunOnFinite_single]
  simp [LinearMap.lsum_apply, Pi.single_apply, DFunLike.ite_apply]

/-- At the norm splice, the degree-zero pairing evaluates on a single bar chain. -/
@[simp↓]
theorem tateComplexDualEquiv_zero_single
    (f : (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).X 0)
    (g : Fin 0 → G) (x : M) :
    (tateComplexDualEquiv M V 0 (-1) (by decide) f).hom (Finsupp.single g x) = f g x :=
  tateComplexDualEquiv_ofNat_single M V 0 f g x

/-- At the norm splice, a degree-minus-one singleton evaluates on a degree-zero cochain. -/
@[simp↓]
theorem tateComplexDualEquiv_neg_one_single
    (g : Fin 0 → G) (f : M →ₗ[k] V) (x : (tateComplex M).X 0) :
    (tateComplexDualEquiv M V (-1) 0 (by decide) (Finsupp.single g f)).hom x = f (x g) :=
  tateComplexDualEquiv_negSucc_single M V 0 g f x

open _root_.groupCohomology groupHomology in
private theorem tateComplexDualEquiv_d_ofNat (n : ℕ)
    (f : (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).X (n : ℤ)) :
    tateComplexDualEquiv M V (n.succ : ℤ) (-(n.succ + 1 : ℤ)) (by omega)
        (inhomogeneousCochains.d (Rep.of (M.ρ.linHom (Representation.trivial k G V))) n f) =
      inhomogeneousChains.d M n ≫ tateComplexDualEquiv M V (n : ℤ) (-(n + 1 : ℤ))
        (by omega) f := by
  classical
  apply ModuleCat.hom_ext
  ext c
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, tateComplexDualEquiv_ofNat_hom_apply M V (n + 1),
    tateComplexDualEquiv_ofNat_hom_apply M V n]
  rw [Finsupp.lsum_apply, Finsupp.lsum_apply]
  exact M.sum_inhomogeneousCochains_d_eq_sum_inhomogeneousChains_d (N := V) n f c

open _root_.groupCohomology groupHomology MonoidalCategory in
private theorem tateComplexDualEquiv_d_negSucc (n : ℕ)
    (f : (Fin (n + 1) → G) →₀ (M →ₗ[k] V)) :
    tateComplexDualEquiv M V (-(n + 1 : ℤ)) (n : ℤ) (by omega)
        (inhomogeneousChains.d (Rep.of (M.ρ.linHom (Representation.trivial k G V))) n f) =
      inhomogeneousCochains.d M n ≫ tateComplexDualEquiv M V (-(n.succ + 1 : ℤ))
        (n.succ : ℤ) (by omega) f := by
  classical
  apply ModuleCat.hom_ext
  ext x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, tateComplexDualEquiv_negSucc_hom_apply M V n,
    tateComplexDualEquiv_negSucc_hom_apply M V (n + 1)]
  simp only [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Finsupp.linearEquivFunOnFinite_apply]
  let D := Rep.of (M.ρ.linHom (Representation.trivial k G V))
  let T := Rep.trivial k G V
  let η : M ⟶ (Rep.ihom D).obj T :=
    Rep.tensorHomEquiv D M T ((β_ D M).hom ≫ (ihom.ev M).app T)
  -- Currying the swapped evaluation map sends a vector to evaluation at that vector.
  -- Unfold the internal-hom carrier to apply the resulting linear map to φ.
  have hη (y : M) (φ : M →ₗ[k] V) :
      (show (M →ₗ[k] V) →ₗ[k] V from η.hom y) φ = φ y := rfl
  have he := D.sum_inhomogeneousCochains_d_eq_sum_inhomogeneousChains_d (N := V) n (η.hom ∘ x) f
  rw [Finsupp.sum_fintype, Finsupp.sum_fintype] at he
  · refine (Finset.sum_congr rfl fun g _ ↦ (hη _ _).symm).trans (he.symm.trans ?_)
    apply Finset.sum_congr rfl
    intro g _
    have hd := TauCeti.groupCohomology.inhomogeneousCochains_d_comp_hom η n x g
    exact (congrArg (fun ℓ : (M →ₗ[k] V) →ₗ[k] V ↦ ℓ (f g)) hd).trans (hη _ _)
  · exact fun _ ↦ map_zero _
  · exact fun _ ↦ map_zero _

private theorem tateComplexDualEquiv_d_norm
    (f : (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).X (-1)) :
    tateComplexDualEquiv M V 0 (-1) (by decide)
        ((tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).d (-1) 0 f) =
      (tateComplex M).d (-1) 0 ≫ tateComplexDualEquiv M V (-1) 0 (by decide) f := by
  classical
  rw [tateComplex_d_neg_one (Rep.of (M.ρ.linHom (Representation.trivial k G V))),
    tateComplex_d_neg_one M]
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, Preadditive.comp_add]
  | single g φ =>
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro g'
    ext x
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ModuleCat.hom_comp]
    rw [tateComplexDualEquiv_zero_single M V, tateComplexDualEquiv_neg_one_single M V]
    rw [Rep.tateNorm_eq, Rep.tateNorm_eq]
    -- The norm splice acts on a singleton by a constant cochain. Expose the underlying
    -- linear maps of the two ModuleCat morphisms to use the singleton formula for lsum.
    change (((Finsupp.lsum k)
      (fun _ ↦ LinearMap.pi fun _ ↦ (M.ρ.linHom (Representation.trivial k G V)).norm)
      (Finsupp.single g φ)) g') x =
        φ (((Finsupp.lsum k) (fun _ ↦ LinearMap.pi fun _ ↦ M.ρ.norm) (Finsupp.single g' x)) g)
    rw [Finsupp.lsum_single, Finsupp.lsum_single, LinearMap.pi_apply, LinearMap.pi_apply]
    simp only [Representation.norm, LinearMap.sum_apply,
      Representation.linHom_apply, Representation.trivial_apply, LinearMap.comp_apply, map_sum]
    exact Fintype.sum_equiv (Equiv.inv G) _ _ (by intro a; simp)

/-- The differentials of the two Tate complexes are transposes under the complementary
degree pairings. This includes the differential given by the norm. -/
theorem tateComplexDualEquiv_d (i i' j j' : ℤ) (hi : i + 1 = i')
    (h : i + j = -1) (h' : i' + j' = -1)
    (f : (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).X i) :
    tateComplexDualEquiv M V i' j' h'
      ((tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).d i i' f) =
      (tateComplex M).d j' j ≫ tateComplexDualEquiv M V i j h f := by
  subst i'
  obtain rfl := eq_tateDualDegree h
  obtain rfl := eq_tateDualDegree h'
  cases i with
  | ofNat n =>
    -- The reflected degree is a chain degree, with the arrows reversed.
    change tateComplexDualEquiv M V (n + 1 : ℤ) (-(n + 2 : ℤ)) _
        ((tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).d n (n + 1 : ℤ) f) =
      (tateComplex M).d (-(n + 2 : ℤ)) (-(n + 1 : ℤ)) ≫
        tateComplexDualEquiv M V n (-(n + 1 : ℤ)) _ f
    rw [tateComplex_d_ofNat, tateComplex_d_neg, groupCohomology.inhomogeneousCochains.d_def,
      groupHomology.inhomogeneousChains.d_def]
    exact tateComplexDualEquiv_d_ofNat M V n f
  | negSucc n =>
    cases n with
    | zero => exact tateComplexDualEquiv_d_norm M V f
    | succ n =>
      -- The reflected degree is a cochain degree, with the arrows reversed.
      change tateComplexDualEquiv M V (-(n + 1 : ℤ)) n _
          ((tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).d
            (-(n + 2 : ℤ)) (-(n + 1 : ℤ)) f) =
        (tateComplex M).d n (n + 1 : ℤ) ≫
          tateComplexDualEquiv M V (-(n + 2 : ℤ)) (n + 1 : ℤ) _ f
      rw [tateComplex_d_neg, tateComplex_d_ofNat, groupHomology.inhomogeneousChains.d_def,
        groupCohomology.inhomogeneousCochains.d_def]
      exact tateComplexDualEquiv_d_negSucc M V n f

/-- The Tate complex of the contragredient `Homₖ(M, V)` is the `V`-valued dual of the original
Tate complex, read in complementary degrees `i` and `-1-i`. -/
def tateComplexDualIso :
    tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V))) ≅
      _root_.ChainComplex.linearYonedaObj
        ((tateComplex M).restriction (embeddingDownUpSub ℤ (-1))) k (ModuleCat.of k V) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (tateComplexDualEquiv M V i ((embeddingDownUpSub ℤ (-1)).f i)
      (by simp)).toModuleIso)
    (fun i j hij ↦ by
      ext f : 2
      exact (tateComplexDualEquiv_d M V i j _ _ hij (by simp) (by simp) f).symm)

-- Use explicitly with rw: simp normalizes the linear Yoneda complex carrier type.
/-- The component of the duality isomorphism is the complementary degree evaluation pairing. -/
theorem tateComplexDualIso_hom_f_apply (i : ℤ)
    (x : (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).X i) :
    (tateComplexDualIso M V).hom.f i x =
      tateComplexDualEquiv M V i ((embeddingDownUpSub ℤ (-1)).f i) (by simp) x :=
  (rfl)

/-- Tate cohomology with coefficients in the contragredient `Homₖ(M, V)` is the module of
linear maps from Tate cohomology of `M` in the complementary degree to the injective target
`V`. The index relation `i + j = -1` comes from the placement of the norm in the Tate complex. -/
def tateCohomologyDualEquiv [Injective (ModuleCat.of k V)] (i j : ℤ) (h : i + j = -1) :
    tateCohomology (Rep.of (M.ρ.linHom (Representation.trivial k G V))) i ≃ₗ[k]
      (tateCohomology M j →ₗ[k] V) :=
  (homologyMapIso (tateComplexDualIso M V) i).toLinearEquiv ≪≫ₗ
    TauCeti.ChainComplex.kroneckerEquiv k
      ((tateComplex M).restriction (embeddingDownUpSub ℤ (-1))) (ModuleCat.of k V) i ≪≫ₗ
    ModuleCat.homLinearEquiv ≪≫ₗ
    LinearEquiv.arrowCongr ((tateComplex M).restrictionHomologyIso (embeddingDownUpSub ℤ (-1))
      (i + 1) i (i - 1) (by simp) (by simp) (i' := j - 1) (j' := j) (k' := j + 1)
      (by simp; omega) (by simp; omega) (by simp; omega)
      (by simp) (by simp)).toLinearEquiv (.refl k V)

/-- The duality on Tate cohomology evaluates representatives using the pairing on the Tate
complex. In particular its value is independent of the chosen cycle representatives. -/
@[simp]
theorem tateCohomologyDualEquiv_homologyπ [Injective (ModuleCat.of k V)] (i j : ℤ)
    (h : i + j = -1)
    (φ : (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).cycles i)
    (x : (tateComplex M).cycles j) :
    tateCohomologyDualEquiv M V i j h
        ((tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).homologyπ i φ)
        ((tateComplex M).homologyπ j x) =
      (tateComplexDualEquiv M V i j h
        ((tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).iCycles i φ)).hom
        ((tateComplex M).iCycles j x) := by
  have hj : j = (embeddingDownUpSub ℤ (-1)).f i := by simp; omega
  subst j
  simp only [tateCohomologyDualEquiv, LinearEquiv.trans_apply, LinearEquiv.arrowCongr_apply,
    LinearEquiv.refl_apply, Iso.toLinearEquiv_apply, Iso.toLinearEquiv_symm, Iso.symm_hom,
    homologyMapIso_hom]
  rw [moduleCat_homologyMap_homologyπ]
  -- Compose restriction transport with the homology projection before evaluating at the cycle.
  rw [← ModuleCat.comp_apply _ _ x, homologyπ_restrictionHomologyIso_inv]
  rw [ModuleCat.comp_apply, ModuleCat.homLinearEquiv_apply]
  rw [AddEquiv.toFun_eq_coe, ModuleCat.homAddEquiv_apply]
  simp only [TauCeti.ChainComplex.kroneckerEquiv_apply]
  rw [TauCeti.ChainComplex.kronecker_homologyπ_homologyπ, moduleCat_iCycles_cyclesMap_apply]
  rw [tateComplexDualIso_hom_f_apply]
  congr 1
  rw [← ModuleCat.comp_apply, restrictionCyclesIso_inv_iCycles]
  rw [restrictionXIso, eqToIso_refl, Iso.refl_inv, ConcreteCategory.comp_apply]
  -- The restricted component is the original component at the image degree.
  exact ModuleCat.id_apply ((tateComplex M).X ((embeddingDownUpSub ℤ (-1)).f i)) _

section Naturality

open TauCeti.TateCohomology (cochainsMap_f_negSucc cochainsMap_f_ofNat_apply)

variable {H : Type u} [Group H] [Fintype H] (N : Rep k H) (e : G ≃* H)
    (a : M ⟶ Rep.res (e : G →* H) N)
    (b : Rep.of (N.ρ.linHom (Representation.trivial k H V)) ⟶
      Rep.res (e.symm : H →* G) (Rep.of (M.ρ.linHom (Representation.trivial k G V))))
    (hab : ∀ (φ : N →ₗ[k] V) (x : M), b.hom φ x = φ (a.hom x))

include hab

/-- Transpose-compatible morphisms of representations along inverse group isomorphisms
induce transpose-compatible morphisms of Tate complexes. -/
theorem tateComplexDualEquiv_cochainsMap (i j : ℤ) (h : i + j = -1)
    (f : (tateComplex (Rep.of (N.ρ.linHom (Representation.trivial k H V)))).X i) :
    tateComplexDualEquiv M V i j h ((_root_.TateCohomology.cochainsMap e.symm b).f i f) =
      (_root_.TateCohomology.cochainsMap e a).f j ≫ tateComplexDualEquiv N V i j h f := by
  classical
  obtain rfl := eq_tateDualDegree h
  cases i with
  | ofNat n =>
    -- Present the computed complementary index in the form used by the component lemmas.
    change tateComplexDualEquiv M V (n : ℤ) (-(n + 1 : ℤ)) h
        ((_root_.TateCohomology.cochainsMap e.symm b).f (n : ℤ) f) =
      (_root_.TateCohomology.cochainsMap e a).f (-(n + 1 : ℤ)) ≫
        tateComplexDualEquiv N V (n : ℤ) (-(n + 1 : ℤ)) h f
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro g
    ext x
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ModuleCat.hom_comp]
    rw [tateComplexDualEquiv_ofNat_single M V n]
    rw [cochainsMap_f_negSucc a, groupHomology.chainsMap_f_single,
      tateComplexDualEquiv_ofNat_single N V n, cochainsMap_f_ofNat_apply b]
    rw [MulEquiv.symm_symm]
    exact hab (f (e ∘ g)) x
  | negSucc n =>
    -- Present the computed complementary index as a natural number cast.
    change tateComplexDualEquiv M V (-(n + 1 : ℤ)) (n : ℤ) h
        ((_root_.TateCohomology.cochainsMap e.symm b).f (-(n + 1 : ℤ)) f) =
      (_root_.TateCohomology.cochainsMap e a).f (n : ℤ) ≫
        tateComplexDualEquiv N V (-(n + 1 : ℤ)) (n : ℤ) h f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, Preadditive.comp_add]
    | single g φ =>
      apply ModuleCat.hom_ext
      ext x
      simp only [LinearMap.comp_apply, ModuleCat.hom_comp]
      rw [cochainsMap_f_negSucc b,
        groupHomology.chainsMap_f_single, tateComplexDualEquiv_negSucc_single M V n,
        tateComplexDualEquiv_negSucc_single N V n, cochainsMap_f_ofNat_apply a]
      exact hab φ (x (e.symm ∘ g))

/-- The linear duality is natural in morphisms of representations, including change of groups
along a group isomorphism: the maps induced by transposes are themselves transposes. -/
theorem tateCohomologyDualEquiv_map [Injective (ModuleCat.of k V)] (i j : ℤ) (h : i + j = -1)
    (f : tateCohomology (Rep.of (N.ρ.linHom (Representation.trivial k H V))) i)
    (x : tateCohomology M j) :
    tateCohomologyDualEquiv M V i j h (_root_.TateCohomology.map e.symm b i f) x =
      tateCohomologyDualEquiv N V i j h f (_root_.TateCohomology.map e a j x) := by
  let C := tateComplex (Rep.of (N.ρ.linHom (Representation.trivial k H V)))
  obtain ⟨φ, rfl⟩ := C.moduleCat_homologyπ_surjective i f
  obtain ⟨z, rfl⟩ := (tateComplex M).moduleCat_homologyπ_surjective j x
  let α : C ⟶ tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V))) :=
    _root_.TateCohomology.cochainsMap e.symm b
  let β : tateComplex M ⟶ tateComplex N := _root_.TateCohomology.cochainsMap e a
  -- TateCohomology.map is the homology map of cochainsMap. The type annotations identify
  -- tateCohomology with the homology of tateComplex so the homologyπ rewrite can match.
  change tateCohomologyDualEquiv M V i j h (homologyMap α i (C.homologyπ i φ))
      ((tateComplex M).homologyπ j z) =
    tateCohomologyDualEquiv N V i j h (C.homologyπ i φ)
      (homologyMap β j ((tateComplex M).homologyπ j z))
  simp only [C, moduleCat_homologyMap_homologyπ, tateCohomologyDualEquiv_homologyπ,
    moduleCat_iCycles_cyclesMap_apply, α, β]
  rw [tateComplexDualEquiv_cochainsMap M V N e a b hab, ModuleCat.comp_apply]

end Naturality

/-- Under the ordinary Tate cohomology functors, pulling back a class along a transpose
is dual to pushing forward along the original morphism. -/
theorem tateCohomologyDualEquiv_naturality [Injective (ModuleCat.of k V)] {N : Rep k G}
    (a : M ⟶ N) (i j : ℤ) (h : i + j = -1)
    (φ : tateCohomology (Rep.of (N.ρ.linHom (Representation.trivial k G V))) i)
    (x : tateCohomology M j) :
    tateCohomologyDualEquiv M V i j h
        ((tateCohomologyFunctor i).map ((MonoidHom.id G).ihomTrivialPrecomp V a) φ) x =
      tateCohomologyDualEquiv N V i j h φ ((tateCohomologyFunctor j).map a x) := by
  let b : Rep.of (N.ρ.linHom (Representation.trivial k G V)) ⟶
      Rep.of (M.ρ.linHom (Representation.trivial k G V)) :=
    (MonoidHom.id G).ihomTrivialPrecomp V a
  -- Express the internal-hom transpose in the coefficient presentation of the pairing.
  change tateCohomologyDualEquiv M V i j h ((tateCohomologyFunctor i).map b φ) x = _
  simpa only [MulEquiv.refl_symm, TauCeti.TateCohomology.map_refl] using
    tateCohomologyDualEquiv_map M V N (MulEquiv.refl G) a b
      ((MonoidHom.id G).ihomTrivialPrecomp_hom_apply V a) i j h φ x

end Rep
