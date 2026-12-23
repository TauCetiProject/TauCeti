/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Kronecker
public import TauCeti.RepresentationTheory.Rep.Dual
public import TauCeti.Algebra.Homology.Embedding.Regrade
public import TauCeti.Algebra.Homology.Kronecker
import Mathlib.Algebra.Category.ModuleCat.Injective
public import TauCeti.Algebra.Module.Injective.DivisionRing

/-!
# Linear duality of Tate cohomology

For a finite group, the Tate complex of a contragredient representation is the linear dual
of the original Tate complex with the indices related by `i ↦ -1 - i`. The two sides of the
norm splice exchange roles. Over a field this gives the duality between Tate cohomology in
degree `i` and Tate cohomology of the dual representation in degree `-1 - i`.
The construction also applies over any self-injective commutative coefficient ring.

The comparison uses Mathlib's inhomogeneous chain and cochain complexes,
`Rep.sum_inhomogeneousCochains_d_eq_sum_inhomogeneousChains_d` for their adjointness, and the
Kronecker equivalence `TauCeti.ChainComplex.kroneckerEquiv` for homology with
injective coefficients.
It is natural under change of coefficients and group isomorphisms, with the contragredient
map on the dual coefficient modules.

## Main results

* `tateComplexDualIso`: the reflected duality isomorphism of Tate complexes.
* `tateCohomologyDualEquiv`: cohomology of the dual representation identifies with the
  linear dual of cohomology of the original representation in the complementary degree.
* `tateCohomologyDualEquiv_map`: naturality of the cohomology pairing under transpose
  morphisms and inverse group isomorphisms.
-/

public noncomputable section

open CategoryTheory HomologicalComplex ComplexShape Finsupp TauCeti

namespace Rep

universe u

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] (M : Rep k G)

/-- The Tate complex of the contragredient has, in each degree, the dual of the original
complex in complementary degree. In nonnegative degrees this is the dual of a direct sum;
in negative degrees it is the dual of a finite product. -/
def tateComplexDualEquiv : (i j : ℤ) → (h : i + j = -1) →
    (tateComplex M.dual).X i ≃ₗ[k] ((tateComplex M).X j ⟶ ModuleCat.of k k)
  | .ofNat n, j, h => by
    classical
    have hj : j = Int.negSucc n := by
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at h ⊢
      omega
    rw [hj]
    exact Finsupp.lsum k ≪≫ₗ (ModuleCat.homLinearEquiv
      (M := ModuleCat.of k ((Fin n → G) →₀ M)) (N := ModuleCat.of k k)).symm
  | .negSucc n, j, h => by
    classical
    have hj : j = (n : ℤ) := by
      simp only [Int.negSucc_eq] at h
      omega
    rw [hj]
    exact Finsupp.linearEquivFunOnFinite k (Module.Dual k M) (Fin n → G) ≪≫ₗ
      LinearMap.lsum k (fun _ : Fin n → G ↦ M) k ≪≫ₗ
      (ModuleCat.homLinearEquiv (M := ModuleCat.of k ((Fin n → G) → M))
        (N := ModuleCat.of k k)).symm

-- Use explicitly with rw: simp normalizes the dependent carrier types of the Tate complex.
/-- In nonnegative degree the pairing evaluates an inhomogeneous cochain on a single bar chain. -/
theorem tateComplexDualEquiv_ofNat_single (n : ℕ)
    (f : (tateComplex M.dual).X (n : ℤ)) (g : Fin n → G) (x : M) :
    (tateComplexDualEquiv M (Int.ofNat n) (Int.negSucc n)
      (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega) f).hom
        (Finsupp.single g x) = f g x := by
  classical
  rw [tateComplexDualEquiv]
  exact Finsupp.lsum_single k f g x

-- Use explicitly with rw, as for the nonnegative-degree formula.
/-- In negative degree the pairing evaluates a single bar chain on an inhomogeneous cochain. -/
theorem tateComplexDualEquiv_negSucc_single (n : ℕ)
    (g : Fin n → G) (f : Module.Dual k M)
    (x : (tateComplex M).X (n : ℤ)) :
    (tateComplexDualEquiv M (Int.negSucc n) (Int.ofNat n)
      (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega) (Finsupp.single g f)).hom x =
        f (x g) := by
  classical
  rw [tateComplexDualEquiv]
  -- Unfold the component equivalence to evaluate the finite product pairing on a singleton.
  change (LinearMap.lsum k (fun _ : Fin n → G ↦ M) k
    (Finsupp.linearEquivFunOnFinite k (Module.Dual k M) (Fin n → G) (Finsupp.single g f))) x =
      f (x g)
  rw [Finsupp.linearEquivFunOnFinite_single]
  simp [LinearMap.lsum_apply, Pi.single_apply, DFunLike.ite_apply]

open _root_.groupCohomology groupHomology in
private theorem tateComplexDualEquiv_d_ofNat (n : ℕ) (f : (tateComplex M.dual).X (Int.ofNat n)) :
    tateComplexDualEquiv M (Int.ofNat (n + 1)) (Int.negSucc (n + 1))
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega)
        (inhomogeneousCochains.d M.dual n f) =
      inhomogeneousChains.d M n ≫ tateComplexDualEquiv M (Int.ofNat n) (Int.negSucc n)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega) f := by
  classical
  apply ModuleCat.hom_ext
  ext c
  -- In these degrees the pairing is the evaluation of a cochain on a finitely supported chain.
  change Finsupp.lsum k (inhomogeneousCochains.d M.dual n f) c =
    Finsupp.lsum k f (inhomogeneousChains.d M n c)
  have he := M.sum_inhomogeneousCochains_d_eq_sum_inhomogeneousChains_d (N := k) n f c
  simp only [Finsupp.lsum_apply]
  -- The internal hom into the trivial representation has the contragredient action
  -- definitionally when evaluated on an element.
  exact he

open _root_.groupCohomology groupHomology in
private theorem tateComplexDualEquiv_d_negSucc (n : ℕ)
    (f : (tateComplex M.dual).X (Int.negSucc (n + 1))) :
    tateComplexDualEquiv M (Int.negSucc n) (Int.ofNat n)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega)
        (inhomogeneousChains.d M.dual n f) =
      inhomogeneousCochains.d M n ≫ tateComplexDualEquiv M (Int.negSucc (n + 1))
        (Int.ofNat (n + 1)) (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega) f := by
  classical
  apply ModuleCat.hom_ext
  ext x
  -- In negative degrees the pairing is a finite sum of evaluations on a cochain.
  change (LinearMap.lsum k (fun _ : Fin n → G ↦ M) k
      (Finsupp.linearEquivFunOnFinite k (Module.Dual k M) (Fin n → G)
        (inhomogeneousChains.d M.dual n f))) x =
    (LinearMap.lsum k (fun _ : Fin (n + 1) → G ↦ M) k
      (Finsupp.linearEquivFunOnFinite k (Module.Dual k M) (Fin (n + 1) → G) f))
        (inhomogeneousCochains.d M n x)
  simp only [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Finsupp.linearEquivFunOnFinite_apply]
  have he := M.dual.sum_inhomogeneousCochains_d_eq_sum_inhomogeneousChains_d (N := k) n
    (Module.Dual.eval k M ∘ x) f
  rw [Finsupp.sum_fintype _ _ (by
      intro g
      exact map_zero (show Module.Dual k M.dual from
        inhomogeneousCochains.d ((Rep.ihom M.dual).obj (Rep.trivial k G k)) n
          (Module.Dual.eval k M ∘ x) g)),
    Finsupp.sum_fintype _ _ (by
      intro g
      exact map_zero (Module.Dual.eval k M (x g)))] at he
  refine he.symm.trans ?_
  apply Finset.sum_congr rfl
  intro g _
  -- Evaluate in the double dual, unfolding the bundled internal-hom carrier.
  change (show Module.Dual k M.dual from
      (inhomogeneousCochains.d ((Rep.ihom M.dual).obj (Rep.trivial k G k)) n).hom
        (Module.Dual.eval k M ∘ x) g)
      ((show (Fin (n + 1) → G) →₀ Module.Dual k M from f) g) =
    (show (Fin (n + 1) → G) →₀ Module.Dual k M from f) g
      ((inhomogeneousCochains.d M n).hom x g)
  rw [inhomogeneousCochains.d_hom_apply, inhomogeneousCochains.d_hom_apply]
  erw [Rep.ihom_obj_trivial_ρ_apply]
  let φ : Module.Dual k M := (show (Fin (n + 1) → G) →₀ Module.Dual k M from f) g
  change ((Module.Dual.eval k M (x fun i ↦ g i.succ)).comp (M.ρ.dual (g 0)⁻¹) +
      ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) •
        Module.Dual.eval k M (x (Fin.contractNth j (· * ·) g))) φ =
    φ (M.ρ (g 0) (x fun i ↦ g i.succ) +
      ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) • x (Fin.contractNth j (· * ·) g))
  simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.Dual.eval_apply,
    map_add, map_sum, map_smul, inv_inv]

private theorem tateComplexDualEquiv_d_norm
    (f : (tateComplex M.dual).X (Int.negSucc 0)) :
    tateComplexDualEquiv M (Int.ofNat 0) (Int.negSucc 0) (by decide)
        ((tateComplex M.dual).d (Int.negSucc 0) (Int.ofNat 0) f) =
      (tateComplex M).d (Int.negSucc 0) (Int.ofNat 0) ≫
        tateComplexDualEquiv M (Int.negSucc 0) (Int.ofNat 0) (by decide) f := by
  classical
  rw [show (tateComplex M.dual).d (Int.negSucc 0) (Int.ofNat 0) =
    M.dual.tateNorm from tateComplex_d_neg_one M.dual,
    show (tateComplex M).d (Int.negSucc 0) (Int.ofNat 0) =
      M.tateNorm from tateComplex_d_neg_one M]
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, Preadditive.comp_add]
  | single g φ =>
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro g'
    ext x
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ModuleCat.hom_comp]
    rw [tateComplexDualEquiv_ofNat_single M 0]
    rw [tateComplexDualEquiv_negSucc_single M 0]
    rw [Rep.tateNorm_eq, Rep.tateNorm_eq]
    -- The norm splice acts on a singleton by a constant cochain. Expose the underlying
    -- linear maps of the two ModuleCat morphisms to use the singleton formula for lsum.
    change (((Finsupp.lsum k) (fun _ ↦ LinearMap.pi fun _ ↦ M.dual.ρ.norm)
      (Finsupp.single g φ)) g') x =
        φ (((Finsupp.lsum k) (fun _ ↦ LinearMap.pi fun _ ↦ M.ρ.norm) (Finsupp.single g' x)) g)
    rw [Finsupp.lsum_single, Finsupp.lsum_single, LinearMap.pi_apply, LinearMap.pi_apply]
    simp only [Representation.norm, LinearMap.sum_apply,
      Representation.dual_apply, Module.Dual.transpose_apply, map_sum]
    exact Fintype.sum_equiv (Equiv.inv G) _ _ (by intro a; simp)

/-- The differentials of the two Tate complexes are transposes under the complementary
degree pairings. This includes the differential given by the norm. -/
theorem tateComplexDualEquiv_d (i i' j j' : ℤ) (hi : i + 1 = i')
    (h : i + j = -1) (h' : i' + j' = -1) (f : (tateComplex M.dual).X i) :
    tateComplexDualEquiv M i' j' h' ((tateComplex M.dual).d i i' f) =
      (tateComplex M).d j' j ≫ tateComplexDualEquiv M i j h f := by
  cases i with
  | ofNat n =>
    have hi' : i' = Int.ofNat (n + 1) := by
      simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one] at hi ⊢
      omega
    have hj : j = Int.negSucc n := by
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at h ⊢
      omega
    have hj' : j' = Int.negSucc (n + 1) := by
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Nat.cast_add, Nat.cast_one] at hi h' ⊢
      omega
    clear hi
    subst i' j j'
    rw [show (tateComplex M.dual).d (Int.ofNat n) (Int.ofNat (n + 1)) =
      inhomogeneousCochains.d M.dual n from
        (tateComplex_d_ofNat M.dual n).trans (groupCohomology.inhomogeneousCochains.d_def _ _),
      show (tateComplex M).d (Int.negSucc (n + 1)) (Int.negSucc n) =
        groupHomology.inhomogeneousChains.d M n from
        (tateComplex_d_neg M n).trans (groupHomology.inhomogeneousChains.d_def _ _)]
    exact tateComplexDualEquiv_d_ofNat M n f
  | negSucc n =>
    cases n with
    | zero =>
      have hi' : i' = Int.ofNat 0 := by simp only [Int.ofNat_eq_natCast, Nat.cast_zero]; omega
      have hj : j = Int.ofNat 0 := by simp only [Int.ofNat_eq_natCast, Nat.cast_zero]; omega
      have hj' : j' = Int.negSucc 0 := by omega
      clear hi
      subst i' j j'
      exact tateComplexDualEquiv_d_norm M f
    | succ n =>
      have hi' : i' = Int.negSucc n := by omega
      have hj : j = Int.ofNat (n + 1) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Nat.cast_succ] at h ⊢
        omega
      have hj' : j' = Int.ofNat n := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Nat.cast_succ] at hi h' ⊢
        omega
      clear hi
      subst i' j j'
      rw [show (tateComplex M.dual).d (Int.negSucc (n + 1)) (Int.negSucc n) =
        groupHomology.inhomogeneousChains.d M.dual n from
          (tateComplex_d_neg M.dual n).trans (groupHomology.inhomogeneousChains.d_def _ _),
        show (tateComplex M).d (Int.ofNat n) (Int.ofNat (n + 1)) =
          inhomogeneousCochains.d M n from
          (tateComplex_d_ofNat M n).trans (groupCohomology.inhomogeneousCochains.d_def _ _)]
      exact tateComplexDualEquiv_d_negSucc M n f

/-- The Tate complex of the contragredient representation is the dual of the original Tate
complex, read in complementary degrees `i` and `-1-i`. -/
def tateComplexDualIso :
    tateComplex M.dual ≅
      _root_.ChainComplex.linearYonedaObj
        ((tateComplex M).restriction (embeddingDownIntUpIntSub (-1))) k (ModuleCat.of k k) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (tateComplexDualEquiv M i ((embeddingDownIntUpIntSub (-1)).f i)
      (by simp)).toModuleIso)
    (fun i j hij ↦ by
      ext f : 2
      exact (tateComplexDualEquiv_d M i j _ _ hij (by simp) (by simp) f).symm)

-- Use explicitly with rw: simp normalizes the linear Yoneda complex carrier type.
/-- The component of the duality isomorphism is the complementary degree evaluation pairing. -/
theorem tateComplexDualIso_hom_f_apply (i : ℤ) (x : (tateComplex M.dual).X i) :
    (tateComplexDualIso M).hom.f i x =
      tateComplexDualEquiv M i ((embeddingDownIntUpIntSub (-1)).f i) (by simp) x :=
  (rfl)

/-- Tate cohomology in complementary degrees is linearly dual over a self-injective
coefficient ring (in particular, a field). The index relation `i + j = -1` comes from
the placement of the norm in the Tate complex. -/
def tateCohomologyDualEquiv [Module.Injective k k] (i j : ℤ) (h : i + j = -1) :
    tateCohomology M.dual i ≃ₗ[k] Module.Dual k (tateCohomology M j) := by
  let e := embeddingDownIntUpIntSub (-1)
  let K := (tateComplex M).restriction e
  letI : CategoryTheory.Injective (ModuleCat.of k k) :=
    Module.injective_object_of_injective_module k k
  let E : K.homology i ≅ tateCohomology M j :=
    (tateComplex M).restrictionHomologyIso e (i + 1) i (i - 1) (by simp) (by simp)
      (i' := j - 1) (j' := j) (k' := j + 1) (by simp [e]; omega) (by simp [e]; omega)
      (by simp [e]; omega) (by simp) (by simp)
  exact (homologyMapIso (tateComplexDualIso M) i).toLinearEquiv ≪≫ₗ
    TauCeti.ChainComplex.kroneckerEquiv k K (ModuleCat.of k k) i ≪≫ₗ
    ModuleCat.homLinearEquiv ≪≫ₗ E.toLinearEquiv.symm.dualMap

/-- The duality on Tate cohomology evaluates representatives using the pairing on the Tate
complex. In particular its value is independent of the chosen cycle representatives. -/
@[simp]
theorem tateCohomologyDualEquiv_homologyπ [Module.Injective k k] (i j : ℤ)
    (h : i + j = -1) (φ : (tateComplex M.dual).cycles i) (x : (tateComplex M).cycles j) :
    tateCohomologyDualEquiv M i j h ((tateComplex M.dual).homologyπ i φ)
        ((tateComplex M).homologyπ j x) =
      (tateComplexDualEquiv M i j h ((tateComplex M.dual).iCycles i φ)).hom
        ((tateComplex M).iCycles j x) := by
  have hj : j = (embeddingDownIntUpIntSub (-1)).f i := by simp; omega
  subst j
  let : CategoryTheory.Injective (ModuleCat.of k k) :=
    Module.injective_object_of_injective_module k k
  unfold tateCohomologyDualEquiv
  simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    Iso.toLinearEquiv_apply, Iso.toLinearEquiv_symm, Iso.symm_hom, homologyMapIso_hom]
  rw [moduleCat_homologyMap_homologyπ, ← ModuleCat.comp_apply _ _ x,
    homologyπ_restrictionHomologyIso_inv, ModuleCat.comp_apply,
    TauCeti.ChainComplex.kroneckerEquiv_apply]
  -- The linear equivalence from morphisms to linear maps is evaluation of the same morphism.
  change (TauCeti.ChainComplex.kronecker k _ (ModuleCat.of k k) i _) _ = _
  rw [← ModuleCat.comp_apply, TauCeti.ChainComplex.kronecker_homologyπ,
    ModuleCat.comp_apply, moduleCat_iCycles_cyclesMap_apply, tateComplexDualIso_hom_f_apply]
  congr 1
  rw [← ModuleCat.comp_apply, restrictionCyclesIso_inv_iCycles, ModuleCat.comp_apply]
  rfl

section Components

variable {H : Type u} [Group H] [Fintype H] {N : Rep k H}
    (e : G ≃* H) (a : M ⟶ Rep.res (e : G →* H) N)

private theorem tateCochainsMap_f_negSucc (n : ℕ) :
    (_root_.TateCohomology.cochainsMap e a).f (Int.negSucc n) =
      (groupHomology.chainsMap (e : G →* H) a).f n := by
  -- The degree match selects the chain map in degree n.
  rw [CochainComplex.ConnectData.map_f]

private theorem tateCochainsMap_f_ofNat_apply (n : ℕ)
    (f : (tateComplex M).X (Int.ofNat n)) (g : Fin n → H) :
    ((_root_.TateCohomology.cochainsMap e a).f (Int.ofNat n) f) g =
      a.hom (f (e.symm ∘ g)) := by
  rw [CochainComplex.ConnectData.map_f]
  -- The degree match selects the cochain map; its coefficient morphism has linear part a.hom.
  change ((groupCohomology.cochainsMap (e.symm : H →* G)
    (Rep.ofHom ⟨a.hom.toLinearMap, fun h ↦ by
      simpa using a.hom.isIntertwining' (e.symm h)⟩)).f n f) g = _
  rw [groupCohomology.cochainsMap_f]
  rfl

end Components

section Naturality

variable {H : Type u} [Group H] [Fintype H] (N : Rep k H) (e : G ≃* H)
    (a : M ⟶ Rep.res (e : G →* H) N)
    (b : N.dual ⟶ Rep.res (e.symm : H →* G) M.dual)
    (hab : ∀ (φ : N.dual) (x : M), b.hom φ x = φ (a.hom x))

include hab

/-- Transpose-compatible morphisms of representations along inverse group isomorphisms
induce transpose-compatible morphisms of Tate complexes. -/
theorem tateComplexDualEquiv_cochainsMap (i j : ℤ) (h : i + j = -1)
    (f : (tateComplex N.dual).X i) :
    tateComplexDualEquiv M i j h ((_root_.TateCohomology.cochainsMap e.symm b).f i f) =
      (_root_.TateCohomology.cochainsMap e a).f j ≫ tateComplexDualEquiv N i j h f := by
  classical
  cases i with
  | ofNat n =>
    have hj : j = Int.negSucc n := by
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at h ⊢
      omega
    subst j
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro g
    ext x
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ModuleCat.hom_comp]
    rw [tateComplexDualEquiv_ofNat_single M n]
    rw [tateCochainsMap_f_negSucc M e a, groupHomology.chainsMap_f_single,
      tateComplexDualEquiv_ofNat_single N n, tateCochainsMap_f_ofNat_apply N.dual e.symm b]
    rw [MulEquiv.symm_symm]
    exact hab (f (e ∘ g)) x
  | negSucc n =>
    have hj : j = Int.ofNat n := by
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at h ⊢
      omega
    subst j
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, Preadditive.comp_add]
    | single g φ =>
      apply ModuleCat.hom_ext
      ext x
      simp only [LinearMap.comp_apply, ModuleCat.hom_comp]
      rw [tateCochainsMap_f_negSucc N.dual e.symm b,
        groupHomology.chainsMap_f_single, tateComplexDualEquiv_negSucc_single M n,
        tateComplexDualEquiv_negSucc_single N n, tateCochainsMap_f_ofNat_apply M e a]
      exact hab φ (x (e.symm ∘ g))

/-- The linear duality is natural in morphisms of representations, including change of groups
along a group isomorphism: the maps induced by transposes are themselves transposes. -/
theorem tateCohomologyDualEquiv_map [Module.Injective k k] (i j : ℤ) (h : i + j = -1)
    (f : tateCohomology N.dual i) (x : tateCohomology M j) :
    tateCohomologyDualEquiv M i j h (_root_.TateCohomology.map e.symm b i f) x =
      tateCohomologyDualEquiv N i j h f (_root_.TateCohomology.map e a j x) := by
  obtain ⟨φ, rfl⟩ := (tateComplex N.dual).moduleCat_homologyπ_surjective i f
  obtain ⟨z, rfl⟩ := (tateComplex M).moduleCat_homologyπ_surjective j x
  let α : tateComplex N.dual ⟶ tateComplex M.dual := _root_.TateCohomology.cochainsMap e.symm b
  let β : tateComplex M ⟶ tateComplex N := _root_.TateCohomology.cochainsMap e a
  change tateCohomologyDualEquiv M i j h (homologyMap α i ((tateComplex N.dual).homologyπ i φ))
      ((tateComplex M).homologyπ j z) =
    tateCohomologyDualEquiv N i j h ((tateComplex N.dual).homologyπ i φ)
      (homologyMap β j ((tateComplex M).homologyπ j z))
  simp only [moduleCat_homologyMap_homologyπ, tateCohomologyDualEquiv_homologyπ,
    moduleCat_iCycles_cyclesMap_apply, α, β]
  rw [tateComplexDualEquiv_cochainsMap M N e a b hab, ModuleCat.comp_apply]

end Naturality

/-- Under the ordinary Tate cohomology functors, pulling back a class along a transpose
is dual to pushing forward along the original morphism. -/
theorem tateCohomologyDualEquiv_naturality [Module.Injective k k] {N : Rep k G}
    (a : M ⟶ N) (i j : ℤ) (h : i + j = -1)
    (φ : tateCohomology N.dual i) (x : tateCohomology M j) :
    tateCohomologyDualEquiv M i j h ((tateCohomologyFunctor i).map (Rep.dualMap a) φ) x =
      tateCohomologyDualEquiv N i j h φ ((tateCohomologyFunctor j).map a x) := by
  simpa only [MulEquiv.refl_symm, TauCeti.TateCohomology.map_refl] using
    tateCohomologyDualEquiv_map M N (MulEquiv.refl G) a (Rep.dualMap a) (Rep.dualMap_hom_apply a)
      i j h φ x

end Rep
