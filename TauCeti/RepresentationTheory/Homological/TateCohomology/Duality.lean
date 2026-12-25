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
    (tateComplex M.dual).X i ≃ₗ[k] ((tateComplex M).X (tateDualDegree i) ⟶ ModuleCat.of k k)
  | .ofNat n => by
    classical
    exact Finsupp.lsum k ≪≫ₗ (ModuleCat.homLinearEquiv
      (M := ModuleCat.of k ((Fin n → G) →₀ M)) (N := ModuleCat.of k k)).symm
  | .negSucc n => by
    classical
    exact Finsupp.linearEquivFunOnFinite k (Module.Dual k M) (Fin n → G) ≪≫ₗ
      LinearMap.lsum k (fun _ : Fin n → G ↦ M) k ≪≫ₗ
      (ModuleCat.homLinearEquiv (M := ModuleCat.of k ((Fin n → G) → M))
        (N := ModuleCat.of k k)).symm

/-- The Tate complex of the contragredient has, in each degree, the dual of the original
complex in complementary degree. In nonnegative degrees this is the dual of a direct sum;
in negative degrees it is the dual of a finite product. -/
def tateComplexDualEquiv (i j : ℤ) (h : i + j = -1) :
    (tateComplex M.dual).X i ≃ₗ[k] ((tateComplex M).X j ⟶ ModuleCat.of k k) :=
  (eq_tateDualDegree h).symm ▸ tateComplexDualEquivAt M i

-- At the computed complementary degree the transport is along reflexivity.
private theorem tateComplexDualEquiv_ofNat (n : ℕ) :
    tateComplexDualEquiv M (n : ℤ) (-(n + 1 : ℤ)) (by omega) =
      tateComplexDualEquivAt M (n : ℤ) :=
  rfl

private theorem tateComplexDualEquiv_negSucc (n : ℕ) :
    tateComplexDualEquiv M (-(n + 1 : ℤ)) (n : ℤ) (by omega) =
      tateComplexDualEquivAt M (-(n + 1 : ℤ)) :=
  rfl

/-- In nonnegative degree the pairing evaluates an inhomogeneous cochain on a single bar chain. -/
@[simp↓]
theorem tateComplexDualEquiv_ofNat_single (n : ℕ)
    (f : (tateComplex M.dual).X (n : ℤ)) (g : Fin n → G) (x : M) :
    (tateComplexDualEquiv M (n : ℤ) (-(n + 1 : ℤ))
      (by omega) f).hom
        (Finsupp.single g x) = f g x := by
  classical
  rw [tateComplexDualEquiv_ofNat M n]
  exact Finsupp.lsum_single k f g x

/-- In negative degree the pairing evaluates a single bar chain on an inhomogeneous cochain. -/
@[simp↓]
theorem tateComplexDualEquiv_negSucc_single (n : ℕ)
    (g : Fin n → G) (f : Module.Dual k M)
    (x : (tateComplex M).X (n : ℤ)) :
    (tateComplexDualEquiv M (-(n + 1 : ℤ)) (n : ℤ)
      (by omega) (Finsupp.single g f)).hom x =
        f (x g) := by
  classical
  rw [tateComplexDualEquiv_negSucc M n]
  -- Unfold the component equivalence to evaluate the finite product pairing on a singleton.
  change (LinearMap.lsum k (fun _ : Fin n → G ↦ M) k
    (Finsupp.linearEquivFunOnFinite k (Module.Dual k M) (Fin n → G) (Finsupp.single g f))) x =
      f (x g)
  rw [Finsupp.linearEquivFunOnFinite_single]
  simp [LinearMap.lsum_apply, Pi.single_apply, DFunLike.ite_apply]

/-- At the norm splice, the degree-zero pairing evaluates on a single bar chain. -/
@[simp↓]
theorem tateComplexDualEquiv_zero_single
    (f : (tateComplex M.dual).X 0) (g : Fin 0 → G) (x : M) :
    (tateComplexDualEquiv M 0 (-1) (by decide) f).hom (Finsupp.single g x) = f g x :=
  tateComplexDualEquiv_ofNat_single M 0 f g x

/-- At the norm splice, a degree-minus-one singleton evaluates on a degree-zero cochain. -/
@[simp↓]
theorem tateComplexDualEquiv_neg_one_single
    (g : Fin 0 → G) (f : Module.Dual k M) (x : (tateComplex M).X 0) :
    (tateComplexDualEquiv M (-1) 0 (by decide) (Finsupp.single g f)).hom x = f (x g) :=
  tateComplexDualEquiv_negSucc_single M 0 g f x

open _root_.groupCohomology groupHomology in
private theorem tateComplexDualEquiv_d_ofNat (n : ℕ) (f : (tateComplex M.dual).X (n : ℤ)) :
    tateComplexDualEquiv M (n + 1 : ℤ) (-(n + 2 : ℤ)) (by omega)
        (inhomogeneousCochains.d M.dual n f) =
      inhomogeneousChains.d M n ≫ tateComplexDualEquiv M (n : ℤ) (-(n + 1 : ℤ))
        (by omega) f := by
  classical
  simp only [tateComplexDualEquiv_ofNat]
  apply ModuleCat.hom_ext
  ext c
  -- In these degrees the pairing is the evaluation of a cochain on a finitely supported chain.
  change Finsupp.lsum k (inhomogeneousCochains.d M.dual n f) c =
    Finsupp.lsum k f (inhomogeneousChains.d M n c)
  simpa only [Finsupp.lsum_apply] using M.sum_inhomogeneousCochains_d_dual n f c

open _root_.groupCohomology groupHomology in
private theorem tateComplexDualEquiv_d_negSucc (n : ℕ)
    (f : (Fin (n + 1) → G) →₀ Module.Dual k M) :
    tateComplexDualEquiv M (-(n + 1 : ℤ)) (n : ℤ) (by omega)
        (inhomogeneousChains.d M.dual n f) =
      inhomogeneousCochains.d M n ≫ tateComplexDualEquiv M (-(n + 2 : ℤ))
        (n + 1 : ℤ) (by omega) f := by
  classical
  simp only [tateComplexDualEquiv_negSucc]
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
  have he := M.dual.sum_inhomogeneousCochains_d_dual n (M.doubleDualEval.hom ∘ x) f
  rw [Finsupp.sum_fintype, Finsupp.sum_fintype] at he
  · refine (Finset.sum_congr rfl fun g _ ↦ (M.doubleDualEval_hom_apply _ _).symm).trans
      (he.symm.trans ?_)
    apply Finset.sum_congr rfl
    intro g _
    exact M.inhomogeneousCochains_d_eval n x g (f g)
  · exact fun _ ↦ map_zero _
  · exact fun _ ↦ map_zero _

private theorem tateComplexDualEquiv_d_norm (f : (tateComplex M.dual).X (-1)) :
    tateComplexDualEquiv M 0 (-1) (by decide)
        ((tateComplex M.dual).d (-1) 0 f) =
      (tateComplex M).d (-1) 0 ≫ tateComplexDualEquiv M (-1) 0 (by decide) f := by
  classical
  rw [tateComplex_d_neg_one M.dual, tateComplex_d_neg_one M]
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, Preadditive.comp_add]
  | single g φ =>
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro g'
    ext x
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ModuleCat.hom_comp]
    rw [tateComplexDualEquiv_zero_single M, tateComplexDualEquiv_neg_one_single M]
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
  subst i'
  obtain rfl := eq_tateDualDegree h
  obtain rfl := eq_tateDualDegree h'
  cases i with
  | ofNat n =>
    -- The reflected degree is a chain degree, with the arrows reversed.
    change tateComplexDualEquiv M (n + 1 : ℤ) (-(n + 2 : ℤ)) _
        ((tateComplex M.dual).d n (n + 1 : ℤ) f) =
      (tateComplex M).d (-(n + 2 : ℤ)) (-(n + 1 : ℤ)) ≫
        tateComplexDualEquiv M n (-(n + 1 : ℤ)) _ f
    rw [tateComplex_d_ofNat, tateComplex_d_neg, groupCohomology.inhomogeneousCochains.d_def,
      groupHomology.inhomogeneousChains.d_def]
    exact tateComplexDualEquiv_d_ofNat M n f
  | negSucc n =>
    cases n with
    | zero => exact tateComplexDualEquiv_d_norm M f
    | succ n =>
      -- The reflected degree is a cochain degree, with the arrows reversed.
      change tateComplexDualEquiv M (-(n + 1 : ℤ)) n _
          ((tateComplex M.dual).d (-(n + 2 : ℤ)) (-(n + 1 : ℤ)) f) =
        (tateComplex M).d n (n + 1 : ℤ) ≫
          tateComplexDualEquiv M (-(n + 2 : ℤ)) (n + 1 : ℤ) _ f
      rw [tateComplex_d_neg, tateComplex_d_ofNat, groupHomology.inhomogeneousChains.d_def,
        groupCohomology.inhomogeneousCochains.d_def]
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
    tateCohomology M.dual i ≃ₗ[k] Module.Dual k (tateCohomology M j) :=
  letI : CategoryTheory.Injective (ModuleCat.of k k) :=
    Module.injective_object_of_injective_module k k
  (homologyMapIso (tateComplexDualIso M) i).toLinearEquiv ≪≫ₗ
    TauCeti.ChainComplex.kroneckerEquiv k
      ((tateComplex M).restriction (embeddingDownIntUpIntSub (-1))) (ModuleCat.of k k) i ≪≫ₗ
    ModuleCat.homLinearEquiv ≪≫ₗ
    ((tateComplex M).restrictionHomologyIso (embeddingDownIntUpIntSub (-1))
      (i + 1) i (i - 1) (by simp) (by simp) (i' := j - 1) (j' := j) (k' := j + 1)
      (by simp; omega) (by simp; omega) (by simp; omega)
      (by simp) (by simp)).toLinearEquiv.symm.dualMap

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
  simp only [tateCohomologyDualEquiv, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    Iso.toLinearEquiv_apply, Iso.toLinearEquiv_symm, Iso.symm_hom, homologyMapIso_hom]
  rw [moduleCat_homologyMap_homologyπ, ← ModuleCat.comp_apply _ _ x,
    homologyπ_restrictionHomologyIso_inv, ModuleCat.comp_apply,
    ModuleCat.homLinearEquiv_apply, AddEquiv.toFun_eq_coe, ModuleCat.homAddEquiv_apply,
    TauCeti.ChainComplex.kroneckerEquiv_apply,
    TauCeti.ChainComplex.kronecker_homologyπ_homologyπ,
    moduleCat_iCycles_cyclesMap_apply, tateComplexDualIso_hom_f_apply]
  congr 1
  rw [← ModuleCat.comp_apply, restrictionCyclesIso_inv_iCycles]
  rw [restrictionXIso, eqToIso_refl, Iso.refl_inv, ConcreteCategory.comp_apply]
  -- The restricted component is the original component at the image degree.
  exact ModuleCat.id_apply ((tateComplex M).X ((embeddingDownIntUpIntSub (-1)).f i)) _

section Naturality

open TauCeti.TateCohomology (cochainsMap_f_negSucc cochainsMap_f_ofNat_apply)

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
  obtain rfl := eq_tateDualDegree h
  cases i with
  | ofNat n =>
    -- Present the computed complementary index in the form used by the component lemmas.
    change tateComplexDualEquiv M (n : ℤ) (-(n + 1 : ℤ)) h
        ((_root_.TateCohomology.cochainsMap e.symm b).f (n : ℤ) f) =
      (_root_.TateCohomology.cochainsMap e a).f (-(n + 1 : ℤ)) ≫
        tateComplexDualEquiv N (n : ℤ) (-(n + 1 : ℤ)) h f
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro g
    ext x
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ModuleCat.hom_comp]
    rw [tateComplexDualEquiv_ofNat_single M n]
    rw [cochainsMap_f_negSucc a, groupHomology.chainsMap_f_single,
      tateComplexDualEquiv_ofNat_single N n, cochainsMap_f_ofNat_apply b]
    rw [MulEquiv.symm_symm]
    exact hab (f (e ∘ g)) x
  | negSucc n =>
    -- Present the computed complementary index as a natural number cast.
    change tateComplexDualEquiv M (-(n + 1 : ℤ)) (n : ℤ) h
        ((_root_.TateCohomology.cochainsMap e.symm b).f (-(n + 1 : ℤ)) f) =
      (_root_.TateCohomology.cochainsMap e a).f (n : ℤ) ≫
        tateComplexDualEquiv N (-(n + 1 : ℤ)) (n : ℤ) h f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, Preadditive.comp_add]
    | single g φ =>
      apply ModuleCat.hom_ext
      ext x
      simp only [LinearMap.comp_apply, ModuleCat.hom_comp]
      rw [cochainsMap_f_negSucc b,
        groupHomology.chainsMap_f_single, tateComplexDualEquiv_negSucc_single M n,
        tateComplexDualEquiv_negSucc_single N n, cochainsMap_f_ofNat_apply a]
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
  -- TateCohomology.map is the homology map of cochainsMap. The type annotations identify
  -- tateCohomology with the homology of tateComplex so the homologyπ rewrite can match.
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
