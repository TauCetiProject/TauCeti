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
public import TauCeti.Algebra.Homology.Embedding.Neg
public import TauCeti.Algebra.Homology.Embedding.Restriction.Surjective
public import TauCeti.Algebra.Homology.Kronecker

/-!
# Linear duality of Tate cohomology

For a finite group, the Tate complex of the contragredient `Homₖ(M, V)`, with trivial action
on the target module `V`, is the `V`-valued dual of the original Tate complex with the indices
related by `i ↦ -1 - i`. The two sides of the norm splice exchange roles. This induces a
pairing on Tate cohomology, which is a duality if `V` is injective. The coefficients are the
internal hom into the trivial representation on `V`. For `V = k`,
`Representation.linHom_trivial_eq_dual` identifies these coefficients with the scalar
contragredient, giving ordinary linear duality when `k` is self-injective, for example a field.

The comparison uses Mathlib's inhomogeneous chain and cochain complexes,
`Rep.inhomogeneousCochainsDualIso` in nonnegative degrees, bar differential adjointness in
negative degrees, and the Kronecker map `TauCeti.ChainComplex.kronecker`, which is bijective for
injective targets.
It is natural under postcomposition in the target module and under group isomorphisms
with transpose morphisms of representations.

## Main results

* `tateComplexDualIso`: the reflected duality isomorphism of Tate complexes.
* `tateCohomologyKronecker`: the complementary-degree pairing in Tate cohomology.
* `tateCohomologyDualEquiv`: the linear equivalence given by that pairing for injective targets.
* `tateCohomologyKronecker_map`: naturality of the cohomology pairing under transpose
  morphisms and inverse group isomorphisms.
* `tateCohomologyKronecker_coefficient_naturality`: naturality in the target module.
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
  | .ofNat n => (HomologicalComplex.Hom.isoApp (M.inhomogeneousCochainsDualIso V) n).toLinearEquiv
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

private theorem tateComplexDualEquiv_ofNat_apply (n : ℕ)
    (f : (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).X (n : ℤ)) :
    tateComplexDualEquiv M V (n : ℤ) (-(n + 1 : ℤ)) (by omega) f =
      (M.inhomogeneousCochainsDualIso V).hom.f n f := by
  -- The complementary index reduces to Int.negSucc n, so the transport is reflexive.
  rfl

/-- In nonnegative degree the pairing sums the cochain's values on the terms of a bar chain. -/
theorem tateComplexDualEquiv_ofNat_hom_apply (n : ℕ)
    (f : (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).X (n : ℤ))
    (c : (tateComplex M).X (-(n + 1 : ℤ))) :
    (tateComplexDualEquiv M V (n : ℤ) (-(n + 1 : ℤ)) (by omega) f).hom c =
      c.sum (fun g x ↦ f g x) := by
  rw [tateComplexDualEquiv_ofNat_apply]
  exact M.inhomogeneousCochainsDualIso_hom_f_apply V n f c

/-- In negative degree the pairing sums the evaluations of the bar chain's coefficients on
the given cochain. -/
theorem tateComplexDualEquiv_negSucc_hom_apply (n : ℕ)
    (f : (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).X (-(n + 1 : ℤ)))
    (x : (tateComplex M).X (n : ℤ)) :
    (tateComplexDualEquiv M V (-(n + 1 : ℤ)) (n : ℤ) (by omega) f).hom x =
      f.sum (fun g φ ↦ φ (x g)) := by
  classical
  -- In these degrees the index transport is reflexive and the pairing is a finite product sum.
  change (LinearMap.lsum k (fun _ : Fin n → G ↦ M) k
    (Finsupp.linearEquivFunOnFinite k (M →ₗ[k] V) (Fin n → G) f)) x = _
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  simp only [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Finsupp.linearEquivFunOnFinite_apply]

/-- In nonnegative degree the pairing evaluates an inhomogeneous cochain on a single bar chain. -/
@[simp↓]
theorem tateComplexDualEquiv_ofNat_single (n : ℕ)
    (f : (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).X (n : ℤ))
    (g : Fin n → G) (x : M) :
    (tateComplexDualEquiv M V (n : ℤ) (-(n + 1 : ℤ))
      (by omega) f).hom
        (Finsupp.single g x) = f g x := by
  rw [tateComplexDualEquiv_ofNat_hom_apply, Finsupp.sum_single_index (by simp)]

/-- In negative degree the pairing evaluates a single bar chain on an inhomogeneous cochain. -/
@[simp↓]
theorem tateComplexDualEquiv_negSucc_single (n : ℕ)
    (g : Fin n → G) (f : M →ₗ[k] V)
    (x : (tateComplex M).X (n : ℤ)) :
    (tateComplexDualEquiv M V (-(n + 1 : ℤ)) (n : ℤ)
      (by omega) (Finsupp.single g f)).hom x =
        f (x g) := by
  rw [tateComplexDualEquiv_negSucc_hom_apply, Finsupp.sum_single_index (by simp)]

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
  let D := M.inhomogeneousCochainsDualIso V
  have hd := ConcreteCategory.congr_hom (D.hom.comm n (n + 1)) f
  -- Evaluate the differential square on the cochain in the bar complex.
  change ((inhomogeneousChains M).linearYonedaObj k (ModuleCat.of k V)).d n (n + 1)
      (D.hom.f n f) = D.hom.f (n + 1) ((inhomogeneousCochains _).d n (n + 1) f) at hd
  rw [TauCeti.ChainComplex.linearYonedaObj_d_apply] at hd
  rw [tateComplexDualEquiv_ofNat_apply, tateComplexDualEquiv_ofNat_apply,
    ← inhomogeneousCochains.d_def, ← inhomogeneousChains.d_def]
  exact hd.symm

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
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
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
theorem tateComplexDualEquiv_d (i i' j j' : ℤ)
    (h : i + j = -1) (h' : i' + j' = -1)
    (f : (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).X i) :
    tateComplexDualEquiv M V i' j' h'
      ((tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).d i i' f) =
      (tateComplex M).d j' j ≫ tateComplexDualEquiv M V i j h f := by
  by_cases hi : i + 1 = i'
  case neg =>
    have hj : ¬ j' + 1 = j := by omega
    rw [HomologicalComplex.shape _ _ _ (by simpa only [up_Rel] using hi),
      HomologicalComplex.shape _ _ _ (by simpa only [up_Rel] using hj)]
    simp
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
    | zero =>
      -- The successor of Int.negSucc 0 is 0, and reflection interchanges the two degrees.
      exact tateComplexDualEquiv_d_norm M V f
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
    (fun i j _ ↦ by
      ext f : 2
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, TauCeti.ChainComplex.linearYonedaObj_d_apply,
        HomologicalComplex.restriction_d]
      exact (tateComplexDualEquiv_d M V i j _ _ (by simp) (by simp) f).symm)

-- Use explicitly with rw: simp normalizes the linear Yoneda complex carrier type.
/-- The component of the duality isomorphism is the complementary degree evaluation pairing. -/
theorem tateComplexDualIso_hom_f_apply (i : ℤ)
    (x : (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).X i) :
    (tateComplexDualIso M V).hom.f i x =
      tateComplexDualEquiv M V i ((embeddingDownUpSub ℤ (-1)).f i) (by simp) x :=
  (rfl)

/-- The `V`-valued pairing on Tate cohomology of the contragredient `Homₖ(M, V)` and of `M`.
The index relation `i + j = -1` comes from the placement of the norm in the Tate complex. -/
def tateCohomologyKronecker (i j : ℤ) (h : i + j = -1) :
    tateCohomology (Rep.of (M.ρ.linHom (Representation.trivial k G V))) i →ₗ[k]
      (tateCohomology M j →ₗ[k] V) :=
  let e := embeddingDownUpSub ℤ (-1)
  let r := (tateComplex M).restrictionHomologyIsoOfSurjective e
    (embeddingDownUpSub_f_surjective ℤ (-1)) i j (by simp [e]; omega)
  (LinearEquiv.arrowCongr r.toLinearEquiv (.refl k V)).toLinearMap ∘ₗ
    ModuleCat.homLinearEquiv.toLinearMap ∘ₗ
    TauCeti.ChainComplex.kronecker k ((tateComplex M).restriction e) (ModuleCat.of k V) i ∘ₗ
    (homologyMapIso (tateComplexDualIso M V) i).toLinearEquiv.toLinearMap

/-- For injective `V`, the Tate pairing is a linear equivalence from Tate cohomology of the
contragredient to the module of maps from Tate cohomology in complementary degree to `V`. -/
def tateCohomologyDualEquiv [Injective (ModuleCat.of k V)] (i j : ℤ) (h : i + j = -1) :
    tateCohomology (Rep.of (M.ρ.linHom (Representation.trivial k G V))) i ≃ₗ[k]
      (tateCohomology M j →ₗ[k] V) :=
  LinearEquiv.ofBijective (tateCohomologyKronecker M V i j h) (by
    simp only [tateCohomologyKronecker, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
    refine Function.Bijective.comp (LinearEquiv.bijective _) ?_
    refine Function.Bijective.comp (LinearEquiv.bijective _) ?_
    exact Function.Bijective.comp (TauCeti.ChainComplex.kronecker_bijective i)
      (LinearEquiv.bijective _))

/-- The Tate cohomology duality equivalence is given by the Tate pairing. -/
@[simp]
theorem tateCohomologyDualEquiv_apply [Injective (ModuleCat.of k V)] (i j : ℤ)
    (h : i + j = -1) (φ : tateCohomology
      (Rep.of (M.ρ.linHom (Representation.trivial k G V))) i) :
    tateCohomologyDualEquiv M V i j h φ = tateCohomologyKronecker M V i j h φ :=
  (rfl)

/-- The Tate cohomology pairing evaluates cycle representatives using the Tate complex pairing. -/
@[simp]
theorem tateCohomologyKronecker_homologyπ (i j : ℤ)
    (h : i + j = -1)
    (φ : (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).cycles i)
    (x : (tateComplex M).cycles j) :
    tateCohomologyKronecker M V i j h
        ((tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).homologyπ i φ)
        ((tateComplex M).homologyπ j x) =
      (tateComplexDualEquiv M V i j h
        ((tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).iCycles i φ)).hom
        ((tateComplex M).iCycles j x) := by
  have hj : j = (embeddingDownUpSub ℤ (-1)).f i := by simp; omega
  subst j
  simp only [tateCohomologyKronecker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.arrowCongr_apply, LinearEquiv.refl_apply, Iso.toLinearEquiv_apply,
    Iso.toLinearEquiv_symm, Iso.symm_hom, homologyMapIso_hom]
  let e := embeddingDownUpSub ℤ (-1)
  let he := embeddingDownUpSub_f_surjective ℤ (-1)
  have hπ := ConcreteCategory.congr_hom
    ((tateComplex M).homologyπ_restrictionHomologyIsoOfSurjective_inv e he i _ rfl) x
  have hx := ConcreteCategory.congr_hom
    ((tateComplex M).restrictionCyclesIsoOfSurjective_inv_iCycles_self e he i) x
  simp only [ModuleCat.comp_apply] at hπ hx
  rw [hπ, moduleCat_homologyMap_homologyπ]
  let C := (tateComplex M).restriction e
  let D := _root_.ChainComplex.linearYonedaObj C k (ModuleCat.of k V)
  -- The Kronecker evaluation lemma uses the concrete morphism underlying homLinearEquiv.
  change ConcreteCategory.hom
    (TauCeti.ChainComplex.kronecker k C (ModuleCat.of k V) i
      (D.homologyπ i (cyclesMap (tateComplexDualIso M V).hom i φ)))
    (C.homologyπ i ((restrictionCyclesIsoOfSurjective e he (tateComplex M) i _ rfl).inv x)) = _
  dsimp only [C, D]
  rw [TauCeti.ChainComplex.kronecker_homologyπ_homologyπ, moduleCat_iCycles_cyclesMap_apply,
    tateComplexDualIso_hom_f_apply, hx]

section Naturality

open TauCeti.TateCohomology (cochainsMap_f_negSucc cochainsMap_f_ofNat_apply)

variable {V' : Type u} [AddCommGroup V'] [Module k V']
  {H : Type u} [Group H] [Fintype H] (N : Rep k H) (e : G ≃* H)
  (a : M ⟶ Rep.res (e : G →* H) N)
  (b : Rep.of (N.ρ.linHom (Representation.trivial k H V)) ⟶
    Rep.res (e.symm : H →* G) (Rep.of (M.ρ.linHom (Representation.trivial k G V'))))
  (q : V →ₗ[k] V') (hab : ∀ (φ : N →ₗ[k] V) (x : M), b.hom φ x = q (φ (a.hom x)))

include hab

/-- If the coefficient morphism along the inverse group isomorphism acts by precomposition
with `a` and postcomposition with `q`, the complementary-degree pairings intertwine these maps. -/
theorem tateComplexDualEquiv_cochainsMap_postcomp (i j : ℤ) (h : i + j = -1)
    (f : (tateComplex (Rep.of (N.ρ.linHom (Representation.trivial k H V)))).X i) :
    tateComplexDualEquiv M V' i j h ((_root_.TateCohomology.cochainsMap e.symm b).f i f) =
      (_root_.TateCohomology.cochainsMap e a).f j ≫
        tateComplexDualEquiv N V i j h f ≫ ModuleCat.ofHom q := by
  classical
  obtain rfl := eq_tateDualDegree h
  cases i with
  | ofNat n =>
    -- Present the computed complementary index in the form used by the component lemmas.
    change tateComplexDualEquiv M V' (n : ℤ) (-(n + 1 : ℤ)) h
        ((_root_.TateCohomology.cochainsMap e.symm b).f (n : ℤ) f) =
      (_root_.TateCohomology.cochainsMap e a).f (-(n + 1 : ℤ)) ≫
        tateComplexDualEquiv N V (n : ℤ) (-(n + 1 : ℤ)) h f ≫ ModuleCat.ofHom q
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro g
    ext x
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ModuleCat.hom_comp]
    rw [tateComplexDualEquiv_ofNat_single M V' n]
    rw [cochainsMap_f_negSucc a, groupHomology.chainsMap_f_single,
      tateComplexDualEquiv_ofNat_single N V n, cochainsMap_f_ofNat_apply b]
    rw [MulEquiv.symm_symm]
    exact hab (f (e ∘ g)) x
  | negSucc n =>
    -- Present the computed complementary index as a natural number cast.
    change tateComplexDualEquiv M V' (-(n + 1 : ℤ)) (n : ℤ) h
        ((_root_.TateCohomology.cochainsMap e.symm b).f (-(n + 1 : ℤ)) f) =
      (_root_.TateCohomology.cochainsMap e a).f (n : ℤ) ≫
        tateComplexDualEquiv N V (-(n + 1 : ℤ)) (n : ℤ) h f ≫ ModuleCat.ofHom q
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg, Preadditive.comp_add, Preadditive.add_comp]
    | single g φ =>
      apply ModuleCat.hom_ext
      ext x
      simp only [LinearMap.comp_apply, ModuleCat.hom_comp]
      rw [cochainsMap_f_negSucc b,
        groupHomology.chainsMap_f_single, tateComplexDualEquiv_negSucc_single M V' n,
        tateComplexDualEquiv_negSucc_single N V n, cochainsMap_f_ofNat_apply a]
      exact hab φ (x (e.symm ∘ g))

/-- The Tate cohomology pairing intertwines change of representations along inverse group
isomorphisms and postcomposition by a map of target modules. -/
theorem tateCohomologyKronecker_map_postcomp (i j : ℤ) (h : i + j = -1)
    (f : tateCohomology (Rep.of (N.ρ.linHom (Representation.trivial k H V))) i)
    (x : tateCohomology M j) :
    tateCohomologyKronecker M V' i j h (_root_.TateCohomology.map e.symm b i f) x =
      q (tateCohomologyKronecker N V i j h f (_root_.TateCohomology.map e a j x)) := by
  let C := tateComplex (Rep.of (N.ρ.linHom (Representation.trivial k H V)))
  obtain ⟨φ, rfl⟩ := C.moduleCat_homologyπ_surjective i f
  obtain ⟨z, rfl⟩ := (tateComplex M).moduleCat_homologyπ_surjective j x
  let α : C ⟶ tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V'))) :=
    _root_.TateCohomology.cochainsMap e.symm b
  let β : tateComplex M ⟶ tateComplex N := _root_.TateCohomology.cochainsMap e a
  -- TateCohomology.map is the homology map of cochainsMap. The type annotations identify
  -- tateCohomology with the homology of tateComplex so the homologyπ rewrite can match.
  change tateCohomologyKronecker M V' i j h (homologyMap α i (C.homologyπ i φ))
      ((tateComplex M).homologyπ j z) =
    q (tateCohomologyKronecker N V i j h (C.homologyπ i φ)
      (homologyMap β j ((tateComplex M).homologyπ j z)))
  simp only [C, moduleCat_homologyMap_homologyπ, tateCohomologyKronecker_homologyπ,
    moduleCat_iCycles_cyclesMap_apply, α, β]
  rw [tateComplexDualEquiv_cochainsMap_postcomp M V N e a b q hab,
    ModuleCat.comp_apply, ModuleCat.comp_apply]
  -- The underlying map of ModuleCat.ofHom q is q.
  rfl

end Naturality

section TransposeNaturality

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
  simpa only [ModuleCat.ofHom_id, Category.comp_id] using
    tateComplexDualEquiv_cochainsMap_postcomp M V N e a b LinearMap.id hab i j h f

/-- The Tate pairing is natural in morphisms of representations, including change of groups
along a group isomorphism: the maps induced by transposes are themselves transposes. -/
theorem tateCohomologyKronecker_map (i j : ℤ) (h : i + j = -1)
    (f : tateCohomology (Rep.of (N.ρ.linHom (Representation.trivial k H V))) i)
    (x : tateCohomology M j) :
    tateCohomologyKronecker M V i j h (_root_.TateCohomology.map e.symm b i f) x =
      tateCohomologyKronecker N V i j h f (_root_.TateCohomology.map e a j x) := by
  exact tateCohomologyKronecker_map_postcomp M V N e a b LinearMap.id hab i j h f x

end TransposeNaturality

section CoefficientNaturality

variable {V' : Type u} [AddCommGroup V'] [Module k V']

omit [Fintype G] in
private theorem ihomTrivial_postcomp_apply (A : Rep.{u} k G)
    (g : V →ₗ[k] V') (φ : A →ₗ[k] V) (x : A) :
    (show A →ₗ[k] V' from
      ((Rep.ihom A).map ((Rep.trivialFunctor k G).map (ModuleCat.ofHom g))).hom φ) x =
      g (φ x) := by
  -- The internal hom into a trivial representation has the carrier of linear maps.
  simpa only [LinearMap.comp_apply, Rep.trivialFunctor_map_hom, ModuleCat.hom_ofHom] using!
    LinearMap.congr_fun (Rep.ihom_map_hom_apply A
      ((Rep.trivialFunctor k G).map (ModuleCat.ofHom g)) φ) x

/-- In complementary degrees, changing the target module of the contragredient by a linear map
postcomposes the Tate complex pairing with that map. -/
theorem tateComplexDualEquiv_coefficient_naturality (g : V →ₗ[k] V') (i j : ℤ)
    (h : i + j = -1)
    (f : (tateComplex (Rep.of (M.ρ.linHom (Representation.trivial k G V)))).X i) :
    tateComplexDualEquiv M V' i j h
        ((tateComplex.map ((Rep.ihom M).map
          ((Rep.trivialFunctor k G).map (ModuleCat.ofHom g)))).f i f) =
      tateComplexDualEquiv M V i j h f ≫ ModuleCat.ofHom g := by
  let b : Rep.of (M.ρ.linHom (Representation.trivial k G V)) ⟶
      Rep.of (M.ρ.linHom (Representation.trivial k G V')) :=
    (Rep.ihom M).map ((Rep.trivialFunctor k G).map (ModuleCat.ofHom g))
  -- Read the internal-hom map in the coefficient presentation of the pairing.
  change tateComplexDualEquiv M V' i j h ((tateComplex.map b).f i f) = _
  have hid : tateComplex.map (𝟙 M) = 𝟙 (tateComplex M) := (tateComplexFunctor k G).map_id M
  simpa only [MulEquiv.refl_symm, TauCeti.TateCohomology.cochainsMap_refl,
    hid, HomologicalComplex.id_f, Category.id_comp] using
    tateComplexDualEquiv_cochainsMap_postcomp M V M (MulEquiv.refl G) (𝟙 M) b g
      (fun φ x ↦ by
        -- Restriction along the identity is definitionally the original representation.
        change b.hom φ x = g (φ ((𝟙 M : M ⟶ M).hom x))
        rw [Rep.hom_id, Representation.IntertwiningMap.id_apply]
        exact ihomTrivial_postcomp_apply (V := V) M g φ x) i j h f

/-- Applying a linear map to the target of the Tate pairing agrees with the pairing after
changing the target of the contragredient representation by that map. -/
theorem tateCohomologyKronecker_coefficient_naturality (g : V →ₗ[k] V') (i j : ℤ)
    (h : i + j = -1)
    (φ : tateCohomology (Rep.of (M.ρ.linHom (Representation.trivial k G V))) i)
    (x : tateCohomology M j) :
    tateCohomologyKronecker M V' i j h
        ((tateCohomologyFunctor i).map
          ((Rep.ihom M).map ((Rep.trivialFunctor k G).map (ModuleCat.ofHom g))) φ) x =
      g (tateCohomologyKronecker M V i j h φ x) := by
  let b : Rep.of (M.ρ.linHom (Representation.trivial k G V)) ⟶
      Rep.of (M.ρ.linHom (Representation.trivial k G V')) :=
    (Rep.ihom M).map ((Rep.trivialFunctor k G).map (ModuleCat.ofHom g))
  -- Read the internal-hom map in the coefficient presentation of the pairing.
  change tateCohomologyKronecker M V' i j h ((tateCohomologyFunctor i).map b φ) x = _
  have hid : (tateCohomologyFunctor j).map (𝟙 M) = 𝟙 (tateCohomology M j) :=
    (tateCohomologyFunctor j).map_id M
  simpa only [MulEquiv.refl_symm, TauCeti.TateCohomology.map_refl,
    hid, ModuleCat.id_apply] using
    tateCohomologyKronecker_map_postcomp M V M (MulEquiv.refl G) (𝟙 M) b g
      (fun ℓ m ↦ by
        -- Restriction along the identity is definitionally the original representation.
        change b.hom ℓ m = g (ℓ ((𝟙 M : M ⟶ M).hom m))
        rw [Rep.hom_id, Representation.IntertwiningMap.id_apply]
        exact ihomTrivial_postcomp_apply (V := V) M g ℓ m) i j h φ x

end CoefficientNaturality

/-- Under the ordinary Tate cohomology functors, pulling back a class along a transpose
is dual to pushing forward along the original morphism. -/
theorem tateCohomologyKronecker_naturality {N : Rep k G}
    (a : M ⟶ N) (i j : ℤ) (h : i + j = -1)
    (φ : tateCohomology (Rep.of (N.ρ.linHom (Representation.trivial k G V))) i)
    (x : tateCohomology M j) :
    tateCohomologyKronecker M V i j h
        ((tateCohomologyFunctor i).map ((MonoidHom.id G).ihomTrivialPrecomp V a) φ) x =
      tateCohomologyKronecker N V i j h φ ((tateCohomologyFunctor j).map a x) := by
  let b : Rep.of (N.ρ.linHom (Representation.trivial k G V)) ⟶
      Rep.of (M.ρ.linHom (Representation.trivial k G V)) :=
    (MonoidHom.id G).ihomTrivialPrecomp V a
  -- Express the internal-hom transpose in the coefficient presentation of the pairing.
  change tateCohomologyKronecker M V i j h ((tateCohomologyFunctor i).map b φ) x = _
  simpa only [MulEquiv.refl_symm, TauCeti.TateCohomology.map_refl] using
    tateCohomologyKronecker_map M V N (MulEquiv.refl G) a b
      ((MonoidHom.id G).ihomTrivialPrecomp_hom_apply V a) i j h φ x

end Rep
