/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.CoinvariantsTensor
import TauCeti.Algebra.Homology.Kronecker

/-!
# The Kronecker pairing for group (co)homology

A class in `Hⁿ(G, Homₖ(A, N))` evaluates on a class in `Hₙ(G, A)` with values in `N`.
The action on `Homₖ(A, N)` is by precomposition with the inverse action on `A`, with trivial
action on `N`. The pairing is linear in both arguments and is natural under change of group,
compatible maps of representations, and linear maps on the target module.

For scalar-valued cochains this is the same-degree pairing used to evaluate the Eisenstein
cocycle on a homology class (Charollois–Dasgupta, §5.2, equation (81)). The construction
uses `Rep.groupCohomologyIhomIso` to identify the relevant cohomology with that of the dual
of the complex of tensor coinvariants. The adjunction `Rep.coinvariantsTensorHomLinearEquiv`
provides the balanced evaluation on tensor classes, and `TauCeti.ChainComplex.kronecker`
descends it to homology and cohomology.

## Main results

* `Rep.groupCohomologyKronecker` is the bilinear pairing.
* `Rep.groupCohomologyKronecker_naturality` and `Rep.groupCohomologyKronecker_map` give its
  naturality for group, representation and target-module maps.
* `Rep.groupCohomologyKronecker_d` gives the adjointness of the bar differentials.
* `Rep.groupCohomologyKronecker_π` evaluates the pairing on inhomogeneous representatives.
* `Rep.groupCohomologyKronecker_resolution_π` evaluates it in any projective resolution.
* `Rep.groupCohomologyKronecker_zero` computes it on invariants and coinvariants.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter V, §3.
* P. Charollois and S. Dasgupta, *Integral Eisenstein cocycles on GLₙ, I: Sczech's cocycle and
  p-adic L-functions of totally real fields*, Cambridge Journal of Mathematics 2 (2014), 49–90.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex

namespace Rep

universe u

variable {k G : Type u} [CommRing k] [Group G]
  (A : Rep.{u} k G) (N : Type u) [AddCommGroup N] [Module k N]

/-- Evaluate group cohomology with coefficients in `Homₖ(A, N)` on group homology with
coefficients in `A`. When `N = k` the cohomology coefficients are the contragredient dual of
`A`. -/
def groupCohomologyKronecker (n : ℕ) :
    groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n →ₗ[k]
      (groupHomology A n ⟶ ModuleCat.of k N) :=
  let P := barResolution k G
  let C := P.complex.coinvariantsTensorObj A
  (Linear.leftComp k _ (groupHomologyIso A n P).hom).comp
    ((TauCeti.ChainComplex.kronecker k C (ModuleCat.of k N) n).comp
      (groupCohomologyIhomIso A N n P).hom.hom)

variable {A N}

private theorem kronecker_naturality_of_resolution {H : Type u} [Group H]
    {B : Rep.{u} k H} (f : G →* H) (φ : A ⟶ res f B) (n : ℕ)
    (P : ProjectiveResolution (Rep.trivial k G k))
    (Q : ProjectiveResolution (Rep.trivial k H k))
    (α : P.complex ⟶ ((resFunctor f).mapHomologicalComplex _).obj Q.complex)
    (hα : α.f 0 ≫ (resFunctor f).map (Q.π.f 0) = P.π.f 0)
    (x : groupCohomology ((Rep.ihom B).obj (Rep.trivial k H N)) n)
    (y : groupHomology A n) :
    TauCeti.ChainComplex.kronecker k (P.complex.coinvariantsTensorObj A) (ModuleCat.of k N) n
        ((groupCohomologyIhomIso A N n P).hom
          (groupCohomology.map f (f.ihomTrivialPrecomp N φ) n x))
        ((groupHomologyIso A n P).hom y) =
      TauCeti.ChainComplex.kronecker k (Q.complex.coinvariantsTensorObj B) (ModuleCat.of k N) n
        ((groupCohomologyIhomIso B N n Q).hom x)
        ((groupHomologyIso B n Q).hom (groupHomology.map f φ n y)) := by
  let C := P.complex.coinvariantsTensorObj A
  let D := Q.complex.coinvariantsTensorObj B
  let t : C ⟶ D := f.coinvariantsTensorChainMap φ α
  let t' : D.linearYonedaObj k (ModuleCat.of k N) ⟶ C.linearYonedaObj k (ModuleCat.of k N) :=
    (TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k N)).map t.op
  let x' := (groupCohomologyIhomIso B N n Q).hom x
  have hco : (groupCohomologyIhomIso A N n P).hom
      (groupCohomology.map f (f.ihomTrivialPrecomp N φ) n x) = homologyMap t' n x' :=
    (ConcreteCategory.congr_hom (f.groupCohomologyIhomIso_hom_naturality φ N P Q α hα n) x).trans
      (ConcreteCategory.comp_apply (groupCohomologyIhomIso B N n Q).hom (homologyMap t' n) x)
  have hho : (groupHomologyIso B n Q).hom (groupHomology.map f φ n y) =
      homologyMap t n ((groupHomologyIso A n P).hom y) :=
    ConcreteCategory.congr_hom (f.groupHomologyIso_hom_naturality φ P Q α hα n) y
  have he := ConcreteCategory.congr_hom (TauCeti.ChainComplex.kronecker_naturality t n x')
    ((groupHomologyIso A n P).hom y)
  exact (congrArg (fun z ↦ TauCeti.ChainComplex.kronecker k C (ModuleCat.of k N) n z
    ((groupHomologyIso A n P).hom y)) hco).trans
    (he.trans (congrArg (TauCeti.ChainComplex.kronecker k D (ModuleCat.of k N) n x') hho.symm))

variable (A) in
/-- Pulling a class back along a group homomorphism and a compatible coefficient map is
adjoint to pushing the homology class forward along those maps. -/
theorem groupCohomologyKronecker_naturality {H : Type u} [Group H] {B : Rep.{u} k H}
    (f : G →* H) (φ : A ⟶ res f B) (n : ℕ)
    (x : groupCohomology ((Rep.ihom B).obj (Rep.trivial k H N)) n)
    (y : groupHomology A n) :
    A.groupCohomologyKronecker N n (groupCohomology.map f (f.ihomTrivialPrecomp N φ) n x) y =
      B.groupCohomologyKronecker N n x (groupHomology.map f φ n y) :=
  kronecker_naturality_of_resolution f φ n (barResolution k G) (barResolution k H)
    (TauCeti.Rep.barComplex.resChainMap f) (TauCeti.Rep.barComplex.resChainMap_f_zero_comp_π f)
    x y

variable (A) in
/-- A linear map on the target module commutes with the group cohomology pairing. -/
theorem groupCohomologyKronecker_map {N' : Type u} [AddCommGroup N'] [Module k N']
    (g : N →ₗ[k] N') (n : ℕ) (x : groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n)
    (y : groupHomology A n) :
    A.groupCohomologyKronecker N' n
        (groupCohomology.map (MonoidHom.id G)
          ((Rep.ihom A).map ((Rep.trivialFunctor k G).map (ModuleCat.ofHom g))) n x) y =
      g (A.groupCohomologyKronecker N n x y) := by
  let P := barResolution k G
  have h := (CommSq.horiz_inv (f := (groupCohomologyIhomIso A N n P).symm)
    (i := (groupCohomologyIhomIso A N' n P).symm)
    ⟨(groupCohomologyIhomIso_inv_naturality_right A N g n P).symm⟩).w.symm
  have hx := ConcreteCategory.congr_hom h x
  simp only [ConcreteCategory.comp_apply, Iso.symm_inv] at hx
  -- Apply the coefficient square to the transported cohomology class.
  dsimp only [groupCohomologyKronecker, LinearMap.comp_apply, Linear.leftComp_apply]
  rw [hx, TauCeti.ChainComplex.kronecker_coefficient_naturality]
  rfl

private theorem kronecker_eq_resolution (n : ℕ)
    (P : ProjectiveResolution (Rep.trivial k G k))
    (x : groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n) (y : groupHomology A n) :
    A.groupCohomologyKronecker N n x y =
      TauCeti.ChainComplex.kronecker k (P.complex.coinvariantsTensorObj A) (ModuleCat.of k N) n
        ((groupCohomologyIhomIso A N n P).hom x) ((groupHomologyIso A n P).hom y) := by
  let Q := barResolution k G
  let α := ProjectiveResolution.lift (𝟙 _) Q P
  have hα := (ProjectiveResolution.lift_commutes_zero (𝟙 _) Q P).trans (Category.comp_id _)
  have he := kronecker_naturality_of_resolution (MonoidHom.id G) (𝟙 A) n Q P α hα x y
  simp only [MonoidHom.ihomTrivialPrecomp_id, groupCohomology.map_id, groupHomology.map_id,
    ConcreteCategory.id_apply] at he
  exact he

variable (A) in
/-- Evaluate on representatives from any projective resolution of the trivial representation.
For the standard resolution, use `Rep.standardComplex.xIso` to represent a homogeneous tuple
as a basis vector. On a tensor class `⟦a ⊗ [g₀, …, gₙ]⟧`,
`Rep.coinvariantsTensorHomLinearEquiv_symm_apply_coinvariantsTensorMk` evaluates the
homogeneous cochain at `(g₀, …, gₙ)` and applies it to `a`. -/
theorem groupCohomologyKronecker_resolution_π (n : ℕ)
    (P : ProjectiveResolution (Rep.trivial k G k))
    (κ : (P.complex.linearYonedaObj k ((Rep.ihom A).obj (Rep.trivial k G N))).cycles n)
    (c : (P.complex.coinvariantsTensorObj A).cycles n) :
    A.groupCohomologyKronecker N n
        ((groupCohomologyIso _ n P).inv ((P.complex.linearYonedaObj k
          ((Rep.ihom A).obj (Rep.trivial k G N))).homologyπ n κ))
        ((groupHomologyIso A n P).inv ((P.complex.coinvariantsTensorObj A).homologyπ n c)) =
      (coinvariantsTensorHomLinearEquiv A N (P.complex.X n)).symm
        ((P.complex.linearYonedaObj k ((Rep.ihom A).obj (Rep.trivial k G N))).iCycles n κ)
        ((P.complex.coinvariantsTensorObj A).iCycles n c) := by
  let adj := P.complex.coinvariantsTensorObjLinearYonedaObjIso A N
  let t := adj.inv
  let e := groupCohomologyIhomIso A N n P
  have hcomp : homologyMap t n ≫ e.inv = (groupCohomologyIso _ n P).inv :=
    (Iso.inv_comp_eq (homologyMapIso adj n)).2 (groupCohomologyIhomIso_inv A N n P)
  have hκ : (groupCohomologyIso _ n P).inv ≫ e.hom = homologyMap t n :=
    (Iso.eq_comp_inv e).1 hcomp.symm
  have he := ConcreteCategory.congr_hom hκ
    ((P.complex.linearYonedaObj k ((Rep.ihom A).obj (Rep.trivial k G N))).homologyπ n κ)
  have hπ := ConcreteCategory.congr_hom (homologyπ_naturality t n) κ
  have hi := ConcreteCategory.congr_hom (cyclesMap_i t n) κ
  simp only [ConcreteCategory.comp_apply] at he hπ hi
  rw [kronecker_eq_resolution n P, he, hπ, ModuleCat.hom_inv_apply,
    TauCeti.ChainComplex.kronecker_homologyπ_homologyπ, hi]
  exact congrArg (fun ℓ : (P.complex.coinvariantsTensorObj A).X n ⟶ ModuleCat.of k N ↦
    ℓ ((P.complex.coinvariantsTensorObj A).iCycles n c))
    (coinvariantsTensorObjLinearYonedaObjIso_inv_f_apply A P.complex N n _)

private def barCochainIso :
    groupCohomology.inhomogeneousCochains ((Rep.ihom A).obj (Rep.trivial k G N)) ≅
      ((barComplex k G).coinvariantsTensorObj A).linearYonedaObj k (ModuleCat.of k N) :=
  groupCohomology.inhomogeneousCochainsIso _ ≪≫
    ((barComplex k G).coinvariantsTensorObjLinearYonedaObjIso A N).symm

private theorem barCochainIso_hom_f_apply (n : ℕ)
    (κ : (Fin n → G) → (Rep.ihom A).obj (Rep.trivial k G N)) (c : (Fin n → G) →₀ A) :
    ConcreteCategory.hom (X := ((barComplex k G).coinvariantsTensorObj A).X n)
        (Y := ModuleCat.of k N) ((barCochainIso (A := A) (N := N)).hom.f n κ)
        ((groupHomology.inhomogeneousChainsIso A).hom.f n c) =
      c.sum (fun g a ↦ DFunLike.coe (F := A →ₗ[k] N) (κ g) a) := by
  let ℓ : (Fin n → G) → A →ₗ[k] N := κ
  let f : ((barComplex k G).coinvariantsTensorObj A).X n ⟶ ModuleCat.of k N :=
    (barCochainIso (A := A) (N := N)).hom.f n κ
  have he : f.hom.comp ((groupHomology.inhomogeneousChainsIso A).hom.f n).hom =
      Finsupp.lsum k ℓ := by
    refine Finsupp.lhom_ext fun g a ↦ ?_
    let basisElt : (barComplex k G).X n := Finsupp.single g (MonoidAlgebra.single 1 1)
    have hchain : (groupHomology.inhomogeneousChainsIso A).hom.f n (Finsupp.single g a) =
        coinvariantsTensorMk A ((barComplex k G).X n) a basisElt :=
      finsuppToCoinvariantsTensorFree_single g a
    have hcochain :
        ((groupCohomology.inhomogeneousCochainsIso
          ((Rep.ihom A).obj (Rep.trivial k G N))).hom.f n κ).hom basisElt = κ g := by
      -- The bar cochain comparison extends a function from the free generators equivariantly.
      exact (Representation.freeLift_single_single _ g (1 : G) (1 : k) κ).trans
        (by rw [one_smul, map_one]; rfl)
    simp only [LinearMap.comp_apply, Finsupp.lsum_single]
    rw [hchain]
    -- The component of the composite is the inverse tensor-coinvariants adjunction.
    have hf : f = (Rep.coinvariantsTensorHomLinearEquiv A N ((barComplex k G).X n)).symm
        ((groupCohomology.inhomogeneousCochainsIso
          ((Rep.ihom A).obj (Rep.trivial k G N))).hom.f n κ) := by
      simp only [f, barCochainIso, Iso.trans_hom, Iso.symm_hom, comp_f,
        ConcreteCategory.comp_apply]
      exact coinvariantsTensorObjLinearYonedaObjIso_inv_f_apply A (barComplex k G) N n _
    rw [hf, Rep.coinvariantsTensorHomLinearEquiv_symm_apply_coinvariantsTensorMk, hcochain]
  exact LinearMap.congr_fun he c

private theorem barCochainIso_homologyMap_hom (n : ℕ) :
    homologyMap (barCochainIso (A := A) (N := N)).hom n =
      (groupCohomologyIhomIso A N n (barResolution k G)).hom := by
  let D := (Rep.ihom A).obj (Rep.trivial k G N)
  let e := groupCohomology.inhomogeneousCochainsIso D
  let X : ChainComplex (Rep.{u} k G) ℕ := barComplex k G
  have h₀ : HomologicalComplex.Hom.f (𝟙 X) 0 ≫ (barResolution k G).π.f 0 =
      (barResolution k G).π.f 0 := Category.id_comp _
  have hid := ChainComplex.homologyMap_linearYonedaFunctor_map_id k D X n
  have h := (TauCeti.Rep.groupCohomologyIso_inv_eq_homologyMap D (barResolution k G)
    (𝟙 X) h₀ n).trans ((homologyMap_comp _ e.inv n).trans
      ((congrArg (· ≫ homologyMap e.inv n) hid).trans (Category.id_comp _)))
  let adj := (barComplex k G).coinvariantsTensorObjLinearYonedaObjIso A N
  have h' : (groupCohomologyIhomIso A N n (barResolution k G)).inv =
      (homologyMapIso (barCochainIso (A := A) (N := N)) n).inv :=
    (groupCohomologyIhomIso_inv A N n (barResolution k G)).trans
      ((congrArg (homologyMap adj.hom n ≫ ·) h).trans (homologyMap_comp adj.hom e.inv n).symm)
  exact congrArg Iso.inv (Iso.ext h'.symm :
    (homologyMapIso (barCochainIso (A := A) (N := N)) n).symm =
      (groupCohomologyIhomIso A N n (barResolution k G)).symm)

variable (A) in
/-- On inhomogeneous representatives the pairing is the sum of evaluations of the cocycle
at each tuple in the cycle, applied to the coefficient carried by that tuple. -/
theorem groupCohomologyKronecker_π (n : ℕ)
    (κ : groupCohomology.cocycles ((Rep.ihom A).obj (Rep.trivial k G N)) n)
    (c : groupHomology.cycles A n) :
    A.groupCohomologyKronecker N n (groupCohomology.π _ n κ) (groupHomology.π A n c) =
      (groupHomology.iCycles A n c).sum
        (fun g a ↦ DFunLike.coe (F := A →ₗ[k] N) (groupCohomology.iCocycles _ n κ g) a) := by
  let ψ := (barCochainIso (A := A) (N := N)).hom
  let t := (groupHomology.inhomogeneousChainsIso A).hom
  have hbar : (groupHomologyIso A n (barResolution k G)).hom = homologyMap t n := by
    let X : ChainComplex (Rep.{u} k G) ℕ := barComplex k G
    have h₀ : HomologicalComplex.Hom.f (𝟙 X) 0 ≫ (barResolution k G).π.f 0 =
        (barResolution k G).π.f 0 := Category.id_comp _
    have hid := (((coinvariantsTensor k G).obj A).mapHomologicalComplex
      (ComplexShape.down ℕ)).map_id X
    exact (groupHomologyIso_hom_eq_homologyMap A (barResolution k G) (𝟙 X) h₀ n).trans
      ((congrArg (fun f ↦ homologyMap (t ≫ f) n) hid).trans
        (congrArg (homologyMap · n) (Category.comp_id t)))
  have hκ := ConcreteCategory.congr_hom (homologyπ_naturality ψ n) κ
  have hc := ConcreteCategory.congr_hom (homologyπ_naturality t n) c
  simp only [ConcreteCategory.comp_apply] at hκ hc
  -- The cycle classes are the homology projections in the inhomogeneous complexes.
  have evaluate := TauCeti.ChainComplex.kronecker_homologyπ_homologyπ n
    (cyclesMap ψ n κ) (cyclesMap t n c)
  rw [← hκ, ← hc, barCochainIso_homologyMap_hom, ← hbar] at evaluate
  have hκ' := ConcreteCategory.congr_hom (cyclesMap_i ψ n) κ
  have hc' := ConcreteCategory.congr_hom (cyclesMap_i t n) c
  simp only [ConcreteCategory.comp_apply] at hκ' hc'
  rw [hκ', hc'] at evaluate
  exact evaluate.trans (barCochainIso_hom_f_apply n _ _)

variable (A) in
/-- The inhomogeneous coboundary and boundary are adjoint under evaluation.
Consequently boundaries pair to zero with cocycles, and coboundaries with cycles. -/
theorem groupCohomologyKronecker_d (n : ℕ)
    (κ : (Fin n → G) → (Rep.ihom A).obj (Rep.trivial k G N))
    (c : (Fin (n + 1) → G) →₀ A) :
    c.sum (fun g a ↦ DFunLike.coe (F := A →ₗ[k] N)
      (inhomogeneousCochains.d _ n κ g) a) =
      (groupHomology.inhomogeneousChains.d A n c).sum
        (fun g a ↦ DFunLike.coe (F := A →ₗ[k] N) (κ g) a) := by
  let ψ := (barCochainIso (A := A) (N := N)).hom
  let t := (groupHomology.inhomogeneousChainsIso A).hom
  have hκ := ConcreteCategory.congr_hom (ψ.comm n (n + 1)) κ
  have hc := ConcreteCategory.congr_hom (t.comm (n + 1) n) c
  simp only [ConcreteCategory.comp_apply] at hκ hc
  rw [← barCochainIso_hom_f_apply, ← barCochainIso_hom_f_apply]
  -- Use the two chain map identities in the presentations with `.d` of the complexes.
  rw [← groupCohomology.inhomogeneousCochains.d_def, ← groupHomology.inhomogeneousChains.d_def,
    ← hκ, TauCeti.ChainComplex.linearYonedaObj_d_apply, ConcreteCategory.comp_apply, hc]

variable (A) in
/-- In degree zero an invariant functional evaluates on the image of an element in the
coinvariants by applying the functional to that element. -/
@[simp↓]
theorem groupCohomologyKronecker_zero (x : ((Rep.ihom A).obj (Rep.trivial k G N)).ρ.invariants)
    (a : A) :
    A.groupCohomologyKronecker N 0 ((groupCohomology.H0Iso _).inv x) (groupHomology.H0π A a) =
      DFunLike.coe (F := A →ₗ[k] N) x.val a := by
  let D := (Rep.ihom A).obj (Rep.trivial k G N)
  let κ := (groupCohomology.cocyclesIso₀ D).inv x
  let c := (groupHomology.cyclesIso₀ A).inv a
  have hκ : groupCohomology.π D 0 κ = (groupCohomology.H0Iso D).inv x := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.H0Iso D).hom).1 inferInstance
    simp [κ]
  have hco := groupCohomology.cocyclesIso₀_inv_comp_iCocycles_apply D x
  have hho := groupHomology.cyclesIso₀_inv_comp_iCycles_apply A a
  rw [← hκ]
  -- The homology class of `c` is the canonical quotient map, and its chain is a singleton.
  exact (A.groupCohomologyKronecker_π 0 κ c).trans (by
    rw [hco, hho]
    exact Finsupp.lsum_single (S := k) (fun _ : Fin 0 → G ↦ (x.val : A →ₗ[k] N)) default a)

end Rep
