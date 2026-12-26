/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.CoinvariantsTensor
public import TauCeti.Algebra.Homology.Kronecker
public import TauCeti.RepresentationTheory.Rep.Dual
import TauCeti.RepresentationTheory.LinHom.Basic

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
* `Rep.groupCohomologyKronecker_naturality` gives naturality for group and representation maps.
* `Rep.groupCohomologyKronecker_coefficient_naturality` gives naturality in the target module.
* `Rep.sum_inhomogeneousCochains_d_eq_sum_inhomogeneousChains_d` gives the adjointness of the bar
  differentials.
* `Rep.groupCohomologyKronecker_π_π` evaluates the pairing on inhomogeneous representatives.
* `Rep.groupCohomologyKronecker_eq_resolution` identifies the pairing on arbitrary classes
  with the Kronecker pairing for any projective resolution.
* `Rep.inhomogeneousCochainsDualIso` identifies the cochains with values in `Homₖ(A, N)` with the
  linear dual of the inhomogeneous chains of `A`, and `Rep.groupCohomologyKronecker_eq_kronecker`
  identifies the pairing with the Kronecker map of the inhomogeneous chains.
* `Rep.groupCohomologyKronecker_bijective_zero` and
  `Rep.groupCohomologyKronecker_bijective_of_injective`: the pairing induces a bijection
  `Hⁿ(G, Homₖ(A, N)) ⟶ Hom(Hₙ(G, A), N)` for `n = 0`, and for every `n` when `N` is injective.
* `Rep.groupCohomologyKronecker_resolution_π` evaluates it in any projective resolution.
* `Rep.groupCohomologyKronecker_H0Iso_inv_H0π` computes it on invariants and coinvariants.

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
  rw [hco, hho]
  exact he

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
theorem groupCohomologyKronecker_coefficient_naturality {N' : Type u}
    [AddCommGroup N'] [Module k N']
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
  exact ModuleCat.comp_apply _ _ _

variable (A N) in
/-- Transporting both classes along the comparisons for any projective resolution identifies the
group cohomology pairing with the Kronecker pairing of the tensor coinvariant complex.
The chain pairing uses `ModuleCat.instLinear` for the scalar action on morphisms. Use that
instance when writing the formula over a concrete ring such as `ℤ`. -/
theorem groupCohomologyKronecker_eq_resolution (n : ℕ)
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

section InhomogeneousChains

variable (A N)

/-- **Cochains are the dual of chains**: the inhomogeneous cochains with values in `Homₖ(A, N)`
are the linear dual with values in `N` of the inhomogeneous chains with coefficients in `A`. -/
def inhomogeneousCochainsDualIso :
    groupCohomology.inhomogeneousCochains ((Rep.ihom A).obj (Rep.trivial k G N)) ≅
      (groupHomology.inhomogeneousChains A).linearYonedaObj k (ModuleCat.of k N) :=
  A.inhomogeneousCochainsIhomIso N ≪≫
    (TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k N)).mapIso
      (groupHomology.inhomogeneousChainsIso A).op

/-- The duality of cochains and chains is `Rep.inhomogeneousCochainsIhomIso` followed by the dual of
the chain map `groupHomology.inhomogeneousChainsIso`. -/
theorem inhomogeneousCochainsDualIso_hom :
    (A.inhomogeneousCochainsDualIso N).hom =
      (A.inhomogeneousCochainsIhomIso N).hom ≫
        (TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k N)).map
          (groupHomology.inhomogeneousChainsIso A).hom.op :=
  (rfl)

/-- The linear form of a cochain sums the values of the cochain at the tuples of a chain, applied
to their coefficients. -/
theorem inhomogeneousCochainsDualIso_hom_f_apply (n : ℕ)
    (κ : (Fin n → G) → (Rep.ihom A).obj (Rep.trivial k G N)) (c : (Fin n → G) →₀ A) :
    ConcreteCategory.hom (X := (groupHomology.inhomogeneousChains A).X n)
        (Y := ModuleCat.of k N) ((A.inhomogeneousCochainsDualIso N).hom.f n κ) c =
      c.sum (fun g a ↦ DFunLike.coe (F := A →ₗ[k] N) (κ g) a) :=
  -- The two left sides agree by definition. The second factor of `inhomogeneousCochainsDualIso` is
  -- `linearYonedaFunctor` applied to `(inhomogeneousChainsIso A).op`, and this functor acts on a
  -- cochain by precomposition with the chain map
  -- (`TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply`, which holds by `rfl`). So the left
  -- side is the cochain of the first factor at the chain `(inhomogeneousChainsIso A).hom.f n c`,
  -- which is the left side of `inhomogeneousCochainsIhomIso_hom_f_apply`.
  A.inhomogeneousCochainsIhomIso_hom_f_apply N n κ c

/-- The linear form of a cochain `κ` sends the chain `a [g]` to `κ g a`. -/
-- `simp↓`: the lemma is tried before `simp` rewrites the types of the chain complexes in it.
@[simp↓]
theorem inhomogeneousCochainsDualIso_hom_f_single (n : ℕ)
    (κ : (Fin n → G) → (Rep.ihom A).obj (Rep.trivial k G N)) (g : Fin n → G) (a : A) :
    ConcreteCategory.hom (X := (groupHomology.inhomogeneousChains A).X n)
        (Y := ModuleCat.of k N) ((A.inhomogeneousCochainsDualIso N).hom.f n κ)
          (Finsupp.single g a) = DFunLike.coe (F := A →ₗ[k] N) (κ g) a :=
  (A.inhomogeneousCochainsDualIso_hom_f_apply N n κ _).trans
    (Finsupp.sum_single_index (map_zero (F := A →ₗ[k] N) (κ g)))

/-- The pairing of group cohomology with group homology is the Kronecker map of the complex of
inhomogeneous chains. -/
theorem groupCohomologyKronecker_eq_kronecker (n : ℕ)
    (x : groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n) :
    A.groupCohomologyKronecker N n x =
      TauCeti.ChainComplex.kronecker k (groupHomology.inhomogeneousChains A) (ModuleCat.of k N) n
        (homologyMap (A.inhomogeneousCochainsDualIso N).hom n x) := by
  let t := (groupHomology.inhomogeneousChainsIso A).hom
  let t' := (TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k N)).map t.op
  have hx : homologyMap (A.inhomogeneousCochainsDualIso N).hom n x =
      homologyMap t' n (homologyMap (A.inhomogeneousCochainsIhomIso N).hom n x) := by
    rw [inhomogeneousCochainsDualIso_hom]
    -- `homologyMap_comp` does not rewrite here: the object `(linearYonedaFunctor k _).obj (op X)`
    -- in the type of `t'` is `X.linearYonedaObj k _` only by definition, and `exact` identifies
    -- the two.
    exact (ConcreteCategory.congr_hom
      (homologyMap_comp (A.inhomogeneousCochainsIhomIso N).hom t' n) x).trans
        (ConcreteCategory.comp_apply _ _ _)
  refine ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
  refine (A.groupCohomologyKronecker_eq_resolution N n (barResolution k G) x y).trans ?_
  rw [groupHomologyIso_barResolution_hom, ← inhomogeneousCochainsIhomIso_homologyMap_hom, hx]
  -- `exact` identifies the same two objects.
  exact (ConcreteCategory.congr_hom (TauCeti.ChainComplex.kronecker_naturality t n _) y).symm

/-- The cohomology of `Homₖ(A, N)` as the cohomology of the dual of the inhomogeneous chains of
`A`: the isomorphism that `Rep.inhomogeneousCochainsDualIso` induces on cohomology. -/
def groupCohomologyDualEquiv (n : ℕ) :
    groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n ≃ₗ[k]
      ((groupHomology.inhomogeneousChains A).linearYonedaObj k (ModuleCat.of k N)).homology n :=
  (homologyMapIso (A.inhomogeneousCochainsDualIso N) n).toLinearEquiv

/-- `Rep.groupCohomologyDualEquiv` is the map that `Rep.inhomogeneousCochainsDualIso` induces on
cohomology. -/
theorem groupCohomologyDualEquiv_apply (n : ℕ)
    (x : groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n) :
    A.groupCohomologyDualEquiv N n x =
      homologyMap (A.inhomogeneousCochainsDualIso N).hom n x :=
  (rfl)

private theorem coe_groupCohomologyKronecker (n : ℕ) :
    ⇑(A.groupCohomologyKronecker N n) =
      TauCeti.ChainComplex.kronecker k (groupHomology.inhomogeneousChains A) (ModuleCat.of k N) n ∘
        A.groupCohomologyDualEquiv N n :=
  funext fun x ↦ by
    rw [Function.comp_apply, groupCohomologyDualEquiv_apply, groupCohomologyKronecker_eq_kronecker]

/-- **Degree zero**: over every commutative ring, the pairing induces a bijection
`H⁰(G, Homₖ(A, N)) ⟶ Hom(H₀(G, A), N)`. -/
theorem groupCohomologyKronecker_bijective_zero :
    Function.Bijective (A.groupCohomologyKronecker N 0) := by
  rw [coe_groupCohomologyKronecker]
  exact (TauCeti.ChainComplex.kronecker_bijective_of_isIso 0).comp
    (A.groupCohomologyDualEquiv N 0).bijective

/-- **Injective coefficients**: over every commutative ring, if `N` is an injective module, then
the pairing induces a bijection `Hⁿ(G, Homₖ(A, N)) ⟶ Hom(Hₙ(G, A), N)` in every degree. -/
theorem groupCohomologyKronecker_bijective_of_injective [Injective (ModuleCat.of k N)] (n : ℕ) :
    Function.Bijective (A.groupCohomologyKronecker N n) := by
  rw [coe_groupCohomologyKronecker]
  exact (TauCeti.ChainComplex.kronecker_bijective n).comp
    (A.groupCohomologyDualEquiv N n).bijective

end InhomogeneousChains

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
  rw [A.groupCohomologyKronecker_eq_resolution N n P, he, hπ, ModuleCat.hom_inv_apply,
    TauCeti.ChainComplex.kronecker_homologyπ_homologyπ, hi]
  exact congrArg (fun ℓ : (P.complex.coinvariantsTensorObj A).X n ⟶ ModuleCat.of k N ↦
    ℓ ((P.complex.coinvariantsTensorObj A).iCycles n c))
    (coinvariantsTensorObjLinearYonedaObjIso_inv_f_apply A P.complex N n _)

variable (A) in
/-- On inhomogeneous representatives the pairing is the sum of evaluations of the cocycle
at each tuple in the cycle, applied to the coefficient carried by that tuple. -/
@[simp↓]
theorem groupCohomologyKronecker_π_π (n : ℕ)
    (κ : groupCohomology.cocycles ((Rep.ihom A).obj (Rep.trivial k G N)) n)
    (c : groupHomology.cycles A n) :
    A.groupCohomologyKronecker N n (groupCohomology.π _ n κ) (groupHomology.π A n c) =
      (groupHomology.iCycles A n c).sum
        (fun g a ↦ DFunLike.coe (F := A →ₗ[k] N) (groupCohomology.iCocycles _ n κ g) a) := by
  let ψ := (A.inhomogeneousCochainsIhomIso N).hom
  let t := (groupHomology.inhomogeneousChainsIso A).hom
  have hκ := ConcreteCategory.congr_hom (homologyπ_naturality ψ n) κ
  have hc := ConcreteCategory.congr_hom (homologyπ_naturality t n) c
  simp only [ConcreteCategory.comp_apply] at hκ hc
  -- The cycle classes are the homology projections in the inhomogeneous complexes.
  have evaluate := TauCeti.ChainComplex.kronecker_homologyπ_homologyπ n
    (cyclesMap ψ n κ) (cyclesMap t n c)
  rw [← hκ, ← hc, inhomogeneousCochainsIhomIso_homologyMap_hom,
    ← groupHomologyIso_barResolution_hom] at evaluate
  have hκ' := ConcreteCategory.congr_hom (cyclesMap_i ψ n) κ
  have hc' := ConcreteCategory.congr_hom (cyclesMap_i t n) c
  simp only [ConcreteCategory.comp_apply] at hκ' hc'
  rw [hκ', hc'] at evaluate
  exact evaluate.trans (A.inhomogeneousCochainsIhomIso_hom_f_apply N n _ _)

variable (A) in
/-- The inhomogeneous coboundary and boundary are adjoint under evaluation.
Consequently boundaries pair to zero with cocycles, and coboundaries with cycles. -/
theorem sum_inhomogeneousCochains_d_eq_sum_inhomogeneousChains_d (n : ℕ)
    (κ : (Fin n → G) → (Rep.ihom A).obj (Rep.trivial k G N))
    (c : (Fin (n + 1) → G) →₀ A) :
    c.sum (fun g a ↦ DFunLike.coe (F := A →ₗ[k] N)
      (inhomogeneousCochains.d _ n κ g) a) =
      (groupHomology.inhomogeneousChains.d A n c).sum
        (fun g a ↦ DFunLike.coe (F := A →ₗ[k] N) (κ g) a) := by
  let ψ := (A.inhomogeneousCochainsIhomIso N).hom
  let t := (groupHomology.inhomogeneousChainsIso A).hom
  have hκ := ConcreteCategory.congr_hom (ψ.comm n (n + 1)) κ
  have hc := ConcreteCategory.congr_hom (t.comm (n + 1) n) c
  simp only [ConcreteCategory.comp_apply] at hκ hc
  rw [← A.inhomogeneousCochainsIhomIso_hom_f_apply N,
    ← A.inhomogeneousCochainsIhomIso_hom_f_apply N]
  -- Use the two chain map identities in the presentations with `.d` of the complexes.
  rw [← groupCohomology.inhomogeneousCochains.d_def, ← groupHomology.inhomogeneousChains.d_def,
    ← hκ, TauCeti.ChainComplex.linearYonedaObj_d_apply, ConcreteCategory.comp_apply, hc]

open _root_.groupCohomology in
/-- Inhomogeneous cochains of the contragredient and chains of the original
representation have adjoint differentials under the evaluation pairing. -/
theorem sum_inhomogeneousCochains_d_dual (M : Rep.{u} k G) (n : ℕ)
    (κ : (Fin n → G) → M.dual) (c : (Fin (n + 1) → G) →₀ M) :
    c.sum (fun g a ↦ inhomogeneousCochains.d M.dual n κ g a) =
      (groupHomology.inhomogeneousChains.d M n c).sum (fun g a ↦ κ g a) := by
  -- The scalar internal hom and the contragredient have the same carrier of linear forms.
  let differential (ρ : Representation k G (Module.Dual k M)) :
      ModuleCat.of k ((Fin n → G) → Module.Dual k M) ⟶
        ModuleCat.of k ((Fin (n + 1) → G) → Module.Dual k M) :=
    inhomogeneousCochains.d (Rep.of ρ) n
  have hd : inhomogeneousCochains.d ((Rep.ihom M).obj (Rep.trivial k G k)) n =
      inhomogeneousCochains.d M.dual n :=
    congrArg differential M.ρ.linHom_trivial_eq_dual
  have he := M.sum_inhomogeneousCochains_d_eq_sum_inhomogeneousChains_d (N := k) n κ c
  rw [hd] at he
  exact he

open _root_.groupCohomology in
/-- The inhomogeneous coboundary commutes with evaluation into the double contragredient. -/
theorem inhomogeneousCochains_d_eval (M : Rep.{u} k G) (n : ℕ) (x : (Fin n → G) → M)
    (g : Fin (n + 1) → G) (φ : Module.Dual k M) :
    inhomogeneousCochains.d M.dual.dual n (M.doubleDualEval.hom ∘ x) g φ =
      φ (inhomogeneousCochains.d M n x g) := by
  have h := (cochainsMap (A := M) (MonoidHom.id G) M.doubleDualEval).comm n (n + 1)
  rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_def] at h
  have hx := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, cochainsMap_id_f_hom_eq_compLeft] at hx
  exact (congrArg (fun y ↦ y g φ) hx).trans (M.doubleDualEval_hom_apply _ _)

variable (A) in
/-- In degree zero an invariant functional evaluates on the image of an element in the
coinvariants by applying the functional to that element. -/
@[simp↓]
theorem groupCohomologyKronecker_H0Iso_inv_H0π
    (x : ((Rep.ihom A).obj (Rep.trivial k G N)).ρ.invariants)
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
  exact (A.groupCohomologyKronecker_π_π 0 κ c).trans (by
    rw [hco, hho]
    exact Finsupp.lsum_single (S := k) (fun _ : Fin 0 → G ↦ (x.val : A →ₗ[k] N)) default a)

end Rep
