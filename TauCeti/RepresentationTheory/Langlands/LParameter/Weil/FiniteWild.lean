/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FinitePresentation
public import TauCeti.Algebra.AlgebraicGroup.CrossedCocycle.Discretization
public import TauCeti.RepresentationTheory.Langlands.LParameter.Inflation
public import TauCeti.RepresentationTheory.Langlands.LParameter.Weil.Discretization
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
import TauCeti.GroupTheory.CrossedCocycle.FinitePresentation
import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.FinitePresentation

/-!
# L-parameters of bounded wild ramification

Let `K` be a nonarchimedean local field with residue characteristic `p`, let `R` be a noetherian
profinite ring in which `p` is invertible, for instance `ℤ_ℓ`, and let `G` be a closed subgroup of
`GLₙ` over `R` with an action of a group `Q`. The Weil group `W_K` acts on `G` through a continuous
homomorphism `η : W_K → Q`. The kernel of this action is open, and the arithmetic Frobenius lift
that is chosen to define the discretized Weil group `W_K⁰` acts by an automorphism of finite order.
Let `P` be an open subgroup of wild inertia that is normal in `W_K⁰` and acts trivially. This file
describes the L-parameters of `W_K` with values in `G(A)` that are trivial on `P`, for an arbitrary
`R`-algebra `A` without a topology.

L-parameters of `W_K` are the same as L-parameters of `W_K⁰`
(`TauCeti.LParameter.weilDiscretizationEquiv`), and `P` is open in `W_K⁰`. So the L-parameters that
are trivial on `P` are the crossed cocycles of the abstract group `W_K⁰ / P`. There is no longer a
continuity condition. The group `W_K⁰ / P` is finitely presented, so these L-parameters are the
points of an affine scheme of finite presentation over `R`.

Let `N` be a subgroup of wild inertia that is normal in `W_K` and open in wild inertia, and suppose
that `W_K / N` acts on `G` through a homomorphism `q` to an abstract group, that the kernel of this
action is open, and that the chosen Frobenius lift acts by an automorphism of finite order. Then the
abstract group `W_K⁰ / N` is a discretization of the topological group `W_K / N`, for crossed
cocycles with values in `G` (`TauCeti.CrossedCocycle.IsDiscretization`). The continuity condition is
on `W_K / N`, with the topology from `W_K`. There is no condition on the group `W_K⁰ / N`, which is
finitely presented
(`TauCeti.ClassFieldTheory.WeilDiscretization.isFinitelyPresented_quotient_comap_toWeil`). So
`W_K⁰ / N` and `W_K / N` satisfy the conditions on the groups in
`TauCeti.CrossedCocycle.IsDiscretization.torsionFreePointsEquiv`, if `q` is locally constant. That
theorem has two more hypotheses: the coordinate ring of `G` has a left cointegral with value `1` at
the unit after extension of scalars to the total ring of fractions of `R`, which can fail for a
closed subgroup of `GLₙ`, and the algebra of values is torsion-free.

## Main definitions

* `TauCeti.LParameter.finiteWildEquiv`: the bijection between the crossed cocycles of `W_K⁰ / P` and
  the L-parameters of `W_K` that are trivial on `P`.

## Main results

* `TauCeti.LParameter.coe_finiteWildEquiv_map` and `TauCeti.LParameter.coe_finiteWildEquiv_smul`:
  the bijection commutes with change of coefficients and, if `Q` is discrete, with gauge.
* `TauCeti.LParameter.exists_finitePresentation_forall_existsUnique_map_eq`: there is a universal
  L-parameter that is trivial on `P`, over a finitely presented `R`-algebra.
* `TauCeti.LParameter.exists_normal_isOpen_comap_wildInertiaToWeil_forall_apply_eq_one`:
  each L-parameter of `W_K` is trivial on a subgroup of wild inertia that is normal in `W_K` and
  open in wild inertia. Here the topology of the noetherian ring `R` is `I`-adic for an ideal `I` in
  the Jacobson radical, for instance if `R` is compact and Hausdorff, and the residue characteristic
  of `K` is invertible in `R`.
* `TauCeti.LParameter.isDiscretization_weilDiscretization_quotient`: the group `W_K⁰ / N` is a
  discretization of `W_K / N`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.1.3 and the discussion after Proposition VIII.3.7.
* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §1.2, §2.1 and
  Corollary 4.2.
-/

public section

open CategoryTheory Topology ValuativeRel WithConv
open TauCeti.CommHopfAlgCat (cocycleFunctor pointsAction mapValue_pointsAction pointsAction_comp)
open TauCeti.ClassFieldTheory TauCeti.ClassFieldTheory.WeilDiscretization

universe u v w

namespace TauCeti.LParameter

variable {K : Type w} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Δ : Subgroup (tameQuotient K)}
  {R : Type v} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [T2Space R] [IsNoetherianRing R] {H : _root_.CommHopfAlgCat.{u} R} {Q : Type*} [Group Q]
  [TopologicalSpace Q]
  {ρ : Q →* Aut H} {η : WeilGroup K →ₜ* Q} {n : ℕ}
  {f : GeneralLinear.coordinateHopfAlgebra R n →ₐc[R] H}
  (hf : Function.Surjective f) (hp : IsUnit (ringChar 𝓀[K] : R))
  (hη : IsOpen ((ρ.comp (η : WeilGroup K →* Q)).ker : Set (WeilGroup K))) {φ : WeilGroup K}
  (hφ : IsArithFrobeniusLift K (weilToAbsolute K φ)) (hηφ : IsOfFinOrder (ρ (η φ)))
  {τ : inertiaSubgroup K}
  (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
  (hΔ : Δ = Subgroup.closure {toTameQuotient K τ, toTameQuotient K (weilToAbsolute K φ)})
  {P : Subgroup (wildInertiaSubgroup K)} (hP : IsOpen (P : Set (wildInertiaSubgroup K)))
  [(P.map (ofWild Δ)).Normal]

section Equiv

variable {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {ρ' : WeilDiscretization Δ ⧸ P.map (ofWild Δ) →* Aut H}
  (hρ : ∀ x : WeilDiscretization Δ, ρ' x = ρ (η.comp (continuousToWeil Δ) x))

/-- **L-parameters trivial on `P` are cocycles of `W_K⁰ / P`.** Let `P` be an open subgroup of wild
inertia that is normal in `W_K⁰`. The crossed cocycles of the abstract group `W_K⁰ / P` correspond
to the L-parameters of `W_K` that are trivial on `P`. The action `ρ'` of `W_K⁰ / P` induces the
action of `W_K⁰`, so `P` acts trivially. The other hypotheses are those of
`TauCeti.LParameter.exists_forall_apply_toWeil_eq`. -/
noncomputable def finiteWildEquiv :
    CrossedCocycle (pointsAction ρ' A) ≃
      {ψ : LParameter ρ η A // ∀ w ∈ P, ψ (wildInertiaToWeil K w) = 1} :=
  (inflateEquiv (by rw [Subgroup.coe_map]; exact (isOpenEmbedding_ofWild Δ).isOpenMap _ hP)
    hρ).trans <|
    ((weilDiscretizationEquiv hf hp hη hφ hηφ hτ hΔ).subtypeEquiv fun ψ ↦ by simp).symm

/-- The L-parameter of a crossed cocycle of `W_K⁰ / P` has the values of this cocycle on `W_K⁰`. -/
@[simp]
theorem finiteWildEquiv_apply_toWeil (d : CrossedCocycle (pointsAction ρ' A))
    (x : WeilDiscretization Δ) :
    (finiteWildEquiv hf hp hη hφ hηφ hτ hΔ hP hρ d).val (toWeil Δ x) = d x := by
  simp [finiteWildEquiv]

@[simp]
theorem finiteWildEquiv_symm_apply
    (ψ : {ψ : LParameter ρ η A // ∀ w ∈ P, ψ (wildInertiaToWeil K w) = 1})
    (x : WeilDiscretization Δ) :
    (finiteWildEquiv hf hp hη hφ hηφ hτ hΔ hP hρ).symm ψ x = ψ.val (toWeil Δ x) := by
  simp [finiteWildEquiv]

/-- The description of the L-parameters trivial on `P` is natural in the algebra of values. -/
@[simp]
theorem coe_finiteWildEquiv_map (g : A →ₐ[R] B) (d : CrossedCocycle (pointsAction ρ' A)) :
    (finiteWildEquiv hf hp hη hφ hηφ hτ hΔ hP hρ
        (d.map (AlgHom.mapValue g) (mapValue_pointsAction ρ' g))).val =
      (finiteWildEquiv hf hp hη hφ hηφ hτ hΔ hP hρ d).val.map g := by
  simp [finiteWildEquiv]

/-- The description of the L-parameters trivial on `P` is equivariant for gauge if `Q` is
discrete. -/
@[simp]
theorem coe_finiteWildEquiv_smul [DiscreteTopology Q] (g : WithConv (H →ₐ[R] A))
    (d : CrossedCocycle (pointsAction ρ' A)) :
    (finiteWildEquiv hf hp hη hφ hηφ hτ hΔ hP hρ (g • d)).val =
      g • (finiteWildEquiv hf hp hη hφ hηφ hτ hΔ hP hρ d).val := by
  simp [finiteWildEquiv]

end Equiv

omit [IsTopologicalRing R] [CompactSpace R] [T2Space R] in
/-- **Each L-parameter of `W_K` has bounded wild ramification.** Let the topology of the noetherian
ring `R` be the `I`-adic one, for an ideal `I` in the Jacobson radical, and let the residue
characteristic of `K` be invertible in `R`. If `R` is compact and Hausdorff, then `I` can be the
Jacobson radical, by `IsNoetherianRing.isAdic_jacobson`. Let the action of `W_K` have open kernel,
and let `U` be a neighbourhood of `1` in `W_K`. Then each L-parameter is trivial on a subgroup `N ⊆
U` of wild inertia that is normal in `W_K` and open in wild inertia. -/
theorem exists_normal_isOpen_comap_wildInertiaToWeil_forall_apply_eq_one
    [Algebra.FiniteType R H] {I : Ideal R} (hI : IsAdic I) (hIj : I ≤ Ring.jacobson R) {A : Type*}
    [CommRing A] [Algebra R A] (hp : IsUnit (ringChar 𝓀[K] : R))
    (hη : IsOpen ((ρ.comp (η : WeilGroup K →* Q)).ker : Set (WeilGroup K)))
    {U : Set (WeilGroup K)} (hU : U ∈ 𝓝 1) (ψ : LParameter ρ η A) :
    ∃ N : Subgroup (WeilGroup K), N.Normal ∧
      N ≤ (wildInertiaToWeil K : wildInertiaSubgroup K →* WeilGroup K).range ∧
      IsOpen (N.comap (wildInertiaToWeil K : wildInertiaSubgroup K →* WeilGroup K) :
        Set (wildInertiaSubgroup K)) ∧
      (N : Set (WeilGroup K)) ⊆ U ∧ ∀ w ∈ N, ψ w = 1 := by
  -- The restriction of `ψ` to `W_K⁰` is locally constant, so `ψ` is trivial near `1` on wild
  -- inertia. This holds for each choice of `Δ`.
  let Δ : Subgroup (tameQuotient K) := ⊤
  have hη' : IsOpen ((ρ.comp (η.comp (continuousToWeil Δ) : WeilDiscretization Δ →* Q)).ker :
      Set (WeilDiscretization Δ)) := by
    rw [ContinuousMonoidHom.toMonoidHom_comp, ← MonoidHom.comp_assoc, ← MonoidHom.comap_ker]
    exact hη.preimage (continuousToWeil Δ).continuous
  obtain ⟨N, hN, hNo, -, hNU, hNψ⟩ := exists_normal_isOpen_forall_wildInertiaToWeil hU <|
    isLocallyConstant_iff_eventually_ofWild
      (c := (ψ.comap (continuousToWeil Δ)).toCrossedCocycle).1 <|
        isLocallyConstant_weilDiscretization hI hIj hp hη'
          (ψ.comap (continuousToWeil Δ))
  refine ⟨N ⊓ (weilToTameQuotient K).ker, inferInstance,
    inf_le_right.trans (range_wildInertiaToWeil K).ge, ?_, inf_le_left.trans hNU, ?_⟩
  · convert hNo.preimage (wildInertiaToWeil K).continuous using 1
    ext w
    simp [← range_wildInertiaToWeil]
  · rintro _ ⟨hwN, hw⟩
    obtain ⟨w, rfl⟩ := (range_wildInertiaToWeil K).ge hw
    have h : ψ (continuousToWeil Δ (ofWild Δ w)) = 1 := (comap_apply ψ _ _).symm.trans <|
      (toCrossedCocycle_apply _ _).symm.trans (hNψ w hwN)
    simpa using h

section Discretization

variable {N : Subgroup (WeilGroup K)} [N.Normal] {Q' : Type*} [Group Q'] {ρ' : Q' →* Aut H}
  {q : WeilGroup K ⧸ N →* Q'}

include hf hp hφ hτ hΔ in
/-- **`W_K⁰ / N` is a discretization of `W_K / N`**, for a subgroup `N` of wild inertia that is
normal in `W_K` and open in wild inertia. The group `W_K / N` acts through a homomorphism `q` to an
abstract group, and the kernel of this action is open. The image of `W_K⁰ / N` is dense, and each
crossed cocycle of the abstract group `W_K⁰ / N` with values in `G(S)` extends to a condensed
crossed cocycle of `W_K / N`. The extension is the descent to `W_K / N` of the L-parameter of `W_K`
that `TauCeti.LParameter.finiteWildEquiv` attaches to the crossed cocycle. The other hypotheses are
those of `TauCeti.LParameter.exists_forall_apply_toWeil_eq`. -/
theorem isDiscretization_weilDiscretization_quotient
    (hN : N ≤ (wildInertiaToWeil K : wildInertiaSubgroup K →* WeilGroup K).range)
    (hNo : IsOpen (N.comap (wildInertiaToWeil K : wildInertiaSubgroup K →* WeilGroup K) :
      Set (wildInertiaSubgroup K)))
    (hq : IsOpen ((ρ'.comp q).ker : Set (WeilGroup K ⧸ N))) (hqφ : IsOfFinOrder (ρ' (q φ))) :
    CrossedCocycle.IsDiscretization (fun S ↦ pointsAction ρ' S) q
      (QuotientGroup.map (N.comap (toWeil Δ)) N (toWeil Δ) le_rfl) := by
  let i := QuotientGroup.map (N.comap (toWeil Δ)) N (toWeil Δ) le_rfl
  let π := QuotientTopGroup.mk N
  have hi (x : WeilDiscretization Δ) : i x = (toWeil Δ x : WeilGroup K ⧸ N) :=
    QuotientGroup.map_mk _ _ _ _ x
  refine ⟨.of_comp (g := QuotientGroup.mk) ?_, fun S c ↦ ?_⟩
  · rw [show i ∘ QuotientGroup.mk = QuotientGroup.mk ∘ toWeil Δ from funext hi]
    exact QuotientGroup.mk_surjective.denseRange.comp
      (denseRange_toWeil_of_eq_closure hφ hτ hΔ) QuotientGroup.continuous_mk
  have hη : IsOpen (((ρ'.comp q).comp (π : WeilGroup K →* WeilGroup K ⧸ N)).ker :
      Set (WeilGroup K)) := by
    rw [← MonoidHom.comap_ker]
    exact hq.preimage π.continuous
  -- The group `W_K⁰ / N`, with `N` as the image of a subgroup of wild inertia.
  have h := map_ofWild_comap_wildInertiaToWeil Δ hN
  have : ((N.comap (wildInertiaToWeil K : wildInertiaSubgroup K →* WeilGroup K)).map
      (ofWild Δ)).Normal := h ▸ inferInstance
  let e := QuotientGroup.quotientMulEquivOfEq h
  have he (x : WeilDiscretization Δ) : e x = x := QuotientGroup.quotientMulEquivOfEq_mk h x
  let ψ := finiteWildEquiv (A := S) (η := π) (ρ' := ρ'.comp ((q.comp i).comp e.toMonoidHom))
    hf hp hη hφ (by simpa [π] using hqφ) hτ hΔ hNo (fun x ↦ by simp [he, hi, π])
    (c.comapOfEq e.toMonoidHom
      ((MonoidHom.comp_assoc ..).trans (pointsAction_comp ρ' _ S).symm))
  have hψ (x : WeilDiscretization Δ) : ψ.val (toWeil Δ x) = c x :=
    (finiteWildEquiv_apply_toWeil ..).trans ((c.comapOfEq_apply ..).trans (congrArg c (he x)))
  have hψN (g : WeilGroup K) (hg : g ∈ N) : ψ.val.toCrossedCocycle g = 1 := by
    obtain ⟨w, rfl⟩ := hN hg
    exact (ψ.val.toCrossedCocycle_apply _).trans (ψ.property w hg)
  let c' : CrossedCocycle ((pointsAction ρ' S).comp q) :=
    ψ.val.toCrossedCocycle.descend (fun _ ↦ by simp [pointsAction_comp, π]) hψN
  have hc' (γ : WeilGroup K) : c' γ = ψ.val γ :=
    (ψ.val.toCrossedCocycle.descend_apply _ hψN γ).trans (ψ.val.toCrossedCocycle_apply γ)
  refine ⟨c', QuotientGroup.isOpenQuotientMap_mk.isCondensedFamily_iff.2
    ((congrArg IsCondensedFamily (funext hc')).mpr ψ.val.isCondensedFamily), fun d ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective d
  exact (congrArg c' (hi x)).trans ((hc' _).trans (hψ x))

end Discretization

include hf hp hη hφ hηφ hτ hΔ hP in
/-- **The universal L-parameter that is trivial on `P`.** Let `P` be an open subgroup of wild
inertia that is normal in `W_K⁰` and acts trivially. There are a finitely presented `R`-algebra `B`
and an L-parameter `χ` with values in `G(B)`, trivial on `P`, such that each L-parameter that is
trivial on `P`, with values in `G(A)`, is the image of `χ` under a unique homomorphism `B → A`. The
other hypotheses are those of `TauCeti.LParameter.exists_forall_apply_toWeil_eq`. -/
theorem exists_finitePresentation_forall_existsUnique_map_eq
    (hPρ : ∀ w ∈ P, ρ (η (wildInertiaToWeil K w)) = 1) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (χ : LParameter ρ η B),
      Algebra.FinitePresentation R B ∧ (∀ w ∈ P, χ (wildInertiaToWeil K w) = 1) ∧
        ∀ (A : Type u) [CommRing A] [Algebra R A] (ψ : LParameter ρ η A),
          (∀ w ∈ P, ψ (wildInertiaToWeil K w) = 1) → ∃! g : B →ₐ[R] A, χ.map g = ψ := by
  have := isFinitelyPresented_quotient_of_eq_closure hφ hΔ P hP
  have : Algebra.FiniteType R H := .of_surjective
    (f : GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] H) hf
  have : Algebra.FinitePresentation R H := .of_finiteType.1 this
  -- The counit retracts `H` onto `R`, so `R` is small.
  have : Small.{u} R := small_of_injective (Bialgebra.algebraMap_injective (R := R) H)
  let ρ' : WeilDiscretization Δ ⧸ P.map (ofWild Δ) →* Aut H :=
    QuotientGroup.lift _ (ρ.comp (η.comp (continuousToWeil Δ) : WeilDiscretization Δ →* Q)) <| by
      rintro _ ⟨w, hw, rfl⟩
      simpa using hPρ w hw
  have hρ (x : WeilDiscretization Δ) : ρ' x = ρ (η.comp (continuousToWeil Δ) x) := by simp [ρ']
  let E {A : Type u} [CommRing A] [Algebra R A] :=
    finiteWildEquiv (A := A) hf hp hη hφ hηφ hτ hΔ hP hρ
  obtain ⟨B, ⟨e⟩, hB⟩ : ∃ B : CommAlgCat.{u} R,
      Nonempty ((cocycleFunctor ρ').CorepresentableBy B) ∧ Algebra.FinitePresentation R B :=
    crossedCocycleFunctor.exists_corepresentableBy_and_finitePresentation _ _ _
      (HopfAlgebra.pointsCorepresentableBy H)
  -- The value of the functor of crossed cocycles at `A` is this type of crossed cocycles.
  let eA {A : Type u} [CommRing A] [Algebra R A] :
    (B ⟶ CommAlgCat.of R A) ≃ CrossedCocycle (pointsAction ρ' A) := e.homEquiv
  let c : CrossedCocycle (pointsAction ρ' B) := e.homEquiv (𝟙 B)
  -- The parameter of the universal cocycle `c` maps under `g` to the parameter that `g` classifies.
  have hmap {A : Type u} [CommRing A] [Algebra R A] (g : B →ₐ[R] A) :
      (E c).val.map g = (E (eA (CommAlgCat.ofHom g))).val := by
    -- The cocycle that `g` classifies is the image of the universal cocycle under `g`.
    have h : eA (CommAlgCat.ofHom g) = c.map (AlgHom.mapValue g) (mapValue_pointsAction ρ' g) :=
      -- The functor acts on morphisms by change of coefficients, by definition.
      e.homEquiv_eq (CommAlgCat.ofHom g)
    rw [h, coe_finiteWildEquiv_map]
  refine ⟨B, inferInstance, inferInstance, (E c).val, hB, (E c).property, fun A _ _ ψ hψ ↦ ?_⟩
  -- The parameter `ψ` is classified by the morphism that classifies its cocycle.
  have hd (g : B →ₐ[R] A) :
      (E c).val.map g = ψ ↔ CommAlgCat.ofHom g = eA.symm (E.symm ⟨ψ, hψ⟩) := by
    rw [hmap, Equiv.eq_symm_apply, Equiv.eq_symm_apply, Subtype.ext_iff]
  exact ⟨_, (hd _).2 (CommAlgCat.ofHom_hom _), fun g hg ↦
    congrArg CommAlgCat.Hom.hom ((hd g).1 hg)⟩

end TauCeti.LParameter
