/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Dual.Induction.Basic
public import TauCeti.RepresentationTheory.Smooth.Dual.Res
public import TauCeti.RepresentationTheory.Smooth.Dual.Twist
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized

/-!
# The smooth dual of a parabolically induced representation

Let `P` be a parabolic subgroup of a reductive group `G` over a nonarchimedean local field, with
unipotent radical `N` and Levi quotient `φ : P → M`. This file proves that normalized parabolic
induction commutes with the smooth dual: there is an isomorphism

`i_P^G(σ)^∨ ≅ i_P^G(σ^∨)`,

natural in the smooth representation `σ` of `M`. The normalization by `δ_P^{1/2}` is what makes the
statement symmetric, because the smooth dual of `Ind_P^G(δ ⊗ σ)` is `Ind_P^G(δ_P δ⁻¹ ⊗ σ^∨)`.

No algebraic group is needed. The hypotheses are that `G` is locally profinite with a compact open
subgroup of pro-order invertible in the coefficient ring `A`, that `P` is closed with `G ⧸ P`
compact, that `φ` is an open quotient map with kernel `N`, that `G` and `M` are unimodular, and that
the modulus of conjugation on `N` takes values in the powers of `q`, where `q = r²` for a unit `r`
of `A`. The statement for two characters `δ`, `δ'` of `P` whose product is the relative modulus
`δ_P / δ_G` needs no unimodularity.

The isomorphism comes from a `G`-invariant pairing of `i_P^G(σ^∨)` with `i_P^G(σ)`. For functions
`ψ` and `f` fixed by a small compact open subgroup `K` it is the sum of `ψ(g)(f(g))` over
representatives `g` of `P \ G / K`, weighted by the volumes `μ_G(K) / μ_P(P ∩ g K g⁻¹)`.

## Main definitions

* `TauCeti.SmoothRep.smoothDualTwistedParabolicIndIso`: the smooth dual of parabolic induction
  twisted by `δ` is parabolic induction of the smooth dual twisted by `δ'`.
* `TauCeti.SmoothRep.smoothDualNormalizedParabolicIndIso`: the isomorphism
  `i_P^G(σ)^∨ ≅ i_P^G(σ^∨)`.
* `TauCeti.SmoothRep.twistedParabolicIndCompSmoothDualIso`,
  `TauCeti.SmoothRep.normalizedParabolicIndCompSmoothDualIso`: the same as isomorphisms of functors.

## Main results

* `TauCeti.SmoothRep.smoothDualNormalizedParabolicIndIso_inv_hom_hom_apply_val`: the pairing.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorem 2.4.2 and Proposition 3.1.2.
* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §3.5.
-/

public section

open CategoryTheory Representation TauCeti.HaarMeasureWithValues TopologicalSpace Topology
open scoped Pointwise

namespace TauCeti.SmoothRep

universe w u v v'

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [TotallyDisconnectedSpace G] {P : Subgroup G}
  {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (hA : HasUnitProOrder A U₀)
  (hP : IsClosed (P : Set G)) {M : Type v'} [Group M] [TopologicalSpace M]

section Twisted

variable [SeparatelyContinuousMul M] {φ : P →ₜ* M} (hφ : IsQuotientMap φ) {δ δ' : P →* Aˣ}
  (hδ : IsSmoothCharacter δ) (hδ' : IsSmoothCharacter δ')
  (h : δ * δ' = relativeModulus A hU₀ hA hP)

/-- The two representations of `P` that are induced to `G` in the duality theorem: the twist by
`δ_P / δ_G` of the smooth dual of `δ ⊗ W`, and `δ' ⊗ W^∨`. -/
private noncomputable def twistSmoothDualIso (W : SmoothRep.{max u v w} A M) :
    (twist (relativeModulus A hU₀ hA hP) (isSmoothCharacter_relativeModulus hU₀ hA hP)).obj
        (smoothDualObj.{max v w} ((twist δ hδ).obj ((resFunctor A φ).obj W))) ≅
      (twist δ' hδ').obj ((resFunctor A φ).obj (smoothDualObj.{max v w} W)) :=
  (twist _ _).mapIso (smoothDualTwistIso.{max v w} hδ ((resFunctor A φ).obj W)) ≪≫
    (twistCompTwistIso (isSmoothCharacter_relativeModulus hU₀ hA hP) hδ.inv ≪≫
      twistCongr (MonoidHom.ext fun p ↦ by simp [← h, mul_comm (δ p)])).app _ ≪≫
    (twist δ' hδ').mapIso (smoothDualResIso.{max v w} hφ W)

private theorem twistSmoothDualIso_hom_apply_val (W : SmoothRep.{max u v w} A M)
    (l : ((twist (relativeModulus A hU₀ hA hP) (isSmoothCharacter_relativeModulus hU₀ hA hP)).obj
        (smoothDualObj.{max v w} ((twist δ hδ).obj ((resFunctor A φ).obj W)))).obj) :
    ((twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h W).hom.hom.hom l).val = l.val := by
  have h₁ := twist_map_hom_hom_apply (relativeModulus A hU₀ hA hP)
    (isSmoothCharacter_relativeModulus hU₀ hA hP)
    (smoothDualTwistIso.{max v w} hδ ((resFunctor A φ).obj W)).hom l
  have h₂ := smoothDualTwistIso_hom_hom_hom_apply_val.{max v w} hδ ((resFunctor A φ).obj W) l
  -- The remaining factors do not change linear forms either, and two of them are identities.
  exact ((congrArg Subtype.val (twist_map_hom_hom_apply δ' hδ' (smoothDualResIso.{max v w} hφ W).hom
    _)).trans (smoothDualResIso_hom_hom_hom_apply_val.{max v w} hφ W _)).trans
      ((congrArg Subtype.val h₁).trans h₂)

private theorem twistSmoothDualIso_inv_apply_val (W : SmoothRep.{max u v w} A M)
    (l : ((twist δ' hδ').obj ((resFunctor A φ).obj (smoothDualObj.{max v w} W))).obj) :
    ((twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h W).inv.hom.hom l).val = l.val :=
  (twistSmoothDualIso_hom_apply_val.{w} hU₀ hA hP hφ hδ hδ' h W _).symm.trans <|
    congrArg (fun x ↦ (x.hom.hom l).val) (twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h W).inv_hom_id

private theorem twistSmoothDualIso_hom_naturality {V W : SmoothRep.{max u v w} A M} (t : V ⟶ W) :
    (twist (relativeModulus A hU₀ hA hP) (isSmoothCharacter_relativeModulus hU₀ hA hP)).map
        (smoothDualObjMap.{max v w} ((twist δ hδ).map ((resFunctor A φ).map t))) ≫
          (twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h V).hom =
      (twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h W).hom ≫
        (twist δ' hδ').map ((resFunctor A φ).map (smoothDualObjMap.{max v w} t)) :=
  hom_ext_apply fun l ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
    let T := twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h
    let t' := (twist δ hδ).map ((resFunctor A φ).map t)
    -- Both sides are the linear form `l ∘ t`.
    have h₁ := twistSmoothDualIso_hom_apply_val.{w} hU₀ hA hP hφ hδ hδ' h V
      (((twist (relativeModulus A hU₀ hA hP) (isSmoothCharacter_relativeModulus hU₀ hA hP)).map
        (smoothDualObjMap.{max v w} t')).hom.hom l)
    have h₂ := twist_map_hom_hom_apply (relativeModulus A hU₀ hA hP)
      (isSmoothCharacter_relativeModulus hU₀ hA hP) (smoothDualObjMap.{max v w} t') l
    have h₃ := smoothDualObjMap_hom_hom_apply_val_apply.{max v w} t' l x
    have h₄ := twist_map_hom_hom_apply δ hδ ((resFunctor A φ).map t) x
    have h₅ := twist_map_hom_hom_apply δ' hδ' ((resFunctor A φ).map (smoothDualObjMap.{max v w} t))
      ((T W).hom.hom.hom l)
    have h₆ := smoothDualObjMap_hom_hom_apply_val_apply.{max v w} t ((T W).hom.hom.hom l) x
    have h₇ := twistSmoothDualIso_hom_apply_val.{w} hU₀ hA hP hφ hδ hδ' h W l
    exact ((LinearMap.congr_fun (h₁.trans (congrArg Subtype.val h₂)) x).trans
      (h₃.trans (congrArg l.val h₄))).trans
        ((LinearMap.congr_fun (congrArg Subtype.val h₅) x).trans
          (h₆.trans (LinearMap.congr_fun h₇ _))).symm

variable [CompactSpace (G ⧸ P)]

/-- **The smooth dual of twisted parabolic induction.** Let `δ` and `δ'` be smooth characters of `P`
whose product is the relative modulus `δ_P / δ_G`. The smooth dual of `Ind_P^G(δ ⊗ W)` is
`Ind_P^G(δ' ⊗ W^∨)`. -/
noncomputable def smoothDualTwistedParabolicIndIso (W : SmoothRep.{max u v w} A M) :
    smoothDualObj.{max v w} ((twistedParabolicInd.{u, v, v', max u w} A P φ hδ).obj W) ≅
      (twistedParabolicInd.{u, v, v', max u w} A P φ hδ').obj (smoothDualObj.{max v w} W) :=
  smoothDualIndIso.{w} hU₀ hA hP ((twist δ hδ).obj ((resFunctor A φ).obj W)) ≪≫
    (indFunctor.{u, v, max u w} A P).mapIso (twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h W)

/-- **The function attached to a linear form.** The isomorphism `smoothDualTwistedParabolicIndIso`
attaches to a smooth linear form on `Ind_P^G(δ ⊗ W)` the same function on `G`, with values in the
linear forms on `W`, as `smoothDualIndIso` does. Its values are computed by
`smoothDualIndIso_hom_hom_hom_apply_val_val_val`. -/
theorem smoothDualTwistedParabolicIndIso_hom_hom_hom_apply_val_val_val
    (W : SmoothRep.{max u v w} A M)
    (l : (smoothDualObj.{max v w} ((twistedParabolicInd.{u, v, v', max u w} A P φ hδ).obj W)).obj)
    (g : G) :
    (((smoothDualTwistedParabolicIndIso.{w} hU₀ hA hP hφ hδ hδ' h W).hom.hom.hom l).val.val g).val =
      (((smoothDualIndIso.{w} hU₀ hA hP
        ((twist δ hδ).obj ((resFunctor A φ).obj W))).hom.hom.hom l).val.val g).val := by
  let X := (twist δ hδ).obj ((resFunctor A φ).obj W)
  have h₁ := indFunctor_map_hom_hom_apply_val_val.{u, v, max u w}
    (twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h W).hom
    ((smoothDualIndIso.{w} hU₀ hA hP X).hom.hom.hom l) g
  exact (congrArg Subtype.val h₁).trans
    (twistSmoothDualIso_hom_apply_val.{w} hU₀ hA hP hφ hδ hδ' h W _)

/-- **The pairing of `Ind_P^G(δ' ⊗ W^∨)` with `Ind_P^G(δ ⊗ W)`.** Let `K` be a compact open subgroup
of invertible pro-order that fixes `ψ` and `f`, let `c q` represent the double coset
`q ∈ P \ G / K`, and let `W q = P ∩ c q K (c q)⁻¹`. The linear form attached to `ψ` takes at `f` the
value `∑_q μ_G(c q K (c q)⁻¹) μ_P(W q)⁻¹ ψ(c q)(f(c q))`, for the Haar measures of `G` and `P`
normalised on `U₀` and `U₀ ∩ P`. -/
theorem smoothDualTwistedParabolicIndIso_inv_hom_hom_apply_val (W : SmoothRep.{max u v w} A M)
    {K : OpenSubgroup G} (hK : IsCompact (K : Set G)) (hKA : HasUnitProOrder A K)
    {c : DoubleCoset.Quotient (P : Set G) (K : Subgroup G) → G}
    (hc : ∀ q, DoubleCoset.mk P (K : Subgroup G) (c q) = q)
    (ψ : ((twistedParabolicInd.{u, v, v', max u w} A P φ hδ').obj (smoothDualObj.{max v w} W)).obj)
    (hψ : ∀ k ∈ K, ∀ g, ψ.val.val (g * k) = ψ.val.val g)
    (f : ((twistedParabolicInd.{u, v, v', max u w} A P φ hδ).obj W).obj)
    (hf : ∀ k ∈ K, ∀ g, f.val.val (g * k) = f.val.val g) :
    ((smoothDualTwistedParabolicIndIso.{w} hU₀ hA hP hφ hδ hδ' h W).inv.hom.hom ψ).val f =
      ∑ᶠ q, normalized A U₀ hU₀ hA (K.toCompactOpens hK) *
        ((rightTranslationCharacter A hU₀ hA (c q))⁻¹ : Aˣ) *
          Ring.inverse (normalized A (U₀.comap P.subtype continuous_subtypeVal)
            (OpenSubgroup.isCompact_comap_subtype hU₀ hP) (hA.comap_subtype hU₀ P)
            (CompactOpens.subgroupInvTransporter hP (c q • K.toCompactOpens hK) (c q))) *
              (ψ.val.val (c q)).val (f.val.val (c q)) := by
  let T := twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h W
  let ψ' := ((indFunctor.{u, v, max u w} A P).map T.inv).hom.hom ψ
  have h₁ (g : G) : ψ'.val.val g = T.inv.hom.hom (ψ.val.val g) :=
    indFunctor_map_hom_hom_apply_val_val.{u, v, max u w} T.inv ψ g
  have h₂ := smoothDualIndIso_inv_hom_hom_apply_val.{w} hU₀ hA hP
    ((twist δ hδ).obj ((resFunctor A φ).obj W)) hK hKA hc ψ'
    (fun k hk g ↦ by rw [h₁, h₁, hψ k hk g]) f hf
  refine h₂.trans (finsum_congr fun q ↦ congrArg _ ?_)
  exact LinearMap.congr_fun ((congrArg Subtype.val (h₁ (c q))).trans
    (twistSmoothDualIso_inv_apply_val.{w} hU₀ hA hP hφ hδ hδ' h W _)) _

/-- **The isomorphism `Ind_P^G(δ ⊗ W)^∨ ≅ Ind_P^G(δ' ⊗ W^∨)` is natural in `W`.** -/
@[reassoc]
theorem smoothDualObjMap_twistedParabolicInd_comp_smoothDualTwistedParabolicIndIso_hom
    {V W : SmoothRep.{max u v w} A M} (t : V ⟶ W) :
    smoothDualObjMap.{max v w} ((twistedParabolicInd.{u, v, v', max u w} A P φ hδ).map t) ≫
        (smoothDualTwistedParabolicIndIso.{w} hU₀ hA hP hφ hδ hδ' h V).hom =
      (smoothDualTwistedParabolicIndIso.{w} hU₀ hA hP hφ hδ hδ' h W).hom ≫
        (twistedParabolicInd.{u, v, v', max u w} A P φ hδ').map (smoothDualObjMap.{max v w} t) := by
  have h₁ := smoothDualObjMap_ind_comp_smoothDualIndIso_hom_assoc.{w} hU₀ hA hP
    ((twist δ hδ).map ((resFunctor A φ).map t))
    ((indFunctor.{u, v, max u w} A P).map (twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h V).hom)
  have h₂ := congrArg (indFunctor.{u, v, max u w} A P).map
    (twistSmoothDualIso_hom_naturality.{w} hU₀ hA hP hφ hδ hδ' h t)
  rw [Functor.map_comp, Functor.map_comp] at h₂
  exact h₁.trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

/-- **The smooth dual commutes with twisted parabolic induction**, up to the change of the twist:
the isomorphisms `Ind_P^G(δ ⊗ W)^∨ ≅ Ind_P^G(δ' ⊗ W^∨)` as an isomorphism of contravariant
functors. -/
noncomputable def twistedParabolicIndCompSmoothDualIso :
    twistedParabolicInd.{u, v, v', max u w} A P φ hδ ⋙ smoothDualFunctor.{max v w} A G ≅
      smoothDualFunctor.{max v w} A M ⋙ (twistedParabolicInd.{u, v, v', max u w} A P φ hδ').op :=
  NatIso.ofComponents
    (fun W ↦ (smoothDualTwistedParabolicIndIso.{w} hU₀ hA hP hφ hδ hδ' h W).symm.op) fun t ↦
      Quiver.Hom.unop_inj <| (Iso.inv_comp_eq _).2 <| ((Iso.eq_comp_inv _).2
        (smoothDualObjMap_twistedParabolicInd_comp_smoothDualTwistedParabolicIndIso_hom.{w} hU₀ hA
          hP hφ hδ hδ' h t)).trans (Category.assoc _ _ _)

/-- The components of `twistedParabolicIndCompSmoothDualIso` are the inverses of
`smoothDualTwistedParabolicIndIso`. -/
@[simp]
theorem twistedParabolicIndCompSmoothDualIso_hom_app (W : SmoothRep.{max u v w} A M) :
    (twistedParabolicIndCompSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h).hom.app W =
      (smoothDualTwistedParabolicIndIso.{w} hU₀ hA hP hφ hδ hδ' h W).inv.op :=
  (rfl)

/-- The components of the inverse of `twistedParabolicIndCompSmoothDualIso` are given by
`smoothDualTwistedParabolicIndIso`. -/
@[simp]
theorem twistedParabolicIndCompSmoothDualIso_inv_app (W : SmoothRep.{max u v w} A M) :
    (twistedParabolicIndCompSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h).inv.app W =
      (smoothDualTwistedParabolicIndIso.{w} hU₀ hA hP hφ hδ hδ' h W).hom.op :=
  (rfl)

end Twisted

section Normalized

variable [NonarchimedeanGroup M] [WeaklyLocallyCompactSpace M]
  {N : Subgroup G} [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]
  (hG : rightTranslationCharacter A hU₀ hA = 1)
  (hM : ∀ x : M, ContinuousAut.modulus M (ContinuousAut.conj x) = 1) (hNP : N ≤ P) {φ : P →ₜ* M}
  (hφ : IsOpenQuotientMap φ) (hN : ∀ p : P, (p : G) ∈ N ↔ φ p = 1)
  (hPN : P ≤ Subgroup.normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
  (hmod : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hPN p) = (q : ℚ≥0) ^ k)
  {r : Aˣ} (hr : (r : A) ^ 2 = q)

include hG hM hNP hφ hN hr in
/-- The square of `δ_P^{1/2}` is the relative modulus `δ_P / δ_G`, for unimodular `G` and `M`. -/
private theorem modulusChar_mul_self_eq_relativeModulus :
    N.modulusChar hPN hq hmod r * N.modulusChar hPN hq hmod r = relativeModulus A hU₀ hA hP := by
  rw [relativeModulus_eq_modulusChar hU₀ hA hP hG hM hNP (φ := (φ : P →* M)) hφ hN hPN hq hmod
    (u := r ^ 2) (by rw [Units.val_pow_eq_pow_val, hr]), Subgroup.modulusChar_pow, sq]

variable [CompactSpace (G ⧸ P)]

/-- **Normalized parabolic induction commutes with the smooth dual**: `i_P^G(W)^∨ ≅ i_P^G(W^∨)`.
Here `P` is a closed subgroup of `G` with `G ⧸ P` compact, with an open quotient map `φ : P → M`
with kernel `N`, the groups `G` and `M` are unimodular, and `r² = q`. -/
noncomputable def smoothDualNormalizedParabolicIndIso (W : SmoothRep.{max u v w} A M) :
    smoothDualObj.{max v w}
        ((normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r).obj W) ≅
      (normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r).obj
        (smoothDualObj.{max v w} W) :=
  smoothDualTwistedParabolicIndIso.{w} hU₀ hA hP hφ.isQuotientMap _ _
    (modulusChar_mul_self_eq_relativeModulus hU₀ hA hP hG hM hNP hφ hN hPN hq hmod hr) W

/-- **The function attached to a linear form.** The isomorphism
`smoothDualNormalizedParabolicIndIso` attaches to a smooth linear form on `i_P^G(W)` the same
function on `G`, with values in the linear forms on `W`, as `smoothDualIndIso` does for the
representation `δ_P^{1/2} ⊗ W` of `P`. Its values are computed by
`smoothDualIndIso_hom_hom_hom_apply_val_val_val`. -/
theorem smoothDualNormalizedParabolicIndIso_hom_hom_hom_apply_val_val_val
    (W : SmoothRep.{max u v w} A M)
    (l : (smoothDualObj.{max v w}
      ((normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r).obj W)).obj) (g : G) :
    (((smoothDualNormalizedParabolicIndIso.{w} hU₀ hA hP hG hM hNP hφ hN hPN hq hmod hr
        W).hom.hom.hom l).val.val g).val =
      (((smoothDualIndIso.{w} hU₀ hA hP ((twist (N.modulusChar hPN hq hmod r)
        (Subgroup.isSmoothCharacter_modulusChar hPN hq hmod r)).obj
          ((resFunctor A φ).obj W))).hom.hom.hom l).val.val g).val :=
  smoothDualTwistedParabolicIndIso_hom_hom_hom_apply_val_val_val.{w} hU₀ hA hP hφ.isQuotientMap _ _
    _ W l g

/-- **The pairing of `i_P^G(W^∨)` with `i_P^G(W)`.** Let `K` be a compact open subgroup of
invertible pro-order that fixes `ψ` and `f`, let `c q` represent the double coset `q ∈ P \ G / K`,
and let `W q = P ∩ c q K (c q)⁻¹`. The linear form attached to `ψ` takes at `f` the value
`∑_q μ_G(K) μ_P(W q)⁻¹ ψ(c q)(f(c q))`, for the Haar measures of `G` and `P` normalised on `U₀` and
`U₀ ∩ P`. -/
theorem smoothDualNormalizedParabolicIndIso_inv_hom_hom_apply_val
    (W : SmoothRep.{max u v w} A M) {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    (hKA : HasUnitProOrder A K) {c : DoubleCoset.Quotient (P : Set G) (K : Subgroup G) → G}
    (hc : ∀ q, DoubleCoset.mk P (K : Subgroup G) (c q) = q)
    (ψ : ((normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r).obj
      (smoothDualObj.{max v w} W)).obj)
    (hψ : ∀ k ∈ K, ∀ g, ψ.val.val (g * k) = ψ.val.val g)
    (f : ((normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r).obj W).obj)
    (hf : ∀ k ∈ K, ∀ g, f.val.val (g * k) = f.val.val g) :
    ((smoothDualNormalizedParabolicIndIso.{w} hU₀ hA hP hG hM hNP hφ hN hPN hq hmod hr
        W).inv.hom.hom ψ).val f =
      ∑ᶠ q, normalized A U₀ hU₀ hA (K.toCompactOpens hK) *
        Ring.inverse (normalized A (U₀.comap P.subtype continuous_subtypeVal)
          (OpenSubgroup.isCompact_comap_subtype hU₀ hP) (hA.comap_subtype hU₀ P)
          (CompactOpens.subgroupInvTransporter hP (c q • K.toCompactOpens hK) (c q))) *
            (ψ.val.val (c q)).val (f.val.val (c q)) := by
  refine (smoothDualTwistedParabolicIndIso_inv_hom_hom_apply_val.{w} hU₀ hA hP hφ.isQuotientMap _ _
    _ W hK hKA hc ψ hψ f hf).trans (finsum_congr fun q ↦ ?_)
  rw [hG, one_apply, inv_one, Units.val_one, mul_one]

/-- **Normalized parabolic induction commutes with the smooth dual**: the isomorphisms
`i_P^G(W)^∨ ≅ i_P^G(W^∨)` as an isomorphism of contravariant functors of `W`. -/
noncomputable def normalizedParabolicIndCompSmoothDualIso :
    normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r ⋙ smoothDualFunctor.{max v w} A G ≅
      smoothDualFunctor.{max v w} A M ⋙
        (normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r).op :=
  twistedParabolicIndCompSmoothDualIso.{w} hU₀ hA hP hφ.isQuotientMap _ _
    (modulusChar_mul_self_eq_relativeModulus hU₀ hA hP hG hM hNP hφ hN hPN hq hmod hr)

/-- The components of `normalizedParabolicIndCompSmoothDualIso` are the inverses of
`smoothDualNormalizedParabolicIndIso`. -/
@[simp]
theorem normalizedParabolicIndCompSmoothDualIso_hom_app (W : SmoothRep.{max u v w} A M) :
    (normalizedParabolicIndCompSmoothDualIso.{w} hU₀ hA hP hG hM hNP hφ hN hPN hq hmod hr).hom.app
        W =
      (smoothDualNormalizedParabolicIndIso.{w} hU₀ hA hP hG hM hNP hφ hN hPN hq hmod hr W).inv.op :=
  (rfl)

/-- The components of the inverse of `normalizedParabolicIndCompSmoothDualIso` are given by
`smoothDualNormalizedParabolicIndIso`. -/
@[simp]
theorem normalizedParabolicIndCompSmoothDualIso_inv_app (W : SmoothRep.{max u v w} A M) :
    (normalizedParabolicIndCompSmoothDualIso.{w} hU₀ hA hP hG hM hNP hφ hN hPN hq hmod hr).inv.app
        W =
      (smoothDualNormalizedParabolicIndIso.{w} hU₀ hA hP hG hM hNP hφ hN hPN hq hmod hr W).hom.op :=
  (rfl)

end Normalized

end TauCeti.SmoothRep
