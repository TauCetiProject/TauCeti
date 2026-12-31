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
compact, that `φ` is a continuous open homomorphism with kernel `N`, that `G` and `M` are
unimodular, and that the modulus of conjugation on `N` takes values in the powers of `q`, where
`q = r²` for a unit `r` of `A`. Unimodularity is only needed for the elements of `P` and for their
images in `M`; for unimodular `G` the formula for the pairing is simpler. The statement for two
characters `δ`, `δ'` of `P` whose product is the relative modulus `δ_P / δ_G` needs no
unimodularity.

The isomorphism comes from a `G`-invariant pairing of `i_P^G(σ^∨)` with `i_P^G(σ)`. For functions
`ψ` and `f` fixed by a small compact open subgroup `K` it is the sum of `ψ(g)(f(g))` over
representatives `g` of `P \ G / K`, weighted by the volumes `μ_G(g K g⁻¹) / μ_P(P ∩ g K g⁻¹)`. If
`G` is unimodular, `μ_G(g K g⁻¹) = μ_G(K)`.

## Main definitions

* `TauCeti.SmoothRep.smoothDualTwistedParabolicIndIso`: the smooth dual of parabolic induction
  twisted by `δ` is parabolic induction of the smooth dual twisted by `δ'`.
* `TauCeti.SmoothRep.smoothDualNormalizedParabolicIndIso`: the isomorphism
  `i_P^G(σ)^∨ ≅ i_P^G(σ^∨)`.
* `TauCeti.SmoothRep.twistedParabolicIndCompSmoothDualIso`,
  `TauCeti.SmoothRep.normalizedParabolicIndCompSmoothDualIso`: the same as isomorphisms of functors.

## Main results

* `TauCeti.SmoothRep.smoothDualNormalizedParabolicIndIso_inv_hom_hom_apply_val`: the pairing.
* `TauCeti.SmoothRep.smoothDualNormalizedParabolicIndIso_inv_hom_hom_apply_val_of_unimodular`: its
  simpler form for unimodular `G`.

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

variable [SeparatelyContinuousMul M] {φ : P →ₜ* M} (hφ : IsOpenMap φ) {δ δ' : P →* Aˣ}
  (hδ : IsSmoothCharacter δ) (hδ' : IsSmoothCharacter δ')
  (h : δ * δ' = relativeModulus A hU₀ hA hP)

/-- Twisting by `δ⁻¹` and then by `δ_P / δ_G` is twisting by `δ'`. -/
private noncomputable def twistInvCompTwistRelativeModulusIso :
    twist.{max u v w} δ⁻¹ hδ.inv ⋙
        twist (relativeModulus A hU₀ hA hP) (isSmoothCharacter_relativeModulus hU₀ hA hP) ≅
      twist δ' hδ' :=
  twistCompTwistIso (isSmoothCharacter_relativeModulus hU₀ hA hP) hδ.inv ≪≫
    twistCongr (MonoidHom.ext fun p ↦ by simp [← h, mul_comm (δ p)])

/-- The two representations of `P` that are induced to `G` in the duality theorem: the twist by
`δ_P / δ_G` of the smooth dual of `δ ⊗ W`, and `δ' ⊗ W^∨`. -/
private noncomputable def twistSmoothDualIso (W : SmoothRep.{max u v w} A M) :
    (twist (relativeModulus A hU₀ hA hP) (isSmoothCharacter_relativeModulus hU₀ hA hP)).obj
        (smoothDualObj.{max v w} ((twist δ hδ).obj ((resFunctor A φ).obj W))) ≅
      (twist δ' hδ').obj ((resFunctor A φ).obj (smoothDualObj.{max v w} W)) :=
  (twist _ _).mapIso (smoothDualTwistIso.{max v w} hδ ((resFunctor A φ).obj W)) ≪≫
    (twistInvCompTwistRelativeModulusIso.{w} hU₀ hA hP hδ hδ' h).app _ ≪≫
    (twist δ' hδ').mapIso (smoothDualResIso.{max v w} hφ W)

/-- The isomorphism `twistInvCompTwistRelativeModulusIso` is the identity on vectors. -/
private theorem twistInvCompTwistRelativeModulusIso_hom_app_hom_hom_apply
    (V : SmoothRep.{max u v w} A P) (v : V.obj) :
    ((twistInvCompTwistRelativeModulusIso.{w} hU₀ hA hP hδ hδ' h).hom.app V).hom.hom v = v := by
  rw [twistInvCompTwistRelativeModulusIso, Iso.trans_hom, NatTrans.comp_app, comp_hom_hom_apply,
    twistCongr_hom_app_hom_hom_apply, twistCompTwistIso_hom_app_hom_hom_apply]

/-- The three factors of `twistSmoothDualIso`. -/
private theorem twistSmoothDualIso_hom (W : SmoothRep.{max u v w} A M) :
    (twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h W).hom =
      (twist _ _).map (smoothDualTwistIso.{max v w} hδ ((resFunctor A φ).obj W)).hom ≫
        (twistInvCompTwistRelativeModulusIso.{w} hU₀ hA hP hδ hδ' h).hom.app _ ≫
          (twist δ' hδ').map (smoothDualResIso.{max v w} hφ W).hom := by
  rw [twistSmoothDualIso, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom,
    Iso.app_hom]

private theorem twistSmoothDualIso_hom_apply_val (W : SmoothRep.{max u v w} A M)
    (l : ((twist (relativeModulus A hU₀ hA hP) (isSmoothCharacter_relativeModulus hU₀ hA hP)).obj
        (smoothDualObj.{max v w} ((twist δ hδ).obj ((resFunctor A φ).obj W)))).obj) :
    ((twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h W).hom.hom.hom l).val = l.val := by
  rw [twistSmoothDualIso_hom, comp_hom_hom_apply, comp_hom_hom_apply]
  -- None of the three factors changes the underlying linear form.
  rw [twist_map_hom_hom_apply, smoothDualResIso_hom_hom_hom_apply_val.{max v w},
    twistInvCompTwistRelativeModulusIso_hom_app_hom_hom_apply, twist_map_hom_hom_apply,
    smoothDualTwistIso_hom_hom_hom_apply_val.{max v w}]

private theorem twistSmoothDualIso_inv_apply_val (W : SmoothRep.{max u v w} A M)
    (l : ((twist δ' hδ').obj ((resFunctor A φ).obj (smoothDualObj.{max v w} W))).obj) :
    ((twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h W).inv.hom.hom l).val = l.val := by
  rw [← twistSmoothDualIso_hom_apply_val.{w} hU₀ hA hP hφ hδ hδ' h W, ← comp_hom_hom_apply,
    Iso.inv_hom_id, ObjectProperty.FullSubcategory.id_hom, Rep.hom_id, IntertwiningMap.id_apply]

private theorem twistSmoothDualIso_hom_naturality {V W : SmoothRep.{max u v w} A M} (t : V ⟶ W) :
    (twist (relativeModulus A hU₀ hA hP) (isSmoothCharacter_relativeModulus hU₀ hA hP)).map
        (smoothDualObjMap.{max v w} ((twist δ hδ).map ((resFunctor A φ).map t))) ≫
          (twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h V).hom =
      (twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h W).hom ≫
        (twist δ' hδ').map ((resFunctor A φ).map (smoothDualObjMap.{max v w} t)) := by
  -- Each of the three factors of `twistSmoothDualIso` is natural.
  have h₁ := (twist (relativeModulus A hU₀ hA hP) (isSmoothCharacter_relativeModulus hU₀ hA hP)
    ).map_commSq ⟨smoothDualObjMap_twist_comp_smoothDualTwistIso_hom.{max v w} hδ
      ((resFunctor A φ).map t)⟩
  have h₂ := CommSq.mk <|
    (twistInvCompTwistRelativeModulusIso.{w} hU₀ hA hP hδ hδ' h).hom.naturality
      (smoothDualObjMap.{max v w} ((resFunctor A φ).map t))
  have h₃ := (twist δ' hδ').map_commSq
    ⟨smoothDualObjMap_resFunctor_comp_smoothDualResIso_hom.{max v w} hφ t⟩
  rw [twistSmoothDualIso_hom, twistSmoothDualIso_hom]
  exact (h₁.vert_comp (h₂.vert_comp h₃)).w

variable [CompactSpace (G ⧸ P)]

/-- **The smooth dual of twisted parabolic induction.** Let `δ` and `δ'` be smooth characters of `P`
whose product is the relative modulus `δ_P / δ_G`. The smooth dual of `Ind_P^G(δ ⊗ W)` is
`Ind_P^G(δ' ⊗ W^∨)`. -/
noncomputable def smoothDualTwistedParabolicIndIso (W : SmoothRep.{max u v w} A M) :
    smoothDualObj.{max v w} ((twistedParabolicInd.{u, v, v', max u w} A P φ hδ).obj W) ≅
      (twistedParabolicInd.{u, v, v', max u w} A P φ hδ').obj (smoothDualObj.{max v w} W) :=
  smoothDualIndIso.{w} hU₀ hA hP ((twist δ hδ).obj ((resFunctor A φ).obj W)) ≪≫
    (indFunctor.{u, v, max u w} A P).mapIso (twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h W)

/-- The isomorphism `smoothDualTwistedParabolicIndIso` is `smoothDualIndIso` followed by the
induction of `twistSmoothDualIso`. -/
private theorem smoothDualTwistedParabolicIndIso_hom (W : SmoothRep.{max u v w} A M) :
    (smoothDualTwistedParabolicIndIso.{w} hU₀ hA hP hφ hδ hδ' h W).hom =
      (smoothDualIndIso.{w} hU₀ hA hP ((twist δ hδ).obj ((resFunctor A φ).obj W))).hom ≫
        (indFunctor.{u, v, max u w} A P).map
          (twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h W).hom := by
  rw [smoothDualTwistedParabolicIndIso, Iso.trans_hom, Functor.mapIso_hom]

/-- The inverse of `smoothDualTwistedParabolicIndIso` is the induction of the inverse of
`twistSmoothDualIso` followed by the inverse of `smoothDualIndIso`. -/
private theorem smoothDualTwistedParabolicIndIso_inv (W : SmoothRep.{max u v w} A M) :
    (smoothDualTwistedParabolicIndIso.{w} hU₀ hA hP hφ hδ hδ' h W).inv =
      (indFunctor.{u, v, max u w} A P).map
          (twistSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h W).inv ≫
        (smoothDualIndIso.{w} hU₀ hA hP ((twist δ hδ).obj ((resFunctor A φ).obj W))).inv := by
  rw [smoothDualTwistedParabolicIndIso, Iso.trans_inv, Functor.mapIso_inv]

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
  rw [smoothDualTwistedParabolicIndIso_hom, comp_hom_hom_apply,
    indFunctor_map_hom_hom_apply_val_val.{u, v, max u w}, twistSmoothDualIso_hom_apply_val]

/-- **The pairing of `Ind_P^G(δ' ⊗ W^∨)` with `Ind_P^G(δ ⊗ W)`.** Let `K` be a compact open subgroup
of invertible pro-order that fixes `ψ` and `f`, let `c q` represent the double coset
`q ∈ P \ G / K`, and let `P_q = P ∩ c q K (c q)⁻¹`. The linear form attached to `ψ` takes at `f` the
value `∑_q μ_G(c q K (c q)⁻¹) μ_P(P_q)⁻¹ ψ(c q)(f(c q))`, for the Haar measures of `G` and `P`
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
  -- The two functions have the same linear forms as values.
  have h₁' (g : G) : (ψ'.val.val g).val = (ψ.val.val g).val := by
    rw [h₁, twistSmoothDualIso_inv_apply_val]
  have h₂ := smoothDualIndIso_inv_hom_hom_apply_val.{w} hU₀ hA hP
    ((twist δ hδ).obj ((resFunctor A φ).obj W)) hK hKA hc ψ'
    (fun k hk g ↦ by rw [h₁, h₁, hψ k hk g]) f hf
  rw [smoothDualTwistedParabolicIndIso_inv, comp_hom_hom_apply, h₂]
  -- Not a rewrite, because `h₂` sees `f` in `indFunctor` of a twist and the goal sees it in the
  -- composite functor `twistedParabolicInd`. These are the same by `Functor.comp_obj`.
  exact finsum_congr fun q ↦ congrArg _ (LinearMap.congr_fun (h₁' (c q)) _)

/-- **The isomorphism `Ind_P^G(δ ⊗ W)^∨ ≅ Ind_P^G(δ' ⊗ W^∨)` is natural in `W`.** -/
@[reassoc]
theorem smoothDualObjMap_twistedParabolicInd_comp_smoothDualTwistedParabolicIndIso_hom
    {V W : SmoothRep.{max u v w} A M} (t : V ⟶ W) :
    smoothDualObjMap.{max v w} ((twistedParabolicInd.{u, v, v', max u w} A P φ hδ).map t) ≫
        (smoothDualTwistedParabolicIndIso.{w} hU₀ hA hP hφ hδ hδ' h V).hom =
      (smoothDualTwistedParabolicIndIso.{w} hU₀ hA hP hφ hδ hδ' h W).hom ≫
        (twistedParabolicInd.{u, v, v', max u w} A P φ hδ').map (smoothDualObjMap.{max v w} t) := by
  rw [smoothDualTwistedParabolicIndIso_hom, smoothDualTwistedParabolicIndIso_hom]
  exact ((CommSq.mk (smoothDualObjMap_indFunctor_comp_smoothDualIndIso_hom.{w} hU₀ hA hP
    ((twist δ hδ).map ((resFunctor A φ).map t)))).vert_comp <|
      Functor.map_commSq _ ⟨twistSmoothDualIso_hom_naturality.{w} hU₀ hA hP hφ hδ hδ' h t⟩).w

/-- **The smooth dual commutes with twisted parabolic induction**, up to the change of the twist:
the isomorphisms `Ind_P^G(δ ⊗ W)^∨ ≅ Ind_P^G(δ' ⊗ W^∨)` as an isomorphism of contravariant
functors. -/
noncomputable def twistedParabolicIndCompSmoothDualIso :
    twistedParabolicInd.{u, v, v', max u w} A P φ hδ ⋙ smoothDualFunctor.{max v w} A G ≅
      smoothDualFunctor.{max v w} A M ⋙ (twistedParabolicInd.{u, v, v', max u w} A P φ hδ').op :=
  compSmoothDualFunctorIso.{max v w}
    (smoothDualTwistedParabolicIndIso.{w} hU₀ hA hP hφ hδ hδ' h)
    (smoothDualObjMap_twistedParabolicInd_comp_smoothDualTwistedParabolicIndIso_hom.{w} hU₀ hA hP
      hφ hδ hδ' h)

/-- The components of `twistedParabolicIndCompSmoothDualIso` are the inverses of
`smoothDualTwistedParabolicIndIso`. -/
@[simp]
theorem twistedParabolicIndCompSmoothDualIso_hom_app (W : SmoothRep.{max u v w} A M) :
    (twistedParabolicIndCompSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h).hom.app W =
      (smoothDualTwistedParabolicIndIso.{w} hU₀ hA hP hφ hδ hδ' h W).inv.op :=
  compSmoothDualFunctorIso_hom_app.{max v w} _ _ W

/-- The components of the inverse of `twistedParabolicIndCompSmoothDualIso` are given by
`smoothDualTwistedParabolicIndIso`. -/
@[simp]
theorem twistedParabolicIndCompSmoothDualIso_inv_app (W : SmoothRep.{max u v w} A M) :
    (twistedParabolicIndCompSmoothDualIso.{w} hU₀ hA hP hφ hδ hδ' h).inv.app W =
      (smoothDualTwistedParabolicIndIso.{w} hU₀ hA hP hφ hδ hδ' h W).hom.op :=
  compSmoothDualFunctorIso_inv_app.{max v w} _ _ W

end Twisted

section Normalized

variable [NonarchimedeanGroup M] [WeaklyLocallyCompactSpace M]
  {N : Subgroup G} [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]
  (hGP : ∀ p : P, rightTranslationCharacter A hU₀ hA p = 1) (hNP : N ≤ P) {φ : P →ₜ* M}
  (hM : ∀ p : P, ContinuousAut.modulus M (ContinuousAut.conj (φ p)) = 1)
  (hφ : IsOpenMap φ) (hN : ∀ p : P, (p : G) ∈ N ↔ φ p = 1)
  (hPN : P ≤ Subgroup.normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
  (hmod : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hPN p) = (q : ℚ≥0) ^ k)
  {r : Aˣ} (hr : (r : A) ^ 2 = q)

variable [CompactSpace (G ⧸ P)]

/-- **Normalized parabolic induction commutes with the smooth dual**: `i_P^G(W)^∨ ≅ i_P^G(W^∨)`.
Here `P` is a closed subgroup of `G` with `G ⧸ P` compact, with a continuous open homomorphism
`φ : P → M` with kernel `N`, and `r² = q`. The character of right translation of `G` is trivial on
`P`, and conjugation by `φ p` has modulus `1` on `M` for all `p ∈ P`; both hold if `G` and `M` are
unimodular. -/
noncomputable def smoothDualNormalizedParabolicIndIso (W : SmoothRep.{max u v w} A M) :
    smoothDualObj.{max v w}
        ((normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r).obj W) ≅
      (normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r).obj
        (smoothDualObj.{max v w} W) :=
  smoothDualTwistedParabolicIndIso.{w} hU₀ hA hP hφ _ _
    ((sq _).symm.trans <| sq_modulusChar_eq_relativeModulus hU₀ hA hP hGP hNP hM (φ := (φ : P →* M))
      φ.continuous hφ hN hPN hq hmod hr) W

/-- **The function attached to a linear form.** The isomorphism
`smoothDualNormalizedParabolicIndIso` attaches to a smooth linear form on `i_P^G(W)` the same
function on `G`, with values in the linear forms on `W`, as `smoothDualIndIso` does for the
representation `δ_P^{1/2} ⊗ W` of `P`. Its values are computed by
`smoothDualIndIso_hom_hom_hom_apply_val_val_val`. -/
theorem smoothDualNormalizedParabolicIndIso_hom_hom_hom_apply_val_val_val
    (W : SmoothRep.{max u v w} A M)
    (l : (smoothDualObj.{max v w}
      ((normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r).obj W)).obj) (g : G) :
    (((smoothDualNormalizedParabolicIndIso.{w} hU₀ hA hP hGP hNP hM hφ hN hPN hq hmod hr
        W).hom.hom.hom l).val.val g).val =
      (((smoothDualIndIso.{w} hU₀ hA hP ((twist (N.modulusChar hPN hq hmod r)
        (Subgroup.isSmoothCharacter_modulusChar hPN hq hmod r)).obj
          ((resFunctor A φ).obj W))).hom.hom.hom l).val.val g).val := by
  rw [smoothDualNormalizedParabolicIndIso,
    smoothDualTwistedParabolicIndIso_hom_hom_hom_apply_val_val_val]

/-- **The pairing of `i_P^G(W^∨)` with `i_P^G(W)`.** Let `K` be a compact open subgroup of
invertible pro-order that fixes `ψ` and `f`, let `c q` represent the double coset
`q ∈ P \ G / K`, and let `P_q = P ∩ c q K (c q)⁻¹`. The linear form attached to `ψ` takes at `f` the
value `∑_q μ_G(c q K (c q)⁻¹) μ_P(P_q)⁻¹ ψ(c q)(f(c q))`, for the Haar measures of `G` and `P`
normalised on `U₀` and `U₀ ∩ P`. -/
theorem smoothDualNormalizedParabolicIndIso_inv_hom_hom_apply_val (W : SmoothRep.{max u v w} A M)
    {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    (hKA : HasUnitProOrder A K) {c : DoubleCoset.Quotient (P : Set G) (K : Subgroup G) → G}
    (hc : ∀ q, DoubleCoset.mk P (K : Subgroup G) (c q) = q)
    (ψ : ((normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r).obj
      (smoothDualObj.{max v w} W)).obj)
    (hψ : ∀ k ∈ K, ∀ g, ψ.val.val (g * k) = ψ.val.val g)
    (f : ((normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r).obj W).obj)
    (hf : ∀ k ∈ K, ∀ g, f.val.val (g * k) = f.val.val g) :
    ((smoothDualNormalizedParabolicIndIso.{w} hU₀ hA hP hGP hNP hM hφ hN hPN hq hmod hr
        W).inv.hom.hom ψ).val f =
      ∑ᶠ q, normalized A U₀ hU₀ hA (K.toCompactOpens hK) *
        ((rightTranslationCharacter A hU₀ hA (c q))⁻¹ : Aˣ) *
          Ring.inverse (normalized A (U₀.comap P.subtype continuous_subtypeVal)
            (OpenSubgroup.isCompact_comap_subtype hU₀ hP) (hA.comap_subtype hU₀ P)
            (CompactOpens.subgroupInvTransporter hP (c q • K.toCompactOpens hK) (c q))) *
              (ψ.val.val (c q)).val (f.val.val (c q)) := by
  rw [smoothDualNormalizedParabolicIndIso,
    smoothDualTwistedParabolicIndIso_inv_hom_hom_apply_val.{w} hU₀ hA hP hφ _ _ _ W hK
      hKA hc ψ hψ f hf]

/-- **The pairing of `i_P^G(W^∨)` with `i_P^G(W)` for unimodular `G`.** In the notation of
`smoothDualNormalizedParabolicIndIso_inv_hom_hom_apply_val`, the linear form attached to `ψ` takes
at `f` the value `∑_q μ_G(K) μ_P(P_q)⁻¹ ψ(c q)(f(c q))`. -/
theorem smoothDualNormalizedParabolicIndIso_inv_hom_hom_apply_val_of_unimodular
    (hG : rightTranslationCharacter A hU₀ hA = 1) (W : SmoothRep.{max u v w} A M)
    {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    (hKA : HasUnitProOrder A K) {c : DoubleCoset.Quotient (P : Set G) (K : Subgroup G) → G}
    (hc : ∀ q, DoubleCoset.mk P (K : Subgroup G) (c q) = q)
    (ψ : ((normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r).obj
      (smoothDualObj.{max v w} W)).obj)
    (hψ : ∀ k ∈ K, ∀ g, ψ.val.val (g * k) = ψ.val.val g)
    (f : ((normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r).obj W).obj)
    (hf : ∀ k ∈ K, ∀ g, f.val.val (g * k) = f.val.val g) :
    ((smoothDualNormalizedParabolicIndIso.{w} hU₀ hA hP (fun p ↦ by rw [hG, one_apply]) hNP hM hφ hN
        hPN hq hmod hr W).inv.hom.hom ψ).val f =
      ∑ᶠ q, normalized A U₀ hU₀ hA (K.toCompactOpens hK) *
        Ring.inverse (normalized A (U₀.comap P.subtype continuous_subtypeVal)
          (OpenSubgroup.isCompact_comap_subtype hU₀ hP) (hA.comap_subtype hU₀ P)
          (CompactOpens.subgroupInvTransporter hP (c q • K.toCompactOpens hK) (c q))) *
            (ψ.val.val (c q)).val (f.val.val (c q)) := by
  rw [smoothDualNormalizedParabolicIndIso_inv_hom_hom_apply_val.{w} hU₀ hA hP _ hNP hM hφ hN hPN hq
    hmod hr W hK hKA hc ψ hψ f hf]
  refine finsum_congr fun q ↦ ?_
  rw [hG, one_apply, inv_one, Units.val_one, mul_one]

/-- **The isomorphism `i_P^G(W)^∨ ≅ i_P^G(W^∨)` is natural in `W`.** -/
@[reassoc]
theorem smoothDualObjMap_normalizedParabolicInd_comp_smoothDualNormalizedParabolicIndIso_hom
    {V W : SmoothRep.{max u v w} A M} (t : V ⟶ W) :
    smoothDualObjMap.{max v w}
        ((normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r).map t) ≫
        (smoothDualNormalizedParabolicIndIso.{w} hU₀ hA hP hGP hNP hM hφ hN hPN hq hmod hr V).hom =
      (smoothDualNormalizedParabolicIndIso.{w} hU₀ hA hP hGP hNP hM hφ hN hPN hq hmod hr W).hom ≫
        (normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r).map
          (smoothDualObjMap.{max v w} t) := by
  rw [smoothDualNormalizedParabolicIndIso, smoothDualNormalizedParabolicIndIso,
    smoothDualObjMap_twistedParabolicInd_comp_smoothDualTwistedParabolicIndIso_hom]

/-- **Normalized parabolic induction commutes with the smooth dual**: the isomorphisms
`i_P^G(W)^∨ ≅ i_P^G(W^∨)` as an isomorphism of contravariant functors of `W`. -/
noncomputable def normalizedParabolicIndCompSmoothDualIso :
    normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r ⋙ smoothDualFunctor.{max v w} A G ≅
      smoothDualFunctor.{max v w} A M ⋙
        (normalizedParabolicInd.{u, v, v', max u w} A φ hPN hq hmod r).op :=
  compSmoothDualFunctorIso.{max v w}
    (smoothDualNormalizedParabolicIndIso.{w} hU₀ hA hP hGP hNP hM hφ hN hPN hq hmod hr)
    (smoothDualObjMap_normalizedParabolicInd_comp_smoothDualNormalizedParabolicIndIso_hom.{w} hU₀ hA
      hP hGP hNP hM hφ hN hPN hq hmod hr)

/-- The components of `normalizedParabolicIndCompSmoothDualIso` are the inverses of
`smoothDualNormalizedParabolicIndIso`. -/
@[simp]
theorem normalizedParabolicIndCompSmoothDualIso_hom_app (W : SmoothRep.{max u v w} A M) :
    (normalizedParabolicIndCompSmoothDualIso.{w} hU₀ hA hP hGP hNP hM hφ hN hPN hq hmod
        hr).hom.app W =
      (smoothDualNormalizedParabolicIndIso.{w} hU₀ hA hP hGP hNP hM hφ hN hPN hq hmod hr
        W).inv.op :=
  compSmoothDualFunctorIso_hom_app.{max v w} _ _ W

/-- The components of the inverse of `normalizedParabolicIndCompSmoothDualIso` are given by
`smoothDualNormalizedParabolicIndIso`. -/
@[simp]
theorem normalizedParabolicIndCompSmoothDualIso_inv_app (W : SmoothRep.{max u v w} A M) :
    (normalizedParabolicIndCompSmoothDualIso.{w} hU₀ hA hP hGP hNP hM hφ hN hPN hq hmod
        hr).inv.app W =
      (smoothDualNormalizedParabolicIndIso.{w} hU₀ hA hP hGP hNP hM hφ hN hPN hq hmod hr
        W).hom.op :=
  compSmoothDualFunctorIso_inv_app.{max v w} _ _ W

end Normalized

end TauCeti.SmoothRep
