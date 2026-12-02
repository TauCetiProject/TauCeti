/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.ZeroClass
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass

/-!
# The relative Euler class of a section vanishing to order `m`

Let `E → B` be an oriented real plane bundle with model fibre `ℂ`, such as a complex line bundle
with its complex orientation, and let `s` be a continuous section nonzero off a set `Z`. Its
relative Euler class is the pull-back `s^* U ∈ H²(B, B ∖ Z; ℤ)` of the Thom class, whose image in
`H²(B; ℤ)` is the Euler class of `E`
(`TauCeti.VectorBundleOrientation.eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero`). This file
computes it locally, in a linear trivialization `e` reading the orientation of every fibre over a
set `V` as the complex orientation of `ℂ`:

* restricted to `(V, V ∖ Z)`, the relative Euler class of `s` is the zero class
  (`ContinuousMap.zeroClass`) of its fibre coordinate `x ↦ (e (s x)).2`
  (`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomClass_eq_zeroClass_fiberCoord`);
* consequently, if the fibre coordinate of `s` on `V` is `u * g ^ m` for a function `u` vanishing
  nowhere, so that `s` vanishes to order `m` along the zero set of `g`, the restricted relative
  Euler class is `m` times the zero class of `g`
  (`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomClass_eq_nsmul_zeroClass`).

The same computation works without a trivialization along a continuous frame. If a map
`ψ : X → E` reads `ψ x = Φ x (c x)` in a continuous frame `Φ x : ℂ ≃ E_(π (ψ x))` carrying the
complex orientation to the orientation of each fibre, the pull-back of the Thom class along `ψ` is
the zero class of the coordinate `c` (`TauCeti.VectorBundleOrientation.`
`singularCohomologyMap_thomPairMapOfNeZero_thomClass_eq_zeroClass`).
Over a contractible paracompact space such as a disc, every map to a complex line bundle has a
continuous complex frame along it (`TauCeti.exists_continuous_frame_coordinate`), which carries the
complex orientation to the canonical orientation of each fibre.

This is the local form of the identification of a line bundle with the line bundle of the weighted
zero divisor of a section, `E ≃ O(Σ mₐ Cₐ)`, equivalently of the first Chern class of `E` with
the class dual to the weighted divisor `Σ mₐ Cₐ`: near a component `Cₐ` cut out by `g`, the relative
Euler class of `s` is `mₐ` times the zero class of the defining function `g` of `Cₐ`. Identifying
this zero class with the class dual to `Cₐ` is not done here. The relative Euler class only depends
on the section near `Z`
(`TauCeti.VectorBundleOrientation.singularCohomologyMap_interPairMapOfSubset_thomClass`), which is
how such local computations are assembled over the components of the zero set.

The comparison with the zero class rests on the description of the Thom class over an oriented
trivializing set as the pull-back of the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` along the fibre
coordinate (`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairOver_thomClass`), and
the multiplicity on the multiplicity law of the zero class (`ContinuousMap.zeroClass_mul_pow`). The
version in a frame instead reads the pull-back of the Thom class along the frame as a class of the
Thom pair of the product bundle `X × ℂ`, which is determined by its restrictions to the fibres
(`TauCeti.singularCohomology_prodThomPair_ext`), so that it is the generator of
`H²(ℂ, ℂ ∖ {0}; ℤ)` pulled back along the projection to `ℂ`
(`TauCeti.VectorBundleOrientation.singularCohomologyMap_frame_thomClass`).

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer (1982), §6 and §12 (the Euler class of a section and the Poincaré dual of its zero set).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5.
-/

public section

noncomputable section

open Bundle CategoryTheory Module Set

namespace TauCeti

namespace VectorBundleOrientation

variable {B : Type} [TopologicalSpace B] {E : B → Type} [TopologicalSpace (TotalSpace ℂ E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle ℂ E] [VectorBundle ℝ ℂ E] (o : VectorBundleOrientation ℂ E (Fin 2))
  {s : ∀ b, E b} (hs : Continuous fun b ↦ TotalSpace.mk' ℂ b (s b))
  (e : Trivialization ℂ (π ℂ E)) [e.IsLinear ℝ]

/-- **The relative Euler class in a local trivialization is the zero class of the fibre
coordinate.** Let `e` be a linear trivialization of the oriented plane bundle `E` reading the
orientation of every fibre over a set `V` as the complex orientation of `ℂ`, and let `s` be a
continuous section nonzero off `Z`. Restricted to the pair `(V, V ∖ Z)`, the relative Euler class
`s^* U ∈ H²(B, B ∖ Z; ℤ)` is the zero class of the fibre coordinate `x ↦ (e (s x)).2` of `s`. -/
theorem singularCohomologyMap_thomClass_eq_zeroClass_fiberCoord {Z : Set B}
    (hZ : ∀ b ∉ Z, s b ≠ 0) {V : Set B} (hVe : V ⊆ e.baseSet)
    (ho : ∀ b (hb : b ∈ V), e.mapOrientation (Fin 2) (hVe hb) (o b) = Complex.orientation) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (B := (Subtype.val ⁻¹' Z)ᶜ)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) (mapsTo_preimage Subtype.val Zᶜ)) 2
        (TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hZ) 2
          (o.thomClass Complex.finrank_real_complex)) =
      (fiberCoord hs e hVe).zeroClass fun x hx ↦
        (fiberCoord_eq_zero_iff hs e hVe x).not.2 (hZ x.val hx) := by
  have hVZ : ∀ x ∉ (Subtype.val ⁻¹' Z : Set V), s x.val ≠ 0 := fun x hx ↦ hZ x.val hx
  -- Restricted to `V`, the section is the section `s` on `V`, as a map of pairs into `(E, E₀)`.
  rw [← TopPair.singularCohomologyMap_comp_apply,
    ofSubsetMap_comp_thomPairMapOfNeZero_of_comp_eq _ hZ ⟨Subtype.val, continuous_subtypeVal⟩ _
      (f' := ⟨fun x : V ↦ TotalSpace.mk' ℂ x.val (s x.val), hs.comp continuous_subtypeVal⟩) rfl hVZ,
    o.singularCohomologyMap_thomPairMapOfNeZero_thomClass Complex.finrank_real_complex hs e hVe ho
      hVZ, ContinuousMap.zeroClass_def]

/-- **The relative Euler class of a section vanishing to order `m`.** Let `e` be a linear
trivialization of the oriented plane bundle `E` reading the orientation of every fibre over a set
`V` as the complex orientation of `ℂ`, and let `s` be a continuous section nonzero off `Z`. If on
`V` the fibre coordinate of `s` is `u * g ^ m`, for continuous functions `u` vanishing nowhere and
`g` nonzero off `Z`, then the relative Euler class `s^* U ∈ H²(B, B ∖ Z; ℤ)`, restricted to the pair
`(V, V ∖ Z)`, is `m` times the zero class of `g`. -/
theorem singularCohomologyMap_thomClass_eq_nsmul_zeroClass {Z : Set B}
    (hZ : ∀ b ∉ Z, s b ≠ 0) {V : Set B} (hVe : V ⊆ e.baseSet)
    (ho : ∀ b (hb : b ∈ V), e.mapOrientation (Fin 2) (hVe hb) (o b) = Complex.orientation)
    (u g : C(V, ℂ)) (hu : ∀ x, u x ≠ 0) (hgZ : ∀ x ∉ (Subtype.val ⁻¹' Z : Set V), g x ≠ 0)
    (m : ℕ) (hsug : ∀ x : V, (e (TotalSpace.mk' ℂ x.val (s x.val))).2 = u x * g x ^ m) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (B := (Subtype.val ⁻¹' Z)ᶜ)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) (mapsTo_preimage Subtype.val Zᶜ)) 2
        (TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hZ) 2
          (o.thomClass Complex.finrank_real_complex)) =
      m • g.zeroClass hgZ := by
  have hfib : fiberCoord hs e hVe = u * g ^ m := ContinuousMap.ext fun x ↦ by simp [hsug]
  rw [o.singularCohomologyMap_thomClass_eq_zeroClass_fiberCoord hs e hZ hVe ho]
  simp_rw [hfib]
  exact ContinuousMap.zeroClass_mul_pow u g hu hgZ m

/-- **The Thom class read in a continuous frame.** Let `Φ x : ℂ ≃ E_(g x)` be a continuous frame of
the oriented plane bundle `E` along a map `g : X → B`, carrying the complex orientation of `ℂ` to
the orientation of every fibre. The frame is a map of pairs
`(X × ℂ, X × (ℂ ∖ {0})) ⟶ (E, E₀)`, `(x, w) ↦ Φ x w`, and it pulls the Thom class back to the
generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation, pulled back along the
projection to `ℂ`. -/
theorem singularCohomologyMap_frame_thomClass {X : Type} [TopologicalSpace X] (g : X → B)
    (Φ : ∀ x, ℂ ≃L[ℝ] E (g x))
    (hΦ : Continuous fun q : X × ℂ ↦ TotalSpace.mk' ℂ (g q.1) (Φ q.1 q.2))
    (hoΦ : ∀ x, Complex.orientation.map (Fin 2) (Φ x).toLinearEquiv = o (g x)) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of (X × ℂ)) (B := {p | p.2 ≠ 0}) (TopCat.ofHom ⟨_, hΦ⟩)
          fun q hq ↦ mem_zeroSectionCompl.2 ((Φ q.1).map_ne_zero_iff.2 hq) :
          prodThomPair X ℂ ⟶ thomPair ℂ E) 2
        (o.thomClass Complex.finrank_real_complex) =
      TopPair.singularCohomologyMap (prodThomPairSnd X ℂ) 2
        (Complex.orientation.localCohomologyClass Complex.finrank_real_complex) := by
  set Ψ : prodThomPair X ℂ ⟶ thomPair ℂ E := TopPair.ofSubsetMap (TopCat.ofHom ⟨_, hΦ⟩)
    fun q hq ↦ mem_zeroSectionCompl.2 ((Φ q.1).map_ne_zero_iff.2 hq)
  -- Classes of the Thom pair in the top degree are determined on the fibres; the degree
  -- `finrank ℝ ℂ` of that statement is `2` only propositionally.
  have key {d : ℕ} (hd : finrank ℝ ℂ = d)
      {u v : (prodThomPair X ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) d}
      (h : ∀ x, TopPair.singularCohomologyMap (prodThomPairFiberMap ℂ x) d u =
        TopPair.singularCohomologyMap (prodThomPairFiberMap ℂ x) d v) : u = v := by
    subst hd
    exact singularCohomology_prodThomPair_ext h
  refine key Complex.finrank_real_complex fun x ↦ ?_
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := ℂ) (E := E) (g x)
  set eb := (trivializationAt ℂ E (g x)).continuousLinearEquivAt ℝ (g x) hb
  -- On the fibre over `x`, the frame is the linear isomorphism `Φ x` onto the fibre over `g x`:
  -- both composites send `w` to `(x, w)`, then to `Φ x w` in the fibre over `g x`. The maps of
  -- pairs involved do not expose their bodies, so each step cites its evaluation lemma.
  have hfib : prodThomPairFiberMap ℂ x ≫ Ψ =
      (Φ x).complZeroPairIso.hom ≫ fiberThomPairMap ℂ E (g x) :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun w ↦
      ((congrArg (TopPair.Hom.fst Ψ) (prodThomPairFiberMap_fst_apply ℂ x w)).trans
        (TopPair.ofSubsetMap_fst_apply (X := TopCat.of (X × ℂ)) _ _ (x, w))).trans
      ((congrArg (TopPair.Hom.fst (fiberThomPairMap ℂ E (g x)))
          ((Φ x).complZeroPairIso_hom_fst_apply w)).trans
        (fiberThomPairMap_fst_apply ℂ E (g x) _)).symm)
  have hmap : (trivializationAt ℂ E (g x)).mapOrientation (Fin 2) hb (o (g x)) =
      Complex.orientation.map (Fin 2) ((Φ x).trans eb).toLinearEquiv := by
    rw [Trivialization.mapOrientation_apply, ← hoΦ x]
    exact (Orientation.map_trans _ _ _).symm
  rw [← TopPair.singularCohomologyMap_comp_apply, hfib, TopPair.singularCohomologyMap_comp_apply,
    o.singularCohomologyMap_fiberThomPairMap_thomClass _ _ hb, hmap,
    ← TopPair.singularCohomologyMap_comp_apply, ← Iso.trans_hom,
    ← ContinuousLinearEquiv.complZeroPairIso_trans,
    Orientation.singularCohomologyMap_localCohomologyClass,
    ← TopPair.singularCohomologyMap_comp_apply, prodThomPairFiberMap_comp_prodThomPairSnd,
    TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply]

/-- **The relative Euler class of a map read in a continuous frame is the zero class of its
coordinate.** Let `ψ : X → E` be a continuous map to the total space of the oriented plane bundle
`E`, nonzero off a set `S`, and let `Φ x : ℂ ≃ E_(π (ψ x))` be a continuous frame of `E` along
`ψ`, carrying the complex orientation of `ℂ` to the orientation of every fibre, in which
`ψ x = Φ x (c x)`. Then the pull-back `ψ^* U ∈ H²(X, X ∖ S; ℤ)` of the Thom class along `ψ`, as a
map of pairs `(X, X ∖ S) ⟶ (E, E₀)`, is the zero class of the coordinate `c`. No trivialization of
`E` over the image of `ψ` is needed. -/
theorem singularCohomologyMap_thomPairMapOfNeZero_thomClass_eq_zeroClass {X : Type}
    [TopologicalSpace X] (ψ : C(X, TotalSpace ℂ E)) {S : Set X} (hS : ∀ x ∉ S, (ψ x).snd ≠ 0)
    (Φ : ∀ x, ℂ ≃L[ℝ] E (ψ x).proj)
    (hΦ : Continuous fun q : X × ℂ ↦ TotalSpace.mk' ℂ (ψ q.1).proj (Φ q.1 q.2))
    (hoΦ : ∀ x, Complex.orientation.map (Fin 2) (Φ x).toLinearEquiv = o (ψ x).proj)
    (c : C(X, ℂ)) (hc : ∀ x, Φ x (c x) = (ψ x).snd) (hcS : ∀ x ∉ S, c x ≠ 0) :
    TopPair.singularCohomologyMap (thomPairMapOfNeZero ψ hS) 2
        (o.thomClass Complex.finrank_real_complex) =
      c.zeroClass hcS := by
  -- `ψ` factors as `J : x ↦ (x, c x)` followed by the frame `(x, w) ↦ Φ x w`, and `J` followed by
  -- the projection to `ℂ` is `c`.
  let J : TopPair.ofSubset (Sᶜ : Set (TopCat.of X)) ⟶ prodThomPair X ℂ :=
    TopPair.ofSubsetMap (TopCat.ofHom ⟨fun x ↦ (x, c x), by fun_prop⟩) fun x hx ↦ hcS x hx
  -- On the ambient spaces, `J` followed by the frame is `x ↦ Φ x (c x)`, which is `ψ` by `hc`, and
  -- `J` followed by the projection is `x ↦ (x, c x).2 = c x`.
  have hJΨ : J ≫ TopPair.ofSubsetMap (TopCat.ofHom ⟨_, hΦ⟩)
      (fun q hq ↦ mem_zeroSectionCompl.2 ((Φ q.1).map_ne_zero_iff.2 hq)) =
      thomPairMapOfNeZero ψ hS :=
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g'' := TopCat.ofHom ψ) _ _
      (fun x hx ↦ mem_zeroSectionCompl.2 (hS x hx)) (TopCat.ext fun x ↦
        (congrArg (TotalSpace.mk' ℂ (ψ x).proj) (hc x)).trans (TotalSpace.eta _))).trans
      (TopPair.hom_ext_of_fst _ ((TopPair.ofSubsetMap_fst _ _).trans
        (thomPairMapOfNeZero_fst ψ hS).symm))
  have hJ : J ≫ prodThomPairSnd X ℂ = TopPair.ofSubsetMap (TopCat.ofHom c)
      (c.mapsTo_compl_compl_zero hcS) :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ (prodThomPairSnd_fst_apply ℂ _).trans
      ((congrArg Prod.snd (TopPair.ofSubsetMap_fst_apply (X := TopCat.of X) _ _ x)).trans
        (TopPair.ofSubsetMap_fst_apply (X := TopCat.of X) _ _ x).symm))
  rw [← hJΨ, TopPair.singularCohomologyMap_comp_apply,
    o.singularCohomologyMap_frame_thomClass (fun x ↦ (ψ x).proj) Φ hΦ hoΦ,
    ← TopPair.singularCohomologyMap_comp_apply, hJ, ContinuousMap.zeroClass_def]

end VectorBundleOrientation

end TauCeti
