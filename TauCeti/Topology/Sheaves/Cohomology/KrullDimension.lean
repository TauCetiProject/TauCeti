/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Spectral.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.Topology.Sheaves.Cohomology.DirectImage
import TauCeti.Topology.Sheaves.Cohomology.Restriction
import TauCeti.Topology.Sheaves.OpenCoversSplit
import TauCeti.Topology.Sheaves.Stalks
import TauCeti.Topology.Sheaves.Stalks.Pullback
import TauCeti.Topology.Spectral.ProConstructible

/-!
# The cohomological dimension of a spectral space

The cohomology of an abelian sheaf on a spectral space vanishes in degrees above the Krull
dimension (Scheiderer). For noetherian spaces this is Grothendieck's vanishing theorem.

Let `ν` be the continuous bijection to `X` from `X` with its constructible topology, and embed a
sheaf `F` in `ν_* ν⁻¹ F`. This sheaf is acyclic, because the constructible topology is profinite.
The quotient `Q` of `ν_* ν⁻¹ F` by `F` has zero stalk at each point `x` such that the stalks of `F`
at all proper generalizations of `x` are zero. So the points with nonzero stalk have larger
codimension for `Q` than for `F`, and dimension shifting gives the bound.

## Main results

* `TauCeti.Topology.subsingleton_H_of_topologicalKrullDim_le`: if `X` is a spectral space with
  `topologicalKrullDim X ≤ d`, then `Hⁱ(X, F) = 0` for all abelian sheaves `F` and all `i > d`.

## References

* C. Scheiderer, *Quasi-augmented simplicial spaces, with an application to cohomological
  dimension*, J. Pure Appl. Algebra 81 (1992), 293–311, Theorem 4.1 and Proposition 4.7.
* The Stacks Project, Proposition 20.22.4 (tag 0A3G).
* S. Kelly, S. Saito, G. Tamme, *On pro-cdh descent on derived schemes*, arXiv:2407.04378v3,
  Lemma 6.6.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Topology TopCat.Presheaf

universe w u

namespace TauCeti.Topology

noncomputable section

variable {X : TopCat.{u}} [SpectralSpace X]

/-- The identity map to a spectral space from the same set with the constructible topology. -/
private def ofConstructible (X : TopCat.{u}) [SpectralSpace X] :
    TopCat.of (WithConstructibleTopology X) ⟶ X :=
  TopCat.ofHom ⟨WithTopology.ofTopology, continuous_ofTopology_withConstructibleTopology X⟩

/-- The sheaf `ν_* ν⁻¹ F`, whose sections over `U` are the sections over `U` of the inverse image
of `F` for the constructible topology. -/
private abbrev constructibleHull (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    TopCat.Sheaf AddCommGrpCat.{u} X :=
  (TopCat.Sheaf.pushforward _ (ofConstructible X)).obj
    ((TopCat.Sheaf.pullback _ (ofConstructible X)).obj F)

/-- The unit `F ⟶ ν_* ν⁻¹ F`. -/
private abbrev toConstructibleHull (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    F ⟶ constructibleHull F :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction _ (ofConstructible X)).unit.app F

/-- A sheaf on a profinite space has no positive cohomology on clopen subsets. -/
private lemma subsingleton_H'_succ_of_isClosed {Z : TopCat.{u}} [CompactSpace Z] [T2Space Z]
    [TotallyDisconnectedSpace Z] (F : TopCat.Sheaf AddCommGrpCat.{u} Z) {U : Opens Z}
    (hU : IsClosed (U : Set Z)) (n : ℕ) : Subsingleton (Sheaf.H'.{u} F (n + 1) U) := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  have h := (OpenCoversSplit.of_zeroDimensionalSpace (TopCat.of U)).subsingleton_H_succ
    (U.sheafRestrict.obj F) n
  exact (U.cohomologyPresheafObjIsoSheafRestrictH F
    (n + 1)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton

/-- The sheaf `ν_* ν⁻¹ F` is acyclic. -/
private lemma subsingleton_H_constructibleHull (F : TopCat.Sheaf AddCommGrpCat.{u} X) (n : ℕ) :
    Subsingleton (Sheaf.H.{u} (constructibleHull F) (n + 1)) := by
  rw [Sheaf.subsingleton_H_iff_subsingleton_H' _ _ isTerminalTop]
  refine subsingleton_H'_succ_pushforward (ofConstructible X)
    (B := {V : Opens X | IsCompact (V : Set X)}) ?_ _ (fun V hV ↦ ?_) ?_ n
  · exact PrespectralSpace.isBasis_opens X
  · exact subsingleton_H'_succ_of_isClosed _
      (hV.isClopen_preimage_ofTopology_of_isOpen V.isOpen).isClosed
  · exact subsingleton_H'_succ_of_isClosed _ isClosed_univ

/-- The unit `F ⟶ ν_* ν⁻¹ F` is a monomorphism, as `ν` is surjective. -/
private instance mono_toConstructibleHull (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    Mono (toConstructibleHull F) := by
  have (x : X) : Mono ((stalkFunctor AddCommGrpCat.{u} x).map (toConstructibleHull F).hom) := by
    have h := TopCat.Sheaf.stalkFunctor_map_unit_comp_stalkPushforward AddCommGrpCat.{u}
      (ofConstructible X) F (WithTopology.toTopology _ x)
    have : Mono (TopCat.Sheaf.stalkPullbackIso AddCommGrpCat.{u} (ofConstructible X) F
        (WithTopology.toTopology _ x)).hom := IsIso.mono_of_iso _
    exact @mono_of_mono _ _ _ _ _ _ _ (h.symm ▸ this)
  exact mono_of_stalk_mono _

/-- Two sections of `ν_* P` near `x` with the same germs at all generalizations of `x`, for the
constructible topology, have the same germ at `x`. -/
private lemma germ_pushforward_ofConstructible_eq
    (P : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of (WithConstructibleTopology X)))
    {W : Opens X} {x : X} {hx : x ∈ W}
    (s₁ s₂ : ToType (P.presheaf.obj (op ((Opens.map (ofConstructible X)).obj W))))
    (h : ∀ (z : WithConstructibleTopology X) (hz : z ∈ (Opens.map (ofConstructible X)).obj W),
      WithTopology.ofTopology z ⤳ x → P.presheaf.germ _ z hz s₁ = P.presheaf.germ _ z hz s₂) :
    ((TopCat.Sheaf.pushforward _ (ofConstructible X)).obj P).presheaf.germ W x hx s₁ =
      ((TopCat.Sheaf.pushforward _ (ofConstructible X)).obj P).presheaf.germ W x hx s₂ := by
  -- the points where the germs of `s₁` and `s₂` differ form a pro-constructible subset, so its
  -- closure consists of specializations and does not contain `x`
  let K : Set X := {y | ∃ hy : WithTopology.toTopology _ y ∈ (Opens.map (ofConstructible X)).obj W,
    P.presheaf.germ _ _ hy s₁ = P.presheaf.germ _ _ hy s₂}ᶜ
  have hK : IsProConstructible K :=
    isProConstructible_iff_isClosed.2 <| WithConstructibleTopology.isClosed_iff.1 <|
      (isOpen_setOf_germ_eq P.presheaf s₁ s₂).isClosed_compl
  have hxK : x ∉ closure K := by
    rw [hK.closure_eq_setOfPred_specializes]
    rintro ⟨y, hyK, hyx⟩
    exact hyK ⟨hyx.mem_open W.isOpen hx, h _ _ hyx⟩
  let N : Opens X := W ⊓ ⟨(closure K)ᶜ, isClosed_closure.isOpen_compl⟩
  let i := (Opens.map (ofConstructible X)).map (homOfLE (inf_le_left : N ≤ W))
  have hN : P.presheaf.map i.op s₁ = P.presheaf.map i.op s₂ := by
    refine TopCat.Presheaf.section_ext P _ _ _ fun z hz ↦ ?_
    obtain ⟨hzW, hz'⟩ := not_not.1 fun h ↦ hz.2 (subset_closure (s := K) h)
    exact (germ_res_apply P.presheaf i z hz s₁).trans
      (hz'.trans (germ_res_apply P.presheaf i z hz s₂).symm)
  let Q := ((TopCat.Sheaf.pushforward _ (ofConstructible X)).obj P).presheaf
  exact (germ_res_apply Q (homOfLE (inf_le_left : N ≤ W)) x ⟨hx, hxK⟩ s₁).symm.trans
    ((congrArg (Q.germ N x ⟨hx, hxK⟩) hN).trans
      (germ_res_apply Q (homOfLE (inf_le_left : N ≤ W)) x ⟨hx, hxK⟩ s₂))

/-- If the stalks of `F` at the proper generalizations of `x` are zero, then `F ⟶ ν_* ν⁻¹ F` is
onto on the stalks at `x`. -/
private lemma epi_stalk_toConstructibleHull (F : TopCat.Sheaf AddCommGrpCat.{u} X) (x : X)
    (hF : ∀ y : X, y ⤳ x → y ≠ x → IsZero (F.presheaf.stalk y)) :
    Epi ((stalkFunctor AddCommGrpCat.{u} x).map (toConstructibleHull F).hom) := by
  let P := (TopCat.Sheaf.pullback AddCommGrpCat.{u} (ofConstructible X)).obj F
  let e (z : WithConstructibleTopology X) :=
    TopCat.Sheaf.stalkPullbackIso AddCommGrpCat.{u} (ofConstructible X) F z
  let x' : WithConstructibleTopology X := WithTopology.toTopology _ x
  rw [AddCommGrpCat.epi_iff_surjective]
  intro a
  obtain ⟨U, hxU, s, rfl⟩ := (constructibleHull F).presheaf.exists_germ_eq a
  obtain ⟨V, hxV, t, ht⟩ := F.presheaf.exists_germ_eq
    ((e x').inv (P.presheaf.germ ((Opens.map (ofConstructible X)).obj U) x' hxU s))
  -- compare `s` with the image `s₂` of `t` on a common neighbourhood of `x`
  let W : Opens X := U ⊓ V
  let s₁ : ToType ((constructibleHull F).presheaf.obj (op W)) :=
    (constructibleHull F).presheaf.map (homOfLE inf_le_left).op s
  let s₂ : ToType ((constructibleHull F).presheaf.obj (op W)) :=
    (toConstructibleHull F).hom.app (op W) (F.presheaf.map (homOfLE inf_le_right).op t)
  let W' := (Opens.map (ofConstructible X)).obj W
  have hgerm (z : WithConstructibleTopology X) (hz : z ∈ W')
      (hzx : WithTopology.ofTopology z ⤳ x) :
      P.presheaf.germ W' z hz s₁ = P.presheaf.germ W' z hz s₂ := by
    by_cases h : z = x'
    · subst h
      calc P.presheaf.germ W' x' hz s₁
          = P.presheaf.germ ((Opens.map (ofConstructible X)).obj U) x' hxU s :=
            germ_res_apply P.presheaf
              ((Opens.map (ofConstructible X)).map (homOfLE (inf_le_left : W ≤ U))) x' hz s
        _ = (e x').hom (F.presheaf.germ V x hxV t) :=
            ((congrArg (ConcreteCategory.hom (e x').hom) ht).trans
              (Iso.inv_hom_id_apply (e x') _)).symm
        _ = (e x').hom (F.presheaf.germ W x hz
              (F.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op t)) :=
            congrArg (ConcreteCategory.hom (e x').hom)
              (germ_res_apply F.presheaf (homOfLE (inf_le_right : W ≤ V)) x hz t).symm
        _ = P.presheaf.germ W' x' hz s₂ :=
            (TopCat.Sheaf.pullbackPushforwardAdjunction_unit_app_hom_app_germ_apply
              AddCommGrpCat.{u} (ofConstructible X) F W x' hz _).symm
    · have h0 := (hF _ hzx fun h' ↦ h (congrArg (WithTopology.toTopology _) h')).of_iso (e z).symm
      have := AddCommGrpCat.subsingleton_of_isZero h0
      exact Subsingleton.elim _ _
  have hW : (constructibleHull F).presheaf.germ W x ⟨hxU, hxV⟩ s₂ =
      (constructibleHull F).presheaf.germ W x ⟨hxU, hxV⟩ s₁ :=
    (germ_pushforward_ofConstructible_eq P s₁ s₂ hgerm).symm
  exact ⟨F.presheaf.germ W x ⟨hxU, hxV⟩ (F.presheaf.map (homOfLE inf_le_right).op t),
    (stalkFunctor_map_germ_apply W x ⟨hxU, hxV⟩ (toConstructibleHull F).hom _).trans
      (hW.trans (germ_res_apply _ (homOfLE (inf_le_left : W ≤ U)) x ⟨hxU, hxV⟩ s))⟩

/-- If the stalks of `F` at the proper generalizations of `x` are zero, then the quotient of
`ν_* ν⁻¹ F` by `F` has zero stalk at `x`. -/
private lemma isZero_stalk_cokernel_toConstructibleHull (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (x : X) (hF : ∀ y : X, y ⤳ x → y ≠ x → IsZero (F.presheaf.stalk y)) :
    IsZero ((cokernel (toConstructibleHull F)).presheaf.stalk x) := by
  let Φ := TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ stalkFunctor AddCommGrpCat.{u} x
  have : PreservesFiniteColimits Φ :=
    inferInstanceAs (PreservesFiniteColimits (TopCat.Sheaf.forget _ X ⋙ stalkFunctor _ x))
  have h₁ : Epi (Φ.map (toConstructibleHull F)) := epi_stalk_toConstructibleHull F x hF
  have : Φ.PreservesEpimorphisms := preservesEpimorphisms_of_preservesColimitsOfShape Φ
  have h₂ : Epi (Φ.map (cokernel.π (toConstructibleHull F))) := Φ.map_epi _
  have h₃ : Φ.map (cokernel.π (toConstructibleHull F)) = 0 := by
    rw [← cancel_epi (Φ.map (toConstructibleHull F)), ← Φ.map_comp, cokernel.condition,
      Φ.map_zero, comp_zero]
  have h₄ : IsZero (Φ.obj (cokernel (toConstructibleHull F))) := IsZero.of_epi_eq_zero _ h₃
  exact h₄

/-- The closure of a point, as an irreducible closed subset. -/
private abbrev pointClosure (x : X) : IrreducibleCloseds X :=
  ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩

/-- A proper generalization has a strictly larger closure. -/
private lemma pointClosure_lt {x y : X} (h : y ⤳ x) (hne : y ≠ x) :
    pointClosure x < pointClosure y :=
  lt_of_le_not_ge h.closure_subset fun h' ↦
    hne (h.antisymm (specializes_iff_closure_subset.2 h')).eq

/-- The dimension shift: the number `k` bounds the cohomological dimension of `F` when each point
with nonzero stalk has codimension at least `d + 1 - k`. -/
private lemma subsingleton_H_of_le_coheight {d : ℕ} (hd : topologicalKrullDim X ≤ d) (k : ℕ) :
    ∀ F : TopCat.Sheaf AddCommGrpCat.{u} X,
      (∀ x : X, ¬ IsZero (F.presheaf.stalk x) →
        ((d + 1 : ℕ) : ℕ∞) ≤ Order.coheight (pointClosure x) + k) →
      ∀ i, k ≤ i → Subsingleton (Sheaf.H.{u} F i) := by
  induction k with
  | zero =>
    intro F hF i _
    have hzero : IsZero F := (TopCat.Sheaf.isZero_iff_forall_isZero_stalk F).2 fun x ↦ by
      by_contra hx
      have h₁ : Order.coheight (pointClosure x) ≤ (d : ℕ∞) :=
        WithBot.coe_le_coe.1 ((Order.coheight_le_krullDim _).trans hd)
      have h₂ := (hF x hx).trans (add_le_add_left h₁ _)
      norm_cast at h₂
      omega
    exact subsingleton_ext_of_isZero_right _ hzero _
  | succ k ih =>
    intro F hF i hi
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hi)
    refine Sheaf.H.subsingleton_X₁ (cokernelSequence_shortExact
      (toConstructibleHull F)) i (i + 1) rfl (ih _ (fun x hx ↦ ?_) i (by omega))
      (subsingleton_H_constructibleHull F i)
    obtain ⟨y, hyx, hne, hy⟩ : ∃ y : X, y ⤳ x ∧ y ≠ x ∧ ¬ IsZero (F.presheaf.stalk y) := by
      by_contra! h
      exact hx (isZero_stalk_cokernel_toConstructibleHull F x h)
    have hlt : pointClosure x < pointClosure y := pointClosure_lt hyx hne
    calc ((d + 1 : ℕ) : ℕ∞) ≤ _ := hF y hy
      _ = (Order.coheight (pointClosure y) + 1) + k := by
        push_cast; ring
      _ ≤ _ := by gcongr; exact Order.coheight_add_one_le hlt

/-- **Scheiderer's theorem.** The cohomology of an abelian sheaf on a spectral space `X` with
`topologicalKrullDim X ≤ d` vanishes in all degrees `i > d`. -/
theorem subsingleton_H_of_topologicalKrullDim_le
    [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {d : ℕ}
    (hd : topologicalKrullDim X ≤ d) (F : TopCat.Sheaf AddCommGrpCat.{u} X) {i : ℕ}
    (hi : d < i) : Subsingleton (Sheaf.H.{w} F i) :=
  have := subsingleton_H_of_le_coheight hd (d + 1) F (fun _ _ ↦ le_add_self) i hi
  Abelian.Ext.chgUniv.{u}.subsingleton

end

end TauCeti.Topology
