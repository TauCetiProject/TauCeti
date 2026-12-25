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
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.Sheaves.Cohomology.DirectImage
import TauCeti.Topology.Sheaves.Exact
import TauCeti.Topology.Sheaves.OpenCoversSplit
import TauCeti.Topology.Sheaves.Stalks
import TauCeti.Topology.Sheaves.Stalks.Pullback
import TauCeti.Topology.Spectral.ConstructibleTopology
import TauCeti.Topology.Spectral.ProConstructible

/-!
# The cohomological dimension of a spectral space

The cohomology of an abelian sheaf on a spectral space vanishes in degrees above the Krull
dimension (Scheiderer). For noetherian spaces this is Grothendieck's vanishing theorem.

Let `ν` be the continuous bijection to `X` from `X` with its constructible topology
(`TopCat.ofConstructibleTopology`), and embed a sheaf `F` in `ν_* ν⁻¹ F`. This sheaf is acyclic,
because the constructible topology is profinite. The quotient `Q` of `ν_* ν⁻¹ F` by `F` has zero
stalk at each point `x` such that the stalks of `F` at all proper generalizations of `x` are zero.
So the points with nonzero stalk have larger codimension for `Q` than for `F`, and dimension
shifting gives the bound.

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
open scoped AlgebraicGeometry -- the notation `f _* F` for direct images of presheaves

universe w u

namespace TauCeti.Topology

noncomputable section

variable {X : TopCat.{u}} [SpectralSpace X]

/-- The sheaf `ν_* ν⁻¹ F`, whose sections over `U` are the sections over `U` of the inverse image
of `F` for the constructible topology. -/
private abbrev constructibleHull (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    TopCat.Sheaf AddCommGrpCat.{u} X :=
  (TopCat.Sheaf.pushforward _ X.ofConstructibleTopology).obj
    ((TopCat.Sheaf.pullback _ X.ofConstructibleTopology).obj F)

/-- The unit `F ⟶ ν_* ν⁻¹ F`. -/
private abbrev toConstructibleHull (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    F ⟶ constructibleHull F :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction _ X.ofConstructibleTopology).unit.app F

/-- The sheaf `ν_* ν⁻¹ F` is acyclic. -/
private lemma subsingleton_H_constructibleHull (F : TopCat.Sheaf AddCommGrpCat.{u} X) (n : ℕ) :
    Subsingleton (Sheaf.H.{u} (constructibleHull F) (n + 1)) := by
  rw [Sheaf.subsingleton_H_iff_subsingleton_H' _ _ isTerminalTop]
  have hX : OpenCoversSplit (TopCat.of (WithConstructibleTopology X)) := .of_zeroDimensionalSpace _
  refine subsingleton_H'_succ_pushforward X.ofConstructibleTopology
    (B := {V : Opens X | IsCompact (V : Set X)}) ?_ _ n (fun V hV _ _ ↦ ?_) ?_
  · exact PrespectralSpace.isBasis_opens X
  · refine hX.subsingleton_H'_succ_of_isClosed _ ?_ _
    rw [Opens.map_coe, TopCat.coe_ofConstructibleTopology]
    exact (hV.isClopen_preimage_ofTopology_of_isOpen V.isOpen).isClosed
  · exact hX.subsingleton_H'_succ_of_isClosed (U := ⊤) _ isClosed_univ _

private instance mono_toConstructibleHull (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    Mono (toConstructibleHull F) :=
  TopCat.Sheaf.mono_pullbackPushforwardAdjunction_unit_app _ _
    X.ofConstructibleTopology_bijective.surjective F

/-- Two sections of `ν_* P` near `x` with the same germs at all generalizations of `x`, for the
constructible topology, have the same germ at `x`. -/
private lemma germ_pushforward_ofConstructibleTopology_eq
    (P : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of (WithConstructibleTopology X)))
    {W : Opens X} {x : X} {hx : x ∈ W}
    (s₁ s₂ : ToType ((X.ofConstructibleTopology _* P.presheaf).obj (op W)))
    (h : ∀ (z : WithConstructibleTopology X)
      (hz : z ∈ (Opens.map X.ofConstructibleTopology).obj W), X.ofConstructibleTopology z ⤳ x →
        P.presheaf.germ _ z hz s₁ = P.presheaf.germ _ z hz s₂) :
    (X.ofConstructibleTopology _* P.presheaf).germ W x hx s₁ =
      (X.ofConstructibleTopology _* P.presheaf).germ W x hx s₂ := by
  -- the points where the germs of `s₁` and `s₂` differ form a pro-constructible subset, so its
  -- closure consists of specializations and does not contain `x`
  let D : Set (WithConstructibleTopology X) :=
    {z | ∃ hz : z ∈ (Opens.map X.ofConstructibleTopology).obj W,
      P.presheaf.germ _ z hz s₁ = P.presheaf.germ _ z hz s₂}ᶜ
  let K : Set X := X.ofConstructibleTopology '' D
  have hD : IsClosed (WithTopology.ofTopology ⁻¹' K : Set (WithConstructibleTopology X)) := by
    rw [← TopCat.coe_ofConstructibleTopology,
      Set.preimage_image_eq _ X.ofConstructibleTopology_bijective.injective]
    exact (isOpen_setOf_germ_eq P.presheaf s₁ s₂).isClosed_compl
  have hK : IsProConstructible K :=
    isProConstructible_iff_isClosed.2 (WithConstructibleTopology.isClosed_iff.1 hD)
  have hxK : x ∉ closure K := by
    rw [hK.closure_eq_setOfPred_specializes]
    rintro ⟨_, ⟨z, hzD, rfl⟩, hzx⟩
    exact hzD ⟨hzx.mem_open W.isOpen hx, h z _ hzx⟩
  let N : Opens X := W ⊓ ⟨(closure K)ᶜ, isClosed_closure.isOpen_compl⟩
  have hxN : x ∈ N := ⟨hx, hxK⟩
  let i : N ⟶ W := homOfLE inf_le_left
  -- the restriction of `ν_* P` along `i` is the restriction of `P` along the preimage of `i`
  have hN : (X.ofConstructibleTopology _* P.presheaf).map i.op s₁ =
      (X.ofConstructibleTopology _* P.presheaf).map i.op s₂ := by
    rw [pushforward_obj_map]
    refine TopCat.Presheaf.section_ext P _ _ _ fun z hz ↦ ?_
    obtain ⟨hzW, hz'⟩ := not_not.1 fun h ↦ hz.2 (subset_closure (Set.mem_image_of_mem _ h))
    let j := (Opens.map X.ofConstructibleTopology).map i
    exact (germ_res_apply P.presheaf j z hz s₁).trans
      (hz'.trans (germ_res_apply P.presheaf j z hz s₂).symm)
  rw [← germ_res_apply (X.ofConstructibleTopology _* P.presheaf) i x hxN s₁, hN,
    germ_res_apply]

/-- The map `(ν_* P)_(ν x) ⟶ P_x` is a monomorphism if the stalks of `P` at the points `z ≠ x` such
that `ν z` is a generalization of `ν x` are zero. -/
private lemma mono_stalkPushforward_ofConstructibleTopology
    (P : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of (WithConstructibleTopology X)))
    (x : WithConstructibleTopology X)
    (hP : ∀ z : WithConstructibleTopology X,
      X.ofConstructibleTopology z ⤳ X.ofConstructibleTopology x → z ≠ x →
        IsZero (P.presheaf.stalk z)) :
    Mono (P.presheaf.stalkPushforward AddCommGrpCat.{u} X.ofConstructibleTopology x) := by
  rw [AddCommGrpCat.mono_iff_injective]
  intro a b hab
  obtain ⟨U, hxU, s, rfl⟩ := exists_germ_eq _ a
  obtain ⟨W, hWU, hxW, t, rfl⟩ := exists_le_germ_eq _ b hxU
  rw [← germ_res_apply _ (homOfLE hWU) _ hxW s] at hab ⊢
  rw [stalkPushforward_germ_apply, stalkPushforward_germ_apply] at hab
  refine germ_pushforward_ofConstructibleTopology_eq P _ t fun z hz hzx ↦ ?_
  by_cases h : x = z
  · subst h
    exact hab
  · have := AddCommGrpCat.subsingleton_of_isZero (hP z hzx (Ne.symm h))
    exact Subsingleton.elim _ _

/-- If the stalks of `F` at the proper generalizations of `x` are zero, then `F ⟶ ν_* ν⁻¹ F` is
onto on the stalks at `x`. -/
private lemma epi_stalk_toConstructibleHull (F : TopCat.Sheaf AddCommGrpCat.{u} X) (x : X)
    (hF : ∀ y : X, y ⤳ x → y ≠ x → IsZero (F.presheaf.stalk y)) :
    Epi ((stalkFunctor AddCommGrpCat.{u} x).map (toConstructibleHull F).hom) := by
  obtain ⟨x, rfl⟩ := X.ofConstructibleTopology_bijective.surjective x
  -- This is stated for all composites, because the middle object of the composite below, a stalk
  -- of the direct image as a sheaf, is the stalk of the direct image as a presheaf only after
  -- unfolding `TopCat.Sheaf.pushforward`.
  have key {A B C : AddCommGrpCat.{u}} {a : A ⟶ B} {b : B ⟶ C} {c : A ⟶ C} [IsIso c]
      (h : a ≫ b = c) (_ : Mono b) : Epi a := by
    have := epi_of_epi_fac h
    have := isIso_of_mono_of_epi b
    have := IsIso.of_isIso_fac_right h
    infer_instance
  refine key (TopCat.Sheaf.stalkFunctor_map_unit_comp_stalkPushforward AddCommGrpCat.{u}
    X.ofConstructibleTopology F x) (mono_stalkPushforward_ofConstructibleTopology _ x ?_)
  exact fun z hzx hne ↦ (hF _ hzx (X.ofConstructibleTopology_bijective.injective.ne hne)).of_iso
    (TopCat.Sheaf.stalkPullbackIso AddCommGrpCat.{u} X.ofConstructibleTopology F z).symm

attribute [local instance] specializationOrder in
/-- The dimension shift: the number `k` bounds the cohomological dimension of `F` when each point
with nonzero stalk has codimension at least `d + 1 - k`. The codimension is the coheight for the
specialization order. -/
private lemma subsingleton_H_of_le_coheight {d : ℕ} (hd : topologicalKrullDim X ≤ d) (k : ℕ) :
    ∀ F : TopCat.Sheaf AddCommGrpCat.{u} X,
      (∀ x : X, ¬ IsZero (F.presheaf.stalk x) →
        ((d + 1 : ℕ) : ℕ∞) ≤ Order.coheight x + k) →
      ∀ i, k ≤ i → Subsingleton (Sheaf.H.{u} F i) := by
  induction k with
  | zero =>
    intro F hF i _
    have hzero : IsZero F := (TopCat.Sheaf.isZero_iff_forall_isZero_stalk F).2 fun x ↦ by
      by_contra hx
      have h₁ : Order.coheight x ≤ (d : ℕ∞) :=
        WithBot.coe_le_coe.1 ((coheight_le_topologicalKrullDim x).trans hd)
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
      exact hx ((TopCat.Sheaf.isZero_stalk_cokernel_iff_epi _ x).2
        (epi_stalk_toConstructibleHull F x h))
    -- in the specialization order, `x ≤ y` means that `y` specializes to `x`
    have hlt : x < y := lt_of_le_of_ne hyx hne.symm
    calc ((d + 1 : ℕ) : ℕ∞) ≤ _ := hF y hy
      _ = (Order.coheight y + 1) + k := by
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
