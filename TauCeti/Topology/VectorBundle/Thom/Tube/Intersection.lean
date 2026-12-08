/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LocalEvaluation
public import TauCeti.Topology.VectorBundle.Thom.Tube.Basic

/-!
# Evaluating a tubular extension through local evaluations along a map

Let `Φ : E → X` be a tube around `f : B → X`: an open embedding of the total space of a bundle,
restricting to `f` on the zero section, with closed image `f(B)`. A class `u ∈ Hⁿ(E, E₀; V)` of the
Thom pair, such as a Thom class, extends to the class `i_!(u) ∈ Hⁿ(X; V)`
(`TauCeti.tubeExtension`), which vanishes off `f(B)`; capping a homology class `z` with it gives
`f_* i^!(z)` (`TauCeti.singularCap_tubeExtension`), so it is Poincaré dual to the image of the
fundamental class of the core when `i^!` sends `[X]` to `[B]`. This file
computes its evaluation on the image `g_*[N]` of the fundamental class of a compact oriented
`n`-manifold `N` under a map `g : N → X` meeting the core `f(B)` in finitely many points, as a sum
of local evaluations at these points.

* **The sum formula.** If `g⁻¹(f(B))` is finite, then
  `⟨i_!(u), g_*[N]⟩ = ∑_{z ∈ g⁻¹(f(B))} o.localEval V c g z`, where `c ∈ Hⁿ(X, X ∖ f(B); V)` is the
  class corresponding to `u` under the excision isomorphism of the tube
  (`TauCeti.HomologicalOrientation.evalFundamentalClass_tubeExtension_eq_sum_localEval`, from
  `TauCeti.HomologicalOrientation.evalFundamentalClass_singularCohomologyπ_eq_sum_localEval`).
* **The local terms in the tube.** Near a point `z` of `g⁻¹(f(B))` with an open neighbourhood `U`
  that `g` maps into the tube and into `f(B)` only at `z`, the map `g` lifts through `Φ` to a map
  `h : U → E`. It takes no value on the zero section except at `z`
  (`TauCeti.snd_ne_zero_of_tube_apply_eq`), and the local term at `z` is the Kronecker pairing of
  the pull-back `h^* u` along `h : (U, U ∖ {z}) ⟶ (E, E₀)` with the local orientation of `N` at `z`
  (`TauCeti.HomologicalOrientation.localEval_tubeCohomologyIso_inv`). For `u` the Thom class of an
  oriented normal bundle this pairing is what one takes as the local intersection number of `g`
  with `f` at `z`; this file proves no comparison with other local intersection numbers of the
  library, such as `TauCeti.HomologicalOrientation.localIndex`.

For a closed oriented four-manifold `X`, a closed oriented surface `B` with its normal bundle and
its Thom class, and a closed oriented surface `N`, the left side is the intersection number
`f_*[B] · g_*[N]` when the tubular extension is Poincaré dual to `f_*[B]`, and the formula expresses
it as a sum of local terms at the finitely many intersection points. In Taubes's count of embedded
pseudoholomorphic curves this is how distinct images on a square-zero ray are shown to be
disjoint: they meet in finitely many points, each local intersection number of two distinct
`J`-holomorphic curves is positive, and the sum is the intersection number `0`.

## Main results

* `TauCeti.HomologicalOrientation.evalFundamentalClass_tubeExtension_eq_sum_localEval`: the
  evaluation of a tubular extension on `g_*[N]` is the sum of the local terms over `g⁻¹(f(B))`.
* `TauCeti.HomologicalOrientation.localEval_tubeCohomologyIso_inv`: each local term is the
  pairing of the pulled-back relative class along a lift of `g` through the tube.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer (1982), §6 (the Thom class of the normal bundle as the Poincaré dual of a
  submanifold).
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §11 (intersection numbers as sums of local intersection numbers).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.6 (positivity of intersections).
-/

public section

noncomputable section

open Bundle CategoryTheory Module Set

namespace TauCeti

variable {B : Type} [TopologicalSpace B] {F : Type*} {E : B → Type} [∀ b, Zero (E b)]
  [TopologicalSpace (TotalSpace F E)] {X : Type} [TopologicalSpace X] {f : C(B, X)}
  {Φ : C(TotalSpace F E, X)} {N : Type} [TopologicalSpace N]

/-- **A lift of a map through a tube avoids the zero section off the preimage of the core.** If
`h : U → E` lifts `g` through a map `Φ` restricting to `f` on the zero section, and `g`
maps `U` into the image of `f` only at `z`, then `h` takes no value on the zero section except at
`z`. -/
theorem snd_ne_zero_of_tube_apply_eq (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (g : C(N, X))
    {z : N} {U : Set N} (hz : z ∈ U)
    (hUz : ∀ x ∈ U, g x ∈ range f → x = z) {h : C(U, TotalSpace F E)}
    (hh : ∀ x, Φ (h x) = g x) : ∀ x ∉ ({⟨z, hz⟩} : Set U), (h x).snd ≠ 0 := by
  intro x hx h0
  have hzs : zeroSection F E (h x).proj = h x :=
    congrArg (TotalSpace.mk' F (h x).proj) h0.symm
  exact hx (Subtype.ext (hUz x.val x.property ⟨(h x).proj, by rw [← hΦf, hzs, hh]⟩))

namespace HomologicalOrientation

variable {E' : Type} [T2Space N] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [ChartedSpace E' N] {n : ℕ} (o : HomologicalOrientation N E' n) (V : ModuleCat.{0} ℤ)
  (hΦ : Topology.IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection F E b) = f b)
  (hf : IsClosed (range f)) (g : C(N, X))

/-- **The local evaluation through a lift into the tube.** Let `z` have an open neighbourhood `U`
that `g` maps into the image of `f` only at `z`, and let `h : U → E` lift `g` through the tube `Φ`.
Then the
local evaluation along `g` at `z` of the class of `(X, X ∖ f(B))` corresponding to
`u ∈ Hⁿ(E, E₀; V)` is the Kronecker pairing of the pull-back of `u` along
`h : (U, U ∖ {z}) ⟶ (E, E₀)` with the local orientation `o z`, read in `Hₙ(U, U ∖ {z}; ℤ)` through
excision. When `u` is the Thom class of an oriented normal bundle, this is the intended meaning of
the local intersection number of `g` with `f` at `z`; no comparison is proved here. -/
theorem localEval_tubeCohomologyIso_inv {z : N} {U : Set N} (hU : IsOpen U) (hz : z ∈ U)
    (hUz : ∀ x ∈ U, g x ∈ range f → x = z) (h : C(U, TotalSpace F E))
    (hh : ∀ x, Φ (h x) = g x)
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n) :
    o.localEval V ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V F E hΦ hΦf hf n).inv u)
        g z =
      ((TopPair.ofSubset ({⟨z, hz⟩}ᶜ : Set (TopCat.of U))).singularKronecker ℤ n
        (TopPair.singularCohomologyMap
          (thomPairMapOfNeZero h (snd_ne_zero_of_tube_apply_eq hΦf g hz hUz hh)) n
          u)).hom
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
          hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ n).inv (o z).val) := by
  have hUz' : ∀ x ∈ U, g x ∉ (range f)ᶜ → x = z := fun x hx h0 ↦ hUz x hx (of_not_not h0)
  -- `g` restricted to `U` is the lift `h` followed by the tube, as maps of pairs.
  have hcomp : thomPairMapOfNeZero h (snd_ne_zero_of_tube_apply_eq hΦf g hz hUz hh) ≫
      tubePairMap F E Φ hΦ.injective hΦf =
      TopPair.ofSubsetMap _ (g.mapsTo_restrict_compl_singleton hz hUz') :=
    -- Term mode: the ambient space of `(X, X ∖ f(B))` is `TopCat.of X` only after unfolding, so
    -- `rw` cannot match the composite.
    TopPair.hom_ext_of_fst _ <| TopCat.ext fun x ↦
      (ConcreteCategory.congr_hom ((TopPair.Hom.fst_comp _ _).trans
        (congrArg (_ ≫ ·) (tubePairMap_fst F E hΦ.injective hΦf))) x).trans <|
        (ConcreteCategory.comp_apply _ _ _).trans <| (tubeHom_apply F E _).trans <|
          (congrArg Φ (thomPairMapOfNeZero_fst_apply h _ x)).trans <|
            (hh x).trans (TopPair.ofSubsetMap_fst_apply _
              (g.mapsTo_restrict_compl_singleton hz hUz') x).symm
  rw [localEval_eq o V _ g hU hz hUz', ← hcomp, TopPair.singularCohomologyMap_comp_apply,
    ← tubeCohomologyIso_hom (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V F E hΦ hΦf hf n,
    Iso.inv_hom_id_apply]

/-- **The evaluation of a tubular extension is a sum of local evaluations.** Let `N` be a
compact manifold of dimension `n` with orientation `o`, and let `g : N → X` meet the core `f(B)` of
the tube `Φ` in the finite set `g⁻¹(f(B))`. Then the tubular extension of `u ∈ Hⁿ(E, E₀; V)`,
evaluated on `g_*[N]`, is the sum over `z ∈ g⁻¹(f(B))` of the local evaluations along `g` of the
class of `(X, X ∖ f(B))` corresponding to `u`; each is the pairing of `u` pulled back along a lift
of `g` through the tube near `z` (`TauCeti.HomologicalOrientation.localEval_tubeCohomologyIso_inv`).
For `u` the Thom class of an oriented normal bundle, these are the terms one takes as the local
intersection numbers of `g` with `f`. -/
theorem evalFundamentalClass_tubeExtension_eq_sum_localEval [CompactSpace N]
    (hn : finrank ℝ E' = n) (hZ : (g ⁻¹' range f).Finite)
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n) :
    o.evalFundamentalClass hn V g
        (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V F E hΦ hΦf hf n u) =
      ∑ z ∈ hZ.toFinset, o.localEval V
        ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V F E hΦ hΦf hf n).inv u) g z :=
  -- Term mode: the tubular extension is the image of a relative class of `(X, X ∖ f(B))`, whose
  -- ambient space is `TopCat.of X` only after unfolding, so `rw` cannot match.
  (congrArg (o.evalFundamentalClass hn V g)
    ((congrArg (fun m ↦ m u) (tubeExtension_def _ ℤ V F E hΦ hΦf hf n)).trans
      (ConcreteCategory.comp_apply _ _ _))).trans <|
    (o.evalFundamentalClass_singularCohomologyπ_eq_sum_localEval V _ g hn
      (by rwa [compl_compl])).trans <|
      -- The preimage of the complement of `(range f)ᶜ` is the preimage of `range f`.
      Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

end HomologicalOrientation

end TauCeti
