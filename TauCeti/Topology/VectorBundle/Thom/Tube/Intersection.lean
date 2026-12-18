/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LocalEvaluation
public import TauCeti.Topology.VectorBundle.Thom.Tube.Basic
public import TauCeti.Topology.VectorBundle.Orientation.ZeroMultiplicity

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
  with `f` at `z`.
* **Local intersection numbers are local indices.** For an oriented plane bundle with model fibre
  `ℂ`, such as the normal bundle of a surface in a four-manifold, and `u` its Thom class, read the
  lift `h` in a continuous frame `φ x : ℂ ≃ E_(h x)` carrying the complex orientation to the
  orientation of every fibre, so that `h x = φ x (c x)`. Then the local term at `z` is the local
  index of the frame coordinate `c : U → ℂ` at `z`
  (`TauCeti.HomologicalOrientation.localEval_tubeCohomologyIso_inv_thomClass_eq_localIndex`): the
  pull-back of the Thom class along `h` is the zero class of `c`
  (`TauCeti.VectorBundleOrientation.`
  `singularCohomologyMap_thomPairMapOfNeZero_thomClass_eq_zeroClass`),
  which pairs with the local orientation at its only zero to the local index there
  (`ContinuousMap.kronecker_zeroClass_eq_localIndex`).

For a closed oriented four-manifold `X`, a closed oriented surface `B` with its normal bundle and
its Thom class, and a closed oriented surface `N`, the left side is the intersection number
`f_*[B] · g_*[N]` when the tubular extension is Poincaré dual to `f_*[B]`, and the formula expresses
it as a sum of local terms at the finitely many intersection points. When every local term is
positive, the evaluation is at least the number of intersection points
(`TauCeti.HomologicalOrientation.card_le_evalFundamentalClass_tubeExtension`), so an evaluation
`≤ 0` forces `g` to miss the core
(`TauCeti.HomologicalOrientation.disjoint_range_of_evalFundamentalClass_tubeExtension_nonpos`).
In Taubes's count of embedded pseudoholomorphic curves this is how distinct images on a
square-zero ray are shown to be disjoint: they meet in finitely many points, each local
intersection number of two distinct `J`-holomorphic curves is positive, and the sum is the
intersection number `0`. The positivity of those local intersection numbers is not proved here.

## Main results

* `TauCeti.HomologicalOrientation.evalFundamentalClass_tubeExtension_eq_sum_localEval`: the
  evaluation of a tubular extension on `g_*[N]` is the sum of the local terms over `g⁻¹(f(B))`.
* `TauCeti.HomologicalOrientation.localEval_tubeCohomologyIso_inv`: each local term is the
  pairing of the pulled-back relative class along a lift of `g` through the tube.
* `TauCeti.HomologicalOrientation.localEval_tubeCohomologyIso_inv_thomClass_eq_localIndex`: for the
  Thom class of an oriented plane bundle, each local term is the local index of the coordinate of
  the lift in a complex-oriented frame.
* `TauCeti.HomologicalOrientation.card_le_evalFundamentalClass_tubeExtension`,
  `TauCeti.HomologicalOrientation.disjoint_range_of_evalFundamentalClass_tubeExtension_nonpos`:
  with positive local terms, the evaluation bounds the number of intersection points, and a
  nonpositive evaluation forces disjointness.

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

open Bundle CategoryTheory Module Set TopologicalSpace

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
the local intersection number of `g` with `f` at `z`; for a plane bundle it is the local index of
the coordinate of `h` in a complex-oriented frame
(`TauCeti.HomologicalOrientation.localEval_tubeCohomologyIso_inv_thomClass_eq_localIndex`). -/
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
    TopPair.hom_ext_of_fst _ <| by
      rw [TopPair.Hom.fst_comp, thomPairMapOfNeZero_fst, tubePairMap_fst, TopPair.ofSubsetMap_fst]
      exact TopCat.ext fun x ↦ (tubeHom_apply F E (h x)).trans (hh x)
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
        ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V F E hΦ hΦf hf n).inv u) g z := by
  rw [tubeExtension_apply,
    o.evalFundamentalClass_singularCohomologyπ_eq_sum_localEval V _ g hn (by rwa [compl_compl])]
  -- The preimage of the complement of `(range f)ᶜ` is the preimage of `range f`.
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- **Positive local intersection numbers bound the evaluation below.** Let `N` be a compact
manifold of dimension `n` with orientation `o`, and let `g : N → X` meet the core `f(B)` of the tube
`Φ` in the finite set `g⁻¹(f(B))`. If, for the class `u ∈ Hⁿ(E, E₀; ℤ)`, the local evaluation along
`g` at every point of `g⁻¹(f(B))` is positive, then the tubular extension of `u` evaluates on
`g_*[N]` to at least the number of points of `g⁻¹(f(B))`. -/
theorem card_le_evalFundamentalClass_tubeExtension [CompactSpace N] (hn : finrank ℝ E' = n)
    (hZ : (g ⁻¹' range f).Finite)
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (hpos : ∀ z ∈ g ⁻¹' range f, 0 < (o.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
        hΦf hf n).inv u) g z).down) :
    (hZ.toFinset.card : ℤ) ≤ (o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ)) g
      (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦf hf n
        u)).down := by
  rw [o.evalFundamentalClass_tubeExtension_eq_sum_localEval _ hΦ hΦf hf g hn hZ u]
  set c := (tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E
    hΦ hΦf hf n).inv u
  have hsum := Finset.card_nsmul_le_sum hZ.toFinset
    (fun z ↦ (o.localEval (ModuleCat.of ℤ (ULift.{0} ℤ)) c g z).down) 1
    fun z hz ↦ Order.one_le_iff_pos.2 (hpos z (hZ.mem_toFinset.1 hz))
  rw [nsmul_one] at hsum
  -- `AddEquiv.ulift` is `ULift.down`, as an additive equivalence.
  exact hsum.trans_eq (map_sum (AddEquiv.ulift (α := ℤ)) _ hZ.toFinset).symm

/-- **A nonpositive evaluation forces disjointness.** Let `N` be a compact manifold of dimension
`n` with orientation `o`, and let `g : N → X` meet the core `f(B)` of the tube `Φ` in finitely many
points, at each of which the local evaluation of `u ∈ Hⁿ(E, E₀; ℤ)` along `g` is positive. If the
tubular extension of `u` evaluates on `g_*[N]` to at most `0`, for instance when it is Poincaré dual
to `f_*[B]` and the intersection number `f_*[B] · g_*[N]` vanishes, then `g` misses `f(B)`. -/
theorem disjoint_range_of_evalFundamentalClass_tubeExtension_nonpos [CompactSpace N]
    (hn : finrank ℝ E' = n) (hZ : (g ⁻¹' range f).Finite)
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (hpos : ∀ z ∈ g ⁻¹' range f, 0 < (o.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
        hΦf hf n).inv u) g z).down)
    (heval : (o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ)) g
      (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦf hf n
        u)).down ≤ 0) :
    Disjoint (range g) (range f) := by
  have hcard := (o.card_le_evalFundamentalClass_tubeExtension hΦ hΦf hf g hn hZ u hpos).trans heval
  rw [Nat.cast_nonpos, Finset.card_eq_zero, Set.Finite.toFinset_eq_empty] at hcard
  exact (Set.preimage_eq_empty_iff.1 hcard).symm

end HomologicalOrientation

/-! ### Local intersection numbers with the core of a tube of a plane bundle -/

namespace HomologicalOrientation

variable {B : Type} [TopologicalSpace B] {E : B → Type} [TopologicalSpace (TotalSpace ℂ E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle ℂ E] [VectorBundle ℝ ℂ E] (oE : VectorBundleOrientation ℂ E (Fin 2))
  {X : Type} [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace ℂ E, X)}
  {N E' : Type} [TopologicalSpace N] [T2Space N] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [ChartedSpace E' N] (o : HomologicalOrientation N E' 2)

/-- **The local intersection number with the core of a tube is a local index.** Let `Φ` be a tube
around `f : B → X` on an oriented plane bundle `E` with model fibre `ℂ`, and let `g : N → X` be a
map from an oriented surface meeting the core `f(B)` at `z`. Let `U` be an open neighbourhood of
`z` that `g` maps into `f(B)` only at `z`, and let `h : U → E` lift `g` through `Φ`. Read `h` in a
continuous frame `φ x : ℂ ≃ E_(h x)` carrying the complex orientation of `ℂ` to the orientation of
every fibre, so that `h x = φ x (c x)`. Then the local evaluation along `g` at `z` of the Thom class
of `E`, the local intersection number of `g` with `f` at `z`, is the local index at `z` of the
frame coordinate `c : U → ℂ`, for the orientation of `U` restricted from `N` and any homological
orientation `oℂ` of `ℂ` selecting the complex orientation at the origin. -/
theorem localEval_tubeCohomologyIso_inv_thomClass_eq_localIndex (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection ℂ E b) = f b) (hf : IsClosed (range f)) (hE' : finrank ℝ E' = 2)
    (oℂ : HomologicalOrientation ℂ ℂ 2)
    (hoℂ : oℂ 0 = Complex.orientation.localOrientation Complex.finrank_real_complex)
    (g : C(N, X)) {z : N} (hgz : g z ∈ range f) (U : Opens N) (hz : z ∈ U)
    (hUz : ∀ x ∈ U, g x ∈ range f → x = z) (h : C(U, TotalSpace ℂ E)) (hh : ∀ x, Φ (h x) = g x)
    (φ : ∀ x, ℂ ≃L[ℝ] E (h x).proj)
    (hφ : Continuous fun q : U × ℂ ↦ TotalSpace.mk' ℂ (h q.1).proj (φ q.1 q.2))
    (hoφ : ∀ x, Complex.orientation.map (Fin 2) (φ x).toLinearEquiv = oE (h x).proj)
    (c : C(U, ℂ)) (hc : ∀ x, φ x (c x) = (h x).snd) :
    (o.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ E hΦ
        hΦf hf 2).inv (oE.thomClass Complex.finrank_real_complex)) g z).down =
      (o.comap U.isOpenEmbedding').localIndex oℂ c ⟨z, hz⟩ := by
  have hS := snd_ne_zero_of_tube_apply_eq hΦf g hz hUz hh
  have hcS : ∀ x ∉ ({⟨z, hz⟩} : Set U), c x ≠ 0 := fun x hx h0 ↦
    hS x hx (by rw [← hc x, h0, map_zero])
  -- The lift meets the zero section at `z`, so `c` vanishes exactly at `z`.
  have hcz : c ⟨z, hz⟩ = 0 := by
    obtain ⟨b, hb⟩ := hgz
    have hzb : h ⟨z, hz⟩ = zeroSection ℂ E b := hΦ.injective (by rw [hh, hΦf, hb])
    refine (φ ⟨z, hz⟩).injective ?_
    rw [hc, map_zero, hzb, zeroSection_snd]
  have hc0 : c ⁻¹' {0} = {⟨z, hz⟩} :=
    subset_antisymm (fun x hx ↦ by_contra fun hxz ↦ hcS x hxz hx) (by simpa using hcz)
  rw [localEval_tubeCohomologyIso_inv o _ hΦ hΦf hf g U.isOpen hz hUz h hh,
    oE.singularCohomologyMap_thomPairMapOfNeZero_thomClass_eq_zeroClass h hS φ hφ hoφ c hc hcS,
    ← ContinuousMap.kronecker_zeroClass_eq_localIndex (o.comap U.isOpenEmbedding') hE' oℂ hoℂ c
      hc0, comap_apply, Topology.IsOpenEmbedding.coe_localOrientationEquiv_symm]

end HomologicalOrientation

end TauCeti
