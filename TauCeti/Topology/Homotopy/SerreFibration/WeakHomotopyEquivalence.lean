/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopCat.Pullback
public import TauCeti.Topology.Category.TopCat.WeakEquivalence
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.SerreFibration.Basic
public import TauCeti.Topology.Homotopy.SerreFibration.Connected
public import TauCeti.Topology.Homotopy.SerreFibration.Exact

/-!
# Weak homotopy equivalences between Serre fibrations

Consider a map of Serre fibrations, that is, a commutative square

```
E --f--> E'
|        |
p        p'
v        v
B --g--> B'
```

in which `p` and `p'` are Serre fibrations (`TauCeti.TopCat.serreFibrations`). When `g` is a weak
homotopy equivalence, `f` is a weak homotopy equivalence if and only if, for every point `b` of
`B`, the induced map of fibres `p⁻¹(b) → p'⁻¹(g b)` (`CategoryTheory.CommSq.fiberMap`) is a weak
homotopy equivalence (`TauCeti.TopCat.isWeakHomotopyEquivalence_iff_forall_fiberMap`, combining
`TauCeti.TopCat.isWeakHomotopyEquivalence_of_commSq` and
`TauCeti.TopCat.isWeakHomotopyEquivalence_fiberMap`).

The first direction holds in a range of degrees: if `g` and every fibre map are `n`-connected
(`ContinuousMap.IsNConnected`), then so is `f` (`TauCeti.TopCat.isNConnected_of_commSq`). The
weak homotopy equivalence version is the case of every `n`.

This is the five lemma applied to the exact homotopy sequences of `p` and `p'`, which the boundary
maps make into a map of exact sequences (`TauCeti.TopCat.fibrationBoundary_map`). In positive
degrees the terms around `π_n(E)` and `π_n(F)` are groups and the usual diagram chase applies. At
the low end of the sequences only pointed-set exactness is available, so the bijections on path
components are proved separately by path lifting and exactness at `π_0` of the fibre together with
surjectivity and injectivity on fundamental groups. Every fibre is used, not only the fibre over a
chosen base point, since `B` need not be path connected, and empty fibres are handled without
nonemptiness assumptions.

A special case is **base change along a weak homotopy equivalence**. The base change of a Serre
fibration `p : E → B` along a weak homotopy equivalence `g : B' → B` has total space weakly
equivalent to `E` (`TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackSnd`): the base change has
the same fibres (`TopCat.Hom.fiberPullbackFstIso`). Pulling back along a CW approximation of the
base in this way replaces a Serre fibration over an arbitrary base by one over a CW complex,
without changing the weak homotopy type of the total space.

Another is **restriction over a weakly equivalent subspace**. If the inclusion of subspaces
`S ⊆ T` of the base is a weak homotopy equivalence, so is the inclusion `p⁻¹(S) ⊆ p⁻¹(T)`
(`TauCeti.TopCat.isWeakHomotopyEquivalence_inclusion_preimage`): the restrictions of `p` over `S`
and over `T` are Serre fibrations with the same fibres. For instance the preimage of a
deformation retract of the base is weakly equivalent to the preimage of the ambient subspace.
Likewise, if the inclusion `S ⊆ T` is `n`-connected, so is the inclusion `p⁻¹(S) ⊆ p⁻¹(T)`
(`TauCeti.TopCat.isNConnected_inclusion_preimage`): the preimage of the `n`-skeleton of a CW base
is `n`-connected in the total space.

A third is **base change to a contractible space**. The inclusion of a fibre of a Serre fibration
into its base change along a map `g : K ⟶ B` from a contractible space, at any point of `K`
(`TopCat.Hom.pullbackFiberι`), is a weak homotopy equivalence
(`TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackFiberι`): it is the inclusion of a fibre of a
Serre fibration over a base with no homotopy.

## Main results

* `TauCeti.TopCat.isNConnected_of_commSq`: a map of Serre fibrations which is `n`-connected on the
  bases and on every fibre is `n`-connected on the total spaces.
* `TauCeti.TopCat.isWeakHomotopyEquivalence_of_commSq`: a map of Serre fibrations which is a weak
  homotopy equivalence on the bases and on every fibre is one on the total spaces.
* `TauCeti.TopCat.isWeakHomotopyEquivalence_fiberMap`: a map of Serre fibrations which is a weak
  homotopy equivalence on the total spaces and on the bases induces a weak homotopy equivalence on
  every fibre.
* `TauCeti.TopCat.isWeakHomotopyEquivalence_iff_forall_fiberMap`: over a weak homotopy equivalence
  of bases, a map of Serre fibrations is a weak homotopy equivalence on total spaces if and only if
  it is one on every fibre.
* `TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackSnd`: base change of a Serre fibration along a
  weak homotopy equivalence.
* `TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackMapOfCompEq`: base change of a weak homotopy
  equivalence between Serre fibrations along an arbitrary map.
* `TauCeti.TopCat.isNConnected_inclusion_preimage`,
  `TauCeti.TopCat.isWeakHomotopyEquivalence_inclusion_preimage`: restriction of a Serre fibration
  over an `n`-connected or weakly equivalent inclusion of subspaces.
* `TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackFiberι`: the fibre inclusions into a base
  change of a Serre fibration to a contractible space.
* `TauCeti.TopCat.isWeakHomotopyEquivalence_preimageMap_iff`: a map over `B` between Serre
  fibrations is a weak homotopy equivalence on the preimages of `S` if and only if it is one
  on every fibre over a point of `S`.

## References

* A. Hatcher, *Algebraic Topology*, Section 4.2, the long exact sequence of a fibration.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter IV.8.
-/

public section

open CategoryTheory Function Set
open scoped Topology Topology.Homotopy

universe u

namespace TauCeti.TopCat

variable {E B E' B' : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B'} {f : E ⟶ E'} {g : B ⟶ B'} {n : ℕ}

/-! ### The comparison of the two exact sequences -/

section Comparison

variable (sq : CommSq f p p' g) {b : B} (e : p.fiber b) {N : Type*} {x' : E'}

/-- On homotopy groups, the fibre inclusion of `p` followed by `f` is the fibre map followed by
the fibre inclusion of `p'`. -/
private theorem map_map_fiberι (hx : f e.val = x') (w : HomotopyGroup N (p.fiber b) e) :
    HomotopyGroup.map f.hom hx
        (HomotopyGroup.map (p.fiberι b).hom (TopCat.Hom.fiberι_apply p b e) w) =
      HomotopyGroup.map (p'.fiberι (g b)).hom
        ((TopCat.Hom.fiberι_apply p' (g b) _).trans ((sq.fiberMap_apply_coe b e).trans hx))
        (HomotopyGroup.map (sq.fiberMap b).hom rfl w) := by
  rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr (congrArg TopCat.Hom.hom (sq.fiberMap_comp_fiberι b)).symm _ _ w

include sq in
/-- On homotopy groups, `p' ∘ f = g ∘ p`. -/
private theorem map_proj_map (hx : f e.val = x') (hx' : p' x' = g b) (x : HomotopyGroup N E e.val) :
    HomotopyGroup.map p'.hom hx' (HomotopyGroup.map f.hom hx x) =
      HomotopyGroup.map g.hom rfl (HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property) x)
          := by
  rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr (congrArg TopCat.Hom.hom sq.w) _ _ x

variable {sq}

/-- **Surjectivity on positive-dimensional homotopy groups.** If `g` and the fibre map over `b`
are `n`-connected, the map `f` is surjective on `π_{k+1}` for `k + 1 ≤ n`, at a point of the fibre
over `b`. -/
private theorem surjective_map_option (hp : serreFibrations p) (hp' : serreFibrations p')
    [Finite N] (hg : g.hom.IsNConnected n) (hfib : (sq.fiberMap b).hom.IsNConnected n)
    (hN : Nat.card N < n) (hx : f e.val = x') :
    Surjective (HomotopyGroup.map (N := Option N) f.hom hx) := by
  classical
  -- Work at the base point `(sq.fiberMap b e).1 = f e.1` of the exact sequence of `p'`.
  obtain rfl : (sq.fiberMap b e).val = x' := (sq.fiberMap_apply_coe b e).trans hx
  have hx' := Set.mem_singleton_iff.1 (sq.fiberMap b e).property
  intro x
  -- The projection of `x` to `B'` comes from `B`, by an element `y` whose boundary vanishes,
  -- since it vanishes after applying the fibre map.
  obtain ⟨y, hy⟩ := hg.map_surjective (Option N) (by simpa using hN) b
    (HomotopyGroup.map p'.hom hx' x)
  have hy0 : fibrationBoundary hp e y = ⟦GenLoop.const⟧ := by
    apply hfib.map_injective N hN e
    rw [← fibrationBoundary_map sq hp hp', hy, HomotopyGroup.map_mk, GenLoop.map_const]
    exact (mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp').1 ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := (mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp).2 hy0
  -- Then `x * (f z)⁻¹` lies over the trivial element, so it comes from the fibre of `p'`, and
  -- hence from the fibre of `p`.
  have hw : HomotopyGroup.map p'.hom hx' (x * (HomotopyGroup.map f.hom hx z)⁻¹) = 1 := by
    rw [HomotopyGroup.map_mul, HomotopyGroup.map_inv, map_proj_map sq e hx hx', hz, hy,
      mul_inv_cancel]
  obtain ⟨w, hw⟩ := (mem_range_homotopyGroupMap_fiberι_iff hp').2
    (hw.trans HomotopyGroup.mk_const_eq_one.symm)
  obtain ⟨v, rfl⟩ := hfib.map_surjective (Option N) (by simpa using hN) e w
  refine ⟨HomotopyGroup.map (p.fiberι b).hom (TopCat.Hom.fiberι_apply p b e) v * z, ?_⟩
  rw [HomotopyGroup.map_mul, map_map_fiberι sq e hx, hw, inv_mul_cancel_right]

/-- **Injectivity on positive-dimensional homotopy groups.** If `g` and the fibre map over `b`
are `n`-connected, the map `f` is injective on `π_{k+1}` for `k + 1 < n`, at a point of the fibre
over `b`. -/
private theorem injective_map_option (hp : serreFibrations p) (hp' : serreFibrations p')
    [Finite N] (hg : g.hom.IsNConnected n) (hfib : (sq.fiberMap b).hom.IsNConnected n)
    (hN : Nat.card N + 1 < n) (hx : f e.val = x') :
    Injective (HomotopyGroup.map (N := Option N) f.hom hx) := by
  classical
  -- Work at the base point `(sq.fiberMap b e).1 = f e.1` of the exact sequence of `p'`.
  obtain rfl : (sq.fiberMap b e).val = x' := (sq.fiberMap_apply_coe b e).trans hx
  refine (injective_iff_map_eq_one (HomotopyGroup.mapHom (N := Option N) f.hom hx)).2
    fun x hx1 ↦ ?_
  rw [HomotopyGroup.mapHom_apply] at hx1
  -- The projection of `x` to `B` is trivial, because `g` is injective, so `x` comes from the
  -- fibre of `p`.
  have hpx : HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property) x = 1 := by
    apply hg.map_injective (Option N) (by simpa using hN) b
    rw [← map_proj_map sq e hx (Set.mem_singleton_iff.1 (sq.fiberMap b e).property), hx1,
      HomotopyGroup.map_one, HomotopyGroup.map_one]
  obtain ⟨w, rfl⟩ := (mem_range_homotopyGroupMap_fiberι_iff hp).2
    (hpx.trans HomotopyGroup.mk_const_eq_one.symm)
  -- The image of `w` in the fibre of `p'` dies in `E'`, so it is a boundary, of an element which
  -- comes from `B` since `g` is surjective.
  obtain ⟨y', hy'⟩ : HomotopyGroup.map (sq.fiberMap b).hom rfl w ∈
      range (fibrationBoundary hp' (sq.fiberMap b e)) := by
    rw [mem_range_fibrationBoundary_iff hp', HomotopyGroup.mk_const_eq_one, ← hx1,
      map_map_fiberι sq e hx]
  obtain ⟨y, rfl⟩ := hg.map_surjective (Option (Option N)) (by simpa using hN) b y'
  rw [fibrationBoundary_map sq hp hp'] at hy'
  -- Since the fibre map is injective, `w` itself is a boundary, so it dies in `E`.
  rw [← hfib.map_injective (Option N) (by simpa using hN) e hy', ← HomotopyGroup.mk_const_eq_one]
  exact (mem_range_fibrationBoundary_iff hp).1 ⟨y, rfl⟩

/-- **Injectivity on path components, within a fibre.** Two points of the fibre of `p` over `b`
whose images are joined in `E'` are joined in `E`. -/
private theorem joined_of_joined_map_of_fiber (hp : serreFibrations p)
    (hp' : serreFibrations p') (hg : g.hom.IsNConnected n)
    (hfib : (sq.fiberMap b).hom.IsNConnected n) (hn : 0 < n) (y : p.fiber b)
    (h : Joined (f e.val) (f y.val)) : Joined e.val y.val := by
  -- The image of `y` in the fibre of `p'` is joined to the base point in `E'`, so its class is a
  -- boundary, of an element which comes from `B` since `g` is surjective on `π_1`.
  obtain ⟨y', hy'⟩ := (joined_iff_mem_range_fibrationBoundary hp' (e := sq.fiberMap b e)
    (sq.fiberMap b y)).1 <| by rwa [sq.fiberMap_apply_coe, sq.fiberMap_apply_coe]
  obtain ⟨γ, rfl⟩ := hg.map_surjective (Option (Fin 0)) (by simpa using Nat.succ_le_of_lt hn) b y'
  rw [fibrationBoundary_map sq hp hp'] at hy'
  -- Since the fibre map is injective on `π_0`, the class of `y` itself is a boundary, so it is
  -- joined to the base point in `E`.
  refine (joined_iff_mem_range_fibrationBoundary hp (e := e) y).2
    ⟨γ, hfib.map_injective (Fin 0) (by simpa using hn) e (hy'.trans ?_)⟩
  rw [HomotopyGroup.map_mk]
  exact congrArg _ (GenLoop.ext _ _ fun t ↦ by
    rw [GenLoop.map_apply, genLoopHomeoOfIsEmpty_symm_apply, genLoopHomeoOfIsEmpty_symm_apply])

end Comparison

/-! ### Path components -/

section Components

variable {sq : CommSq f p p' g}

/-- **Surjectivity on path components.** Every point of `E'` is joined to a point in the image
of `f`. -/
private theorem exists_joined_of_commSq (hp' : serreFibrations p') (hg : g.hom.IsNConnected n)
    (hfib : ∀ b, (sq.fiberMap b).hom.IsNConnected n) (x' : E') :
    ∃ x, Joined (f x) x' := by
  -- Lift a path from `p' x'` to a point `g b` of the image of `g`, ending in the fibre of `p'`
  -- over `g b`, and use surjectivity of the fibre map on path components.
  obtain ⟨b, hb⟩ := hg.exists_joined (p' x')
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_path_lift_of_mem_serreFibrations hp' hb.somePath.symm
  have hΓ1 : p' (Γ 1) = g b := (congrFun hΓ 1).trans hb.somePath.symm.target
  obtain ⟨y, hy⟩ := (hfib b).exists_joined ⟨Γ 1, hΓ1⟩
  have hyE : Joined (f y.val) (Γ 1) := by
    simpa only [sq.fiberMap_apply_coe] using hy.map continuous_subtypeVal
  exact ⟨y.val, hyE.trans (Joined.symm ⟨⟨Γ, hΓ0, rfl⟩⟩)⟩

/-- **Injectivity on path components.** Two points of `E` whose images are joined in `E'` are
joined in `E`. -/
private theorem joined_of_joined_map (hp : serreFibrations p) (hp' : serreFibrations p')
    (hg : g.hom.IsNConnected n) (hfib : ∀ b, (sq.fiberMap b).hom.IsNConnected n) (hn : 0 < n)
    {a₁ a₂ : E}
    (h : Joined (f a₁) (f a₂)) : Joined a₁ a₂ := by
  -- The images of `a₂` and `a₁` in `B` are joined, since `g` is injective on path components.
  have hpa : Joined (p a₂) (p a₁) := by
    rw [← hg.joined_iff hn]
    have hw (a : E) : g (p a) = p' (f a) := (ConcreteCategory.congr_hom sq.w a).symm
    rw [hw, hw]
    exact h.symm.map p'.hom.continuous
  -- Lifting a path between them moves `a₂` into the fibre of `p` over `p a₁`.
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_path_lift_of_mem_serreFibrations hp hpa.somePath
  have hΓ1 : p (Γ 1) = p a₁ := (congrFun hΓ 1).trans hpa.somePath.target
  have h₂ : Joined a₂ (Γ 1) := ⟨⟨Γ, hΓ0, rfl⟩⟩
  exact (joined_of_joined_map_of_fiber ⟨a₁, rfl⟩ hp hp' hg (hfib (p a₁)) hn ⟨Γ 1, hΓ1⟩
    (h.trans (h₂.map f.hom.continuous))).trans h₂.symm

end Components

/-! ### The comparison theorem -/

/-- **A map of Serre fibrations which is `n`-connected on the bases and on every fibre is
`n`-connected on the total spaces.** For a commutative square `f ≫ p' = p ≫ g` of Serre fibrations
`p : E → B` and `p' : E' → B'`, if `g` is `n`-connected and so is the induced map
`p⁻¹(b) → p'⁻¹(g b)` for every `b : B`, then `f` is `n`-connected. -/
theorem isNConnected_of_commSq (hp : serreFibrations p) (hp' : serreFibrations p')
    (sq : CommSq f p p' g) (hg : g.hom.IsNConnected n)
    (hfib : ∀ b, (sq.fiberMap b).hom.IsNConnected n) : f.hom.IsNConnected n := by
  refine ⟨exists_joined_of_commSq hp' hg hfib, fun k hk a ↦ ?_, fun k hk a ↦ ?_⟩
  · cases k with
    | zero =>
      exact HomotopyGroup.map_injective_of_isEmpty_of_joined _ rfl fun _ _ ↦
        joined_of_joined_map hp hp' hg hfib hk
    | succ k =>
      -- The exact sequences index `π_{k+1}` by `Option (Fin k)`; reindex along `Fin (k + 1)`.
      rw [HomotopyGroup.map_eq_congrEquiv_symm_comp f.hom rfl (finSuccEquiv k),
        Equiv.comp_injective, Equiv.injective_comp]
      exact injective_map_option ⟨a, rfl⟩ hp hp' hg (hfib (p a)) (by simpa using hk) rfl
  · cases k with
    | zero =>
      exact HomotopyGroup.map_surjective_of_isEmpty_of_exists_joined _ rfl
        (exists_joined_of_commSq hp' hg hfib)
    | succ k =>
      rw [HomotopyGroup.map_eq_congrEquiv_symm_comp f.hom rfl (finSuccEquiv k),
        Equiv.comp_surjective, Equiv.surjective_comp]
      exact surjective_map_option ⟨a, rfl⟩ hp hp' hg (hfib (p a)) (by simpa using hk) rfl

/-- **A map of Serre fibrations which is a weak homotopy equivalence on the bases and on every
fibre is a weak homotopy equivalence on the total spaces.** For a commutative square
`f ≫ p' = p ≫ g` of Serre fibrations `p : E → B` and `p' : E' → B'`, if `g` is a weak homotopy
equivalence and so is the induced map `p⁻¹(b) → p'⁻¹(g b)` for every `b : B`, then `f` is a weak
homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_of_commSq (hp : serreFibrations p) (hp' : serreFibrations p')
    (sq : CommSq f p p' g) (hg : g.hom.IsWeakHomotopyEquivalence)
    (hfib : ∀ b, (sq.fiberMap b).hom.IsWeakHomotopyEquivalence) :
    f.hom.IsWeakHomotopyEquivalence :=
  ContinuousMap.isWeakHomotopyEquivalence_iff_forall_isNConnected.2 fun n ↦
    isNConnected_of_commSq hp hp' sq (hg.isNConnected n) fun b ↦ (hfib b).isNConnected n

section FiberComparison

variable (sq : CommSq f p p' g) {b : B}

/-- **Injectivity on positive-dimensional homotopy groups of the fibre.** -/
private theorem injective_fiberMap_option (hp : serreFibrations p) (hp' : serreFibrations p')
    {N : Type*} [Finite N] (hf : f.hom.IsWeakHomotopyEquivalence)
    (hg : g.hom.IsWeakHomotopyEquivalence) (e : p.fiber b) :
    Injective (HomotopyGroup.map (N := Option N) (sq.fiberMap b).hom
      (rfl : sq.fiberMap b e = sq.fiberMap b e)) := by
  classical
  have hx : f e.val = (sq.fiberMap b e).val := (sq.fiberMap_apply_coe b e).symm
  refine (injective_iff_map_eq_one
    (HomotopyGroup.mapHom (N := Option N) (sq.fiberMap b).hom
      (rfl : sq.fiberMap b e = sq.fiberMap b e))).2 fun w hw1 ↦ ?_
  rw [HomotopyGroup.mapHom_apply] at hw1
  have hfw : HomotopyGroup.map (p.fiberι b).hom (TopCat.Hom.fiberι_apply p b e) w = 1 := by
    apply ((HomotopyGroup.bijective_map_congr (rfl : f.hom = f.hom) hx rfl).2
      (hf.map_bijective (Option N) e.val)).1
    rw [map_map_fiberι sq e hx, hw1, HomotopyGroup.map_one, HomotopyGroup.map_one]
  obtain ⟨y, rfl⟩ := (mem_range_fibrationBoundary_iff hp).2
    (hfw.trans HomotopyGroup.mk_const_eq_one.symm)
  have hgy : fibrationBoundary hp' (sq.fiberMap b e) (HomotopyGroup.map g.hom rfl y) =
      ⟦GenLoop.const⟧ := by
    rw [fibrationBoundary_map sq hp hp', hw1, HomotopyGroup.mk_const_eq_one]
  obtain ⟨z', hz'⟩ := (mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp').2 hgy
  obtain ⟨z, rfl⟩ := ((HomotopyGroup.bijective_map_congr (rfl : f.hom = f.hom) hx rfl).2
    (hf.map_bijective (Option (Option N)) e.val)).2 z'
  have hpz : HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property) z = y := by
    apply (hg.map_bijective (Option (Option N)) b).1
    rw [← map_proj_map sq e hx (Set.mem_singleton_iff.1 (sq.fiberMap b e).property), hz']
  exact ((mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp).1 ⟨z, hpz⟩).trans
    HomotopyGroup.mk_const_eq_one

/-- **Surjectivity on positive-dimensional homotopy groups of the fibre.** -/
private theorem surjective_fiberMap_option (hp : serreFibrations p) (hp' : serreFibrations p')
    {N : Type*} [Finite N] (hf : f.hom.IsWeakHomotopyEquivalence)
    (hg : g.hom.IsWeakHomotopyEquivalence) (e : p.fiber b) :
    Surjective (HomotopyGroup.map (N := Option N) (sq.fiberMap b).hom
      (rfl : sq.fiberMap b e = sq.fiberMap b e)) := by
  classical
  have hx : f e.val = (sq.fiberMap b e).val := (sq.fiberMap_apply_coe b e).symm
  have hxι : p'.fiberι (g b) (sq.fiberMap b e) = (sq.fiberMap b e).val :=
    TopCat.Hom.fiberι_apply p' (g b) (sq.fiberMap b e)
  intro w'
  obtain ⟨z, hz⟩ := ((HomotopyGroup.bijective_map_congr (rfl : f.hom = f.hom) hx rfl).2
    (hf.map_bijective (Option N) e.val)).2
    (HomotopyGroup.map (p'.fiberι (g b)).hom hxι w')
  have hpz : HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property) z = 1 := by
    apply (hg.map_bijective (Option N) b).1
    rw [← map_proj_map sq e hx (Set.mem_singleton_iff.1 (sq.fiberMap b e).property), hz,
      HomotopyGroup.map_one]
    exact ((mem_range_homotopyGroupMap_fiberι_iff hp').1 ⟨w', rfl⟩).trans
      HomotopyGroup.mk_const_eq_one
  obtain ⟨v, rfl⟩ := (mem_range_homotopyGroupMap_fiberι_iff hp).2
    (hpz.trans HomotopyGroup.mk_const_eq_one.symm)
  have hu' : HomotopyGroup.map (p'.fiberι (g b)).hom hxι
      (w' * (HomotopyGroup.map (sq.fiberMap b).hom rfl v)⁻¹) = 1 := by
    rw [HomotopyGroup.map_mul, HomotopyGroup.map_inv, ← map_map_fiberι sq e hx, hz,
      mul_inv_cancel]
  obtain ⟨y', hy'⟩ := (mem_range_fibrationBoundary_iff hp').2
    (hu'.trans HomotopyGroup.mk_const_eq_one.symm)
  obtain ⟨y, rfl⟩ := (hg.map_bijective (Option (Option N)) b).2 y'
  rw [fibrationBoundary_map sq hp hp'] at hy'
  refine ⟨fibrationBoundary hp e y * v, ?_⟩
  rw [HomotopyGroup.map_mul, hy', inv_mul_cancel_right]

/-- **Surjectivity on path components of the fibre.** -/
private theorem exists_joined_fiberMap (hp : serreFibrations p) (hp' : serreFibrations p')
    (hf : f.hom.IsWeakHomotopyEquivalence) (hg : g.hom.IsWeakHomotopyEquivalence)
    (y' : p'.fiber (g b)) : ∃ x, Joined (sq.fiberMap b x) y' := by
  obtain ⟨e₀, he₀⟩ := hf.exists_joined y'.val
  have hpb : Joined (p e₀) b := by
    rw [← hg.joined_iff]
    have hw : g (p e₀) = p' (f e₀) := (ConcreteCategory.congr_hom sq.w e₀).symm
    rw [hw, ← Set.mem_singleton_iff.1 y'.property]
    exact he₀.map p'.hom.continuous
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_path_lift_of_mem_serreFibrations hp hpb.somePath
  let e : p.fiber b := ⟨Γ 1, (congrFun hΓ 1).trans hpb.somePath.target⟩
  have he_join : Joined e₀ e.val := ⟨⟨Γ, hΓ0, rfl⟩⟩
  have hy'E : Joined (sq.fiberMap b e).val y'.val := by
    rw [sq.fiberMap_apply_coe]
    exact (he_join.symm.map f.hom.continuous).trans he₀
  obtain ⟨γ', hγ'⟩ :=
    (joined_iff_mem_range_fibrationBoundary hp' (e := sq.fiberMap b e) y').1 hy'E
  obtain ⟨γ, rfl⟩ := (hg.map_bijective (Option (Fin 0)) b).2 γ'
  rw [fibrationBoundary_map sq hp hp'] at hγ'
  rcases Quotient.exists_rep (fibrationBoundary hp e γ) with ⟨β, hβ⟩
  rw [← hβ, HomotopyGroup.map_mk] at hγ'
  refine ⟨β 0, ?_⟩
  have h₀ := HomotopyGroup.mk_eq_mk_iff_joined.1 hγ'
  rwa [GenLoop.map_apply, genLoopHomeoOfIsEmpty_symm_apply] at h₀

/-- **Injectivity on path components of the fibre.** -/
private theorem joined_of_joined_fiberMap (hp : serreFibrations p) (hp' : serreFibrations p')
    (hf : f.hom.IsWeakHomotopyEquivalence) (hg : g.hom.IsWeakHomotopyEquivalence)
    {x₁ x₂ : p.fiber b} (h : Joined (sq.fiberMap b x₁) (sq.fiberMap b x₂)) : Joined x₁ x₂ := by
  have hx₁ : f x₁.val = (sq.fiberMap b x₁).val := (sq.fiberMap_apply_coe b x₁).symm
  have hxE : Joined x₁.val x₂.val :=
    hf.joined_iff.1 (by simpa only [sq.fiberMap_apply_coe] using h.map continuous_subtypeVal)
  obtain ⟨γ, hγ⟩ := (joined_iff_mem_range_fibrationBoundary hp (e := x₁) x₂).1 hxE
  have hγ' : fibrationBoundary hp' (sq.fiberMap b x₁) (HomotopyGroup.map g.hom rfl γ) =
      ⟦GenLoop.const⟧ := by
    rw [fibrationBoundary_map sq hp hp', hγ, HomotopyGroup.map_mk]
    refine HomotopyGroup.mk_eq_mk_iff_joined.2 ?_
    rw [GenLoop.map_apply, genLoopHomeoOfIsEmpty_symm_apply, GenLoop.const_apply]
    exact h.symm
  obtain ⟨z', hz'⟩ := (mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp').2 hγ'
  obtain ⟨z, rfl⟩ := ((HomotopyGroup.bijective_map_congr (rfl : f.hom = f.hom) hx₁ rfl).2
    (hf.map_bijective (Option (Fin 0)) x₁.val)).2 z'
  have hpz : HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 x₁.property) z = γ := by
    apply (hg.map_bijective (Option (Fin 0)) b).1
    rw [← map_proj_map sq x₁ hx₁ (Set.mem_singleton_iff.1 (sq.fiberMap b x₁).property), hz']
  have hγ0 :=
    ((mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp).1 ⟨z, hpz⟩).symm.trans hγ
  have h₂₁ := HomotopyGroup.mk_eq_mk_iff_joined.1 hγ0
  rw [GenLoop.const_apply, genLoopHomeoOfIsEmpty_symm_apply] at h₂₁
  exact h₂₁

end FiberComparison

/-- **A map of Serre fibrations which is a weak homotopy equivalence on the total spaces and on the
bases induces a weak homotopy equivalence on every fibre.** Empty fibres are covered without extra
hypotheses. -/
theorem isWeakHomotopyEquivalence_fiberMap (hp : serreFibrations p) (hp' : serreFibrations p')
    (sq : CommSq f p p' g) (hf : f.hom.IsWeakHomotopyEquivalence)
    (hg : g.hom.IsWeakHomotopyEquivalence) (b : B) :
    (sq.fiberMap b).hom.IsWeakHomotopyEquivalence := by
  refine ContinuousMap.isWeakHomotopyEquivalence_iff_joined.2
    ⟨exists_joined_fiberMap sq hp hp' hf hg, fun _ _ ↦ joined_of_joined_fiberMap sq hp hp' hf hg,
      fun n e ↦ ?_⟩
  exact (HomotopyGroup.bijective_map_iff_of_equiv (sq.fiberMap b).hom rfl
    (finSuccEquiv n).symm).1
    ⟨injective_fiberMap_option sq hp hp' hf hg e,
      surjective_fiberMap_option sq hp hp' hf hg e⟩

/-- **Over a weak homotopy equivalence of bases, a map of Serre fibrations is a weak homotopy
equivalence on total spaces if and only if it is one on every fibre.** -/
theorem isWeakHomotopyEquivalence_iff_forall_fiberMap (hp : serreFibrations p)
    (hp' : serreFibrations p') (sq : CommSq f p p' g) (hg : g.hom.IsWeakHomotopyEquivalence) :
    f.hom.IsWeakHomotopyEquivalence ↔ ∀ b, (sq.fiberMap b).hom.IsWeakHomotopyEquivalence :=
  ⟨fun hf b ↦ isWeakHomotopyEquivalence_fiberMap hp hp' sq hf hg b,
    isWeakHomotopyEquivalence_of_commSq hp hp' sq hg⟩

/-- **Weak homotopy equivalences over a subset of the base are detected on the fibres.** For a map
`f` over `B` between Serre fibrations `p : E ⟶ B` and `p' : E' ⟶ B` and a subset `S ⊆ B`, the map
`p⁻¹(S) ⟶ p'⁻¹(S)` induced by `f` is a weak homotopy equivalence if and only if `f` is one on the
fibre over every point of `S`. -/
theorem isWeakHomotopyEquivalence_preimageMap_iff {E E' B : _root_.TopCat.{u}} {p : E ⟶ B}
    {p' : E' ⟶ B} (hp : serreFibrations p) (hp' : serreFibrations p') {f : E ⟶ E'}
    (hf : f ≫ p' = p) {S : Set B} :
    (f.preimageMap hf S).hom.IsWeakHomotopyEquivalence ↔
      ∀ b ∈ S, (f.preimageMap hf {b}).hom.IsWeakHomotopyEquivalence := by
  let sq : CommSq (f.preimageMap hf S) (_root_.TopCat.ofHom (p.hom.restrictPreimage S))
      (_root_.TopCat.ofHom (p'.hom.restrictPreimage S)) (𝟙 (_root_.TopCat.of S)) :=
    ⟨_root_.TopCat.ext fun e ↦ Subtype.ext <|
      (congrArg p' (f.coe_preimageMap_apply hf S e)).trans (ConcreteCategory.congr_hom hf e.val)⟩
  rw [isWeakHomotopyEquivalence_iff_forall_fiberMap (mem_serreFibrations_restrictPreimage hp S)
    (mem_serreFibrations_restrictPreimage hp' S) sq .id, Subtype.forall]
  refine forall₂_congr fun b hb ↦ ?_
  -- The fibres of the restrictions over `b` are those of `p` and `p'`.
  have hcomp :
      (p'.hom.preimageSingletonHomeomorphFiber hb).symm.toContinuousMap.comp
        ((sq.fiberMap ⟨b, hb⟩).hom.comp
          (p.hom.preimageSingletonHomeomorphFiber hb).toContinuousMap) =
        (f.preimageMap hf {b}).hom := by
    refine ContinuousMap.ext fun e ↦ Subtype.ext ?_
    refine (p'.hom.coe_preimageSingletonHomeomorphFiber_symm_apply hb _).trans ?_
    refine (congrArg Subtype.val (sq.fiberMap_apply_coe ⟨b, hb⟩ _)).trans ?_
    rw [_root_.TopCat.Hom.coe_preimageMap_apply]
    refine Eq.trans (congrArg f ?_) (f.coe_preimageMap_apply hf {b} e).symm
    exact p.hom.coe_coe_preimageSingletonHomeomorphFiber_apply hb e
  rw [← hcomp]
  exact (Homeomorph.isWeakHomotopyEquivalence_comp_comp_iff
    (p.hom.preimageSingletonHomeomorphFiber hb)
    (p'.hom.preimageSingletonHomeomorphFiber hb).symm (sq.fiberMap ⟨b, hb⟩).hom).symm

/-- The map on fibres over `b'` induced by the pullback square of the base change of `p` along
`g : B' ⟶ B` is a weak homotopy equivalence: it is the homeomorphism
`TopCat.Hom.fiberPullbackFstIso` of the fibre over `b'` with the fibre of `p` over `g b'`. -/
theorem isWeakHomotopyEquivalence_fiberMap_pullbackSnd {B' : TopCat.{u}} (g : B' ⟶ B) (p : E ⟶ B)
    (b' : B') :
    ((TopCat.isPullback_pullbackSnd_pullbackFst g p).toCommSq.fiberMap
      b').hom.IsWeakHomotopyEquivalence := by
  rw [CommSq.fiberMap_pullbackSnd]
  exact (mem_weakEquivalences_iff _).1 (weakEquivalences.of_isIso _)

/-- **Base change of a Serre fibration along a weak homotopy equivalence.** If `p : E → B` is a
Serre fibration and `g : B' → B` a weak homotopy equivalence, the projection
`B' ×_B E → E` of the base change of `p` along `g` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_pullbackSnd (hp : serreFibrations p) {B' : TopCat.{u}}
    {g : B' ⟶ B} (hg : g.hom.IsWeakHomotopyEquivalence) :
    (TopCat.pullbackSnd g p).hom.IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_of_commSq (mem_serreFibrations_pullbackFst hp g) hp
    (TopCat.isPullback_pullbackSnd_pullbackFst g p).toCommSq hg
    (isWeakHomotopyEquivalence_fiberMap_pullbackSnd g p)

/-- **Base change preserves weak homotopy equivalences between Serre fibrations.** If `f : E → E'`
is a weak homotopy equivalence over `B` between Serre fibrations `p : E → B` and `p' : E' → B`, then
for every map `g : K → B` the map `K ×_B E → K ×_B E'`, `(k, e) ↦ (k, f e)`, is a weak homotopy
equivalence. No condition on `g` is needed. -/
theorem isWeakHomotopyEquivalence_pullbackMapOfCompEq {p' : E' ⟶ B} (hp : serreFibrations p)
    (hp' : serreFibrations p') (hf : f ≫ p' = p) (hw : f.hom.IsWeakHomotopyEquivalence)
    {K : TopCat.{u}} (g : K ⟶ B) :
    (TopCat.pullbackMapOfCompEq g hf).hom.IsWeakHomotopyEquivalence := by
  have sq : CommSq (TopCat.pullbackMapOfCompEq g hf) (TopCat.pullbackFst g p)
      (TopCat.pullbackFst g p') (𝟙 K) := ⟨TopCat.pullbackMapOfCompEq_comp_pullbackFst g hf⟩
  have sq' : CommSq f p p' (𝟙 B) := ⟨hf⟩
  refine isWeakHomotopyEquivalence_of_commSq (mem_serreFibrations_pullbackFst hp g)
    (mem_serreFibrations_pullbackFst hp' g) sq .id fun k ↦ ?_
  -- The projections to `E` and `E'` are weak homotopy equivalences on the fibres over `k`, and
  -- carry the map to the one which `f` induces on the fibres over `g k`.
  let sqE := (TopCat.isPullback_pullbackSnd_pullbackFst g p).toCommSq
  let sqE' := (TopCat.isPullback_pullbackSnd_pullbackFst g p').toCommSq
  have hcomp : (sqE'.fiberMap k).hom.comp (sq.fiberMap k).hom =
      (sq'.fiberMap (g k)).hom.comp (sqE.fiberMap k).hom :=
    ContinuousMap.ext fun x ↦ Subtype.ext <|
      (sqE'.fiberMap_apply_coe k (sq.fiberMap k x)).trans <|
        (congrArg (TopCat.pullbackSnd g p') (sq.fiberMap_apply_coe k x)).trans <|
          (ConcreteCategory.congr_hom
            (TopCat.pullbackMapOfCompEq_comp_pullbackSnd g hf) x.val).trans <|
              (congrArg f (sqE.fiberMap_apply_coe k x)).symm.trans
                (sq'.fiberMap_apply_coe (g k) (sqE.fiberMap k x)).symm
  refine (isWeakHomotopyEquivalence_fiberMap_pullbackSnd g p' k).of_postcomp ?_
  exact hcomp.symm ▸ (isWeakHomotopyEquivalence_fiberMap hp hp' sq' hw .id (g k)).comp
    (isWeakHomotopyEquivalence_fiberMap_pullbackSnd g p k)

/-- **Restriction of a Serre fibration over an `n`-connected inclusion of subspaces.** If
`p : E ⟶ B` is a Serre fibration and `S ⊆ T` are subspaces of `B` whose inclusion is
`n`-connected, then the inclusion `p⁻¹(S) ⊆ p⁻¹(T)` is `n`-connected. -/
theorem isNConnected_inclusion_preimage (hp : serreFibrations p) {S T : Set B} (hST : S ⊆ T)
    (h : (ContinuousMap.inclusion hST).IsNConnected n) :
    (ContinuousMap.inclusion (preimage_mono hST : p ⁻¹' S ⊆ p ⁻¹' T)).IsNConnected n := by
  let sq : CommSq (TopCat.ofHom (ContinuousMap.inclusion (preimage_mono hST : p ⁻¹' S ⊆ p ⁻¹' T)))
      (TopCat.ofHom (p.hom.restrictPreimage S)) (TopCat.ofHom (p.hom.restrictPreimage T))
      (TopCat.ofHom (ContinuousMap.inclusion hST)) := ⟨rfl⟩
  refine isNConnected_of_commSq (mem_serreFibrations_restrictPreimage hp S)
    (mem_serreFibrations_restrictPreimage hp T) sq h fun b ↦ ?_
  -- Both fibres over `b` consist of the points of `E` over `b`, so the fibre map is invertible.
  have hy (y : (TopCat.ofHom (p.hom.restrictPreimage T)).fiber (ContinuousMap.inclusion hST b)) :
      p y.val.val = b.val :=
    congrArg Subtype.val (mem_singleton_iff.1 y.property)
  have : IsIso (sq.fiberMap b) :=
    ⟨TopCat.ofHom ⟨fun y ↦ ⟨⟨y.val.val, by simp [hy y]⟩, Subtype.ext (hy y)⟩,
      by fun_prop⟩,
      by ext x; simpa using congrArg Subtype.val (sq.fiberMap_apply_coe b x),
      by ext x; simpa using congrArg Subtype.val (sq.fiberMap_apply_coe b _)⟩
  exact ((mem_weakEquivalences_iff _).1 (weakEquivalences.of_isIso (sq.fiberMap b))).isNConnected n

/-- **Restriction of a Serre fibration over a weakly equivalent subspace.** If `p : E ⟶ B` is a
Serre fibration and `S ⊆ T` are subspaces of `B` whose inclusion is a weak homotopy equivalence,
then the inclusion `p⁻¹(S) ⊆ p⁻¹(T)` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_inclusion_preimage (hp : serreFibrations p) {S T : Set B}
    (hST : S ⊆ T) (h : (ContinuousMap.inclusion hST).IsWeakHomotopyEquivalence) :
    (ContinuousMap.inclusion
      (preimage_mono hST : p ⁻¹' S ⊆ p ⁻¹' T)).IsWeakHomotopyEquivalence :=
  ContinuousMap.isWeakHomotopyEquivalence_iff_forall_isNConnected.2 fun n ↦
    isNConnected_inclusion_preimage hp hST (h.isNConnected n)

/-- **Fibre inclusions over a contractible base are weak homotopy equivalences.** If `p` is a Serre
fibration and `K` is contractible, the inclusion of the fibre of `p` over `g k` into the base change
of `p` along `g : K ⟶ B`, at `k`, is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_pullbackFiberι (hp : serreFibrations p) {K : TopCat.{u}}
    [ContractibleSpace K] (g : K ⟶ B) {k : K} {b : B} (h : g k = b) :
    (p.pullbackFiberι g h).hom.IsWeakHomotopyEquivalence := by
  subst h
  -- Up to the identification of the fibres of the base change, this is the inclusion of the fibre
  -- of the base change over `k`, which is `n`-connected for every `n` since `K` has no homotopy.
  rw [TopCat.Hom.pullbackFiberι_eq_fiberPullbackFstIso_inv_comp_fiberι, TopCat.hom_comp]
  refine ContinuousMap.IsWeakHomotopyEquivalence.comp ?_
    ((mem_weakEquivalences_iff _).1 (weakEquivalences.of_isIso _))
  exact ContinuousMap.isWeakHomotopyEquivalence_iff_forall_isNConnected.2 fun _ ↦
    isNConnected_fiberι_of_mem_serreFibrations (mem_serreFibrations_pullbackFst hp g)
      fun _ _ ↦ inferInstance

end TauCeti.TopCat
