/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Sites.EpiMono
import TauCeti.Topology.Sheaves.Exact
import TauCeti.Topology.Sheaves.Gluing
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.T5
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Lifting sections of sheaves along an interval

Let `L` be a compact connected linearly ordered space, for instance a closed interval of real
numbers, and let `p : Y × L ⟶ Y` be the projection. Let `0 ⟶ G ⟶ E ⟶ Q ⟶ 0` be a short exact
sequence of sheaves of modules on `Y × L` such that every germ of `G` at a point `(y, t)` extends to
a section of `G` over `V × L` for a neighbourhood `V` of `y`. Then `p_* E ⟶ p_* Q` is an
epimorphism (`CategoryTheory.ShortComplex.ShortExact.epi_pushforward_fst_map`).

Indeed, a section `q` of `Q` near `{y} × L` lifts to `E` near each point. Suppose that `e₁` lifts
`q` near `{y} × {s ≤ t}` and `e₂` lifts `q` near `{y} × [t, u]`. Near `(y, t)` the difference
`e₁ - e₂` is a section of `G`, which extends to `d` over `V × L`, and `e₂ + d` agrees with `e₁` near
`(y, t)`. So `e₁` before `t` and `e₂ + d` after `t` glue to a lift near `{y} × {s ≤ u}`
(`TopCat.Sheaf.exists_lift_sup`). As `L` is connected, `q` lifts near `{y} × L`, and hence over
`V × L` for a neighbourhood `V` of `y`, as `L` is compact.

## References

* The Stacks Project, Section 20.18 (tag 09V4), on proper base change in topology, of which this
  surjectivity is an instance for the projection `Y × L ⟶ Y`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf Topology AlgebraicGeometry

universe u v

noncomputable section

namespace TopCat.Sheaf

variable {R : Type (max u v)} [Ring R]

variable {Y : TopCat.{max u v}} {L : Type v} [LinearOrder L] [TopologicalSpace L]
  [OrderTopology L]

section Step

variable {S : ShortComplex (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (TopCat.of (Y × L))) (ModuleCat.{max u v} R))}
  {M : Opens (TopCat.of (Y × L))} (q : ToType (S.X₃.obj.obj (op M)))

/-- The section `q` of `S.X₃` lifts to `S.X₂` over a neighbourhood of the points `(y, s)` with
`s ≤ t`. -/
private def LiftsUpTo (y : Y) (t : L) : Prop :=
  ∃ N : Opens (TopCat.of (Y × L)), (∀ s ≤ t, (y, s) ∈ N) ∧ ∃ (h : N ≤ M)
    (e : ToType (S.X₂.obj.obj (op N))), S.g.hom.app _ e = q |_ₕ homOfLE h

omit [LinearOrder L] [OrderTopology L] in
/-- Let `e₁` and `e₂` be lifts of `q` over neighbourhoods `N₁` and `N₂` of `(y, t)`. If the germs of
`S.X₁` at `(y, t)` extend to `V × L` for neighbourhoods `V` of `y`, then `e₂` can be replaced, over
the intersection of `N₂` with such a `V × L`, by a lift `e` which agrees with `e₁` near `(y, t)`. -/
private theorem exists_lift_eq_near (hS : S.ShortExact) {y : Y} {t : L}
    (h : Function.Surjective (TopCat.Presheaf.stalkPushforward (ModuleCat.{max u v} R)
      (TopCat.ofHom (ContinuousMap.fst : C(Y × L, Y))) S.X₁.obj (y, t)))
    {N₁ N₂ : Opens (TopCat.of (Y × L))} (h₁ : N₁ ≤ M) (h₂ : N₂ ≤ M)
    (e₁ : ToType (S.X₂.obj.obj (op N₁))) (e₂ : ToType (S.X₂.obj.obj (op N₂)))
    (he₁ : S.g.hom.app _ e₁ = q |_ₕ homOfLE h₁) (he₂ : S.g.hom.app _ e₂ = q |_ₕ homOfLE h₂)
    (hy₁ : (y, t) ∈ N₁) (hy₂ : (y, t) ∈ N₂) :
    ∃ (V : Opens Y) (N : Opens (TopCat.of (Y × L))) (_ : y ∈ V)
      (_ : N₂ ⊓ (Opens.map (TopCat.ofHom (ContinuousMap.fst : C(Y × L, Y)))).obj V ≤ N)
      (hN : N ≤ M) (e : ToType (S.X₂.obj.obj (op N))) (_ : S.g.hom.app _ e = q |_ₕ homOfLE hN)
      (W : Opens (TopCat.of (Y × L))) (_ : (y, t) ∈ W) (hW₁ : W ≤ N₁) (hW : W ≤ N),
      e₁ |_ₕ homOfLE hW₁ = e |_ₕ homOfLE hW := by
  let p : TopCat.of (Y × L) ⟶ Y := TopCat.ofHom (ContinuousMap.fst : C(Y × L, Y))
  -- the difference of the two lifts is a section `d` of `S.X₁`
  obtain ⟨d, hd⟩ : ∃ d : ToType (S.X₁.obj.obj (op (N₁ ⊓ N₂))), S.f.hom.app _ d =
      e₁ |_ₕ (homOfLE inf_le_left : N₁ ⊓ N₂ ⟶ N₁) -
        e₂ |_ₕ (homOfLE inf_le_right : N₁ ⊓ N₂ ⟶ N₂) := by
    -- taking sections over `N₁ ⊓ N₂` is left exact
    refine (S.map (sheafToPresheaf _ (ModuleCat.{max u v} R) ⋙
      (evaluation _ _).obj (op (N₁ ⊓ N₂)))).moduleCat_exact_iff.1
      (hS.exact.map_of_mono_of_preservesKernel _ hS.mono_f inferInstance) _ ?_
    refine (map_sub (S.g.hom.app (op (N₁ ⊓ N₂))).hom _ _).trans (sub_eq_zero.2 ?_)
    refine (map_restrict S.g.hom _ e₁).trans (Eq.trans ?_ (map_restrict S.g.hom _ e₂).symm)
    rw [he₁, he₂]
    exact (restrict_restrict _ _ _).trans (restrict_restrict _ _ _).symm
  -- the germ of `d` at `(y, t)` extends to a section `d'` over `V × L`
  obtain ⟨c, hc⟩ := h (TopCat.Presheaf.germ S.X₁.obj (N₁ ⊓ N₂) (y, t) ⟨hy₁, hy₂⟩ d)
  obtain ⟨V, hyV, d', rfl⟩ := TopCat.Presheaf.exists_germ_eq _ c
  have hd' : TopCat.Presheaf.germ S.X₁.obj ((Opens.map p).obj V) (y, t) hyV d' =
      TopCat.Presheaf.germ S.X₁.obj (N₁ ⊓ N₂) (y, t) ⟨hy₁, hy₂⟩ d :=
    (ConcreteCategory.congr_hom
      (stalkPushforward_germ (ModuleCat.{max u v} R) p S.X₁.obj V (y, t) hyV) d').symm.trans hc
  obtain ⟨W, hyW, iV, iN, hW⟩ := germ_eq _ _ _ _ _ _ hd'
  let N : Opens (TopCat.of (Y × L)) := N₂ ⊓ (Opens.map p).obj V
  have hN₂ : N ≤ N₂ := inf_le_left
  have hNV : N ≤ (Opens.map p).obj V := inf_le_right
  let d₀ : ToType (S.X₁.obj.obj (op ((Opens.map p).obj V))) := d'
  let d₁ : ToType (S.X₁.obj.obj (op N)) := d₀ |_ₕ homOfLE hNV
  let e₃ : ToType (S.X₂.obj.obj (op N)) := e₂ |_ₕ homOfLE hN₂
  let e₄ : ToType (S.X₂.obj.obj (op N)) := S.f.hom.app (op N) d₁
  refine ⟨V, N, hyV, le_rfl, hN₂.trans h₂, e₃ + e₄, ?_, W, hyW,
    iN.le.trans inf_le_left, le_inf (iN.le.trans inf_le_right) iV.le, ?_⟩
  · refine (map_add (S.g.hom.app (op _)).hom _ _).trans ?_
    have h0 : S.g.hom.app (op N) e₄ = 0 :=
      ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.app (op N)) S.zero) d₁
    refine (congrArg₂ (· + ·) ((map_restrict S.g.hom _ e₂).trans ?_) h0).trans (add_zero _)
    rw [he₂]
    exact restrict_restrict _ _ _
  · have hWd := congrArg (S.f.hom.app (op W)) hW
    have h3 : S.f.hom.app (op W) (S.X₁.obj.map iN.op d) =
        e₁ |_ₕ homOfLE (iN.le.trans inf_le_left) - e₂ |_ₕ homOfLE (iN.le.trans inf_le_right) := by
      refine (map_restrict S.f.hom iN.le d).trans ?_
      rw [hd]
      refine (map_sub (S.X₂.obj.map _).hom _ _).trans ?_
      exact congrArg₂ (· - ·) (restrict_restrict _ _ _) (restrict_restrict _ _ _)
    refine Eq.trans ?_ (map_add (S.X₂.obj.map _).hom _ _).symm
    refine (eq_add_of_sub_eq' (h3.symm.trans hWd.symm)).trans (congrArg₂ (· + ·) ?_ ?_)
    · exact (restrict_restrict _ _ _).symm
    · refine Eq.trans ?_ (map_restrict S.f.hom _ _)
      exact congrArg _ (restrict_restrict _ _ _).symm

/-- If `q` lifts near the points `(y, s)` with `s ≤ t` and has a lift `e₂` near the points `(y, s)`
with `t ≤ s ≤ u`, then it lifts near the points `(y, s)` with `s ≤ u`. -/
private theorem LiftsUpTo.of_le (hS : S.ShortExact) {y : Y} {t u : L}
    (h : Function.Surjective (TopCat.Presheaf.stalkPushforward (ModuleCat.{max u v} R)
      (TopCat.ofHom (ContinuousMap.fst : C(Y × L, Y))) S.X₁.obj (y, t)))
    (ht : LiftsUpTo q y t) {N₂ : Opens (TopCat.of (Y × L))} (h₂ : N₂ ≤ M)
    (e₂ : ToType (S.X₂.obj.obj (op N₂))) (he₂ : S.g.hom.app _ e₂ = q |_ₕ homOfLE h₂)
    (htu : t ≤ u) (hN₂ : ∀ s ∈ Set.Icc t u, (y, s) ∈ N₂) :
    LiftsUpTo q y u := by
  obtain ⟨N₁, hyN₁, h₁, e₁, he₁⟩ := ht
  obtain ⟨V, N, hyV, hVN, hN, e, he, W, hyW, hW₁, hW, hee⟩ := exists_lift_eq_near q hS h h₁ h₂ e₁ e₂
    he₁ he₂ (hyN₁ t le_rfl) (hN₂ t ⟨le_rfl, htu⟩)
  -- glue `e₁` before `t` with `e` after `t`, along the open `W` around `(y, t)`
  let I : Opens (TopCat.of (Y × L)) := ⟨{z | z.2 < t}, isOpen_Iio.preimage continuous_snd⟩
  let J : Opens (TopCat.of (Y × L)) := ⟨{z | t < z.2}, isOpen_Ioi.preimage continuous_snd⟩
  have hA : N₁ ⊓ I ⊔ W ≤ N₁ := sup_le inf_le_left hW₁
  have hB : N ⊓ J ⊔ W ≤ N := sup_le inf_le_left hW
  -- the two pieces meet only in `W`, as `I` and `J` are disjoint
  have hAB : (N₁ ⊓ I ⊔ W) ⊓ (N ⊓ J ⊔ W) ≤ W := by
    rw [← sup_inf_right]
    exact sup_le (fun z hz ↦ (lt_asymm hz.1.2 hz.2.2).elim) le_rfl
  obtain ⟨e', he', -⟩ := exists_lift_sup S.g q (hA.trans h₁) (hB.trans hN) (e₁ |_ₕ homOfLE hA)
    (e |_ₕ homOfLE hB)
    ((map_restrict S.g.hom hA e₁).trans (by rw [he₁]; exact restrict_restrict _ _ _))
    ((map_restrict S.g.hom hB e).trans (by rw [he]; exact restrict_restrict _ _ _)) (by
      have := congrArg (fun s ↦ s |_ₕ homOfLE hAB) hee
      refine (restrict_restrict _ _ _).trans (Eq.trans ?_ (restrict_restrict _ _ _).symm)
      exact ((restrict_restrict _ _ _).symm.trans this).trans (restrict_restrict _ _ _))
  refine ⟨_, fun s hs ↦ ?_, _, e', he'⟩
  rcases lt_trichotomy s t with hst | rfl | hst
  · exact Or.inl (Or.inl ⟨hyN₁ s hst.le, hst⟩)
  · exact Or.inl (Or.inr hyW)
  · exact Or.inr (Or.inl ⟨hVN ⟨hN₂ s ⟨hst.le, hs⟩, hyV⟩, hst⟩)

omit [OrderTopology L] in
/-- A lift near the points `(y, s)` with `s ≤ u` is one near those with `s ≤ t`, if `t ≤ u`. -/
private theorem LiftsUpTo.mono {y : Y} {t u : L} (h : LiftsUpTo q y u) (htu : t ≤ u) :
    LiftsUpTo q y t :=
  let ⟨N, hN, h⟩ := h
  ⟨N, fun s hs ↦ hN s (hs.trans htu), h⟩

variable [CompactSpace L] [ConnectedSpace L]

/-- If the germs of `S.X₁` at the points `(y, t)` extend to `V × L` for neighbourhoods `V` of `y`,
then a section `q` of `S.X₃` over a neighbourhood of `{y} × L` lifts near the points `(y, s)` with
`s ≤ t`, for every `t`. -/
private theorem liftsUpTo (hS : S.ShortExact) {y : Y}
    (h : ∀ t : L, Function.Surjective (TopCat.Presheaf.stalkPushforward (ModuleCat.{max u v} R)
      (TopCat.ofHom (ContinuousMap.fst : C(Y × L, Y))) S.X₁.obj (y, t)))
    (hyM : ∀ t : L, (y, t) ∈ M) (t : L) : LiftsUpTo q y t := by
  have := hS.epi_g
  have hloc (t : L) : ∃ (N : Opens (TopCat.of (Y × L))) (_ : (y, t) ∈ N) (hN : N ≤ M)
      (e : ToType (S.X₂.obj.obj (op N))), S.g.hom.app _ e = q |_ₕ homOfLE hN := by
    obtain ⟨N, -, hyN, hN, e, he⟩ := exists_mem_lift_of_epi (B := Set.univ)
      (fun V _ x hx ↦ ⟨V, (Set.mem_univ _), hx, le_rfl⟩) S.g q (y, t) (hyM t)
    exact ⟨N, hyN, hN, e, he⟩
  -- start at the least element
  obtain ⟨b, -, hb⟩ := (isCompact_univ (X := L)).exists_isLeast Set.univ_nonempty
  have h₀ : LiftsUpTo q y b := by
    obtain ⟨N, hyN, hN, e, he⟩ := hloc b
    exact ⟨N, fun s hs ↦ le_antisymm hs (hb (Set.mem_univ _)) ▸ hyN, hN, e, he⟩
  refine (isPreconnected_univ.induction₂ (fun a b ↦ LiftsUpTo q y a ↔ LiftsUpTo q y b)
    (fun a _ ↦ ?_) (fun _ _ _ _ _ _ ↦ Iff.trans) (fun _ _ _ _ ↦ Iff.symm)
    (Set.mem_univ b) (Set.mem_univ t)).1 h₀
  obtain ⟨N, hyN, hN, e, he⟩ := hloc a
  have hO : Set.ordConnectedComponent {s : L | (y, s) ∈ N} a ∈ 𝓝 a :=
    Set.ordConnectedComponent_mem_nhds.2
      ((N.isOpen.preimage (Continuous.prodMk_right y)).mem_nhds hyN)
  rw [nhdsWithin_univ]
  filter_upwards [hO] with c hc
  rw [Set.mem_ordConnectedComponent] at hc
  rcases le_total a c with hac | hca
  · exact ⟨fun ha ↦ ha.of_le q hS (h a) hN e he hac fun s hs ↦ hc (Set.Icc_subset_uIcc hs),
      fun hc' ↦ hc'.mono q hac⟩
  · exact ⟨fun ha ↦ ha.mono q hca,
      fun hc' ↦ hc'.of_le q hS (h c) hN e he hca fun s hs ↦ hc (Set.Icc_subset_uIcc' hs)⟩

end Step

end TopCat.Sheaf

namespace CategoryTheory.ShortComplex.ShortExact

open TopCat.Sheaf

variable {R : Type (max u v)} [Ring R] {Y : TopCat.{max u v}} {L : Type v} [LinearOrder L]
  [TopologicalSpace L] [OrderTopology L] [CompactSpace L] [ConnectedSpace L]

/-- **Lifting sections along an interval.** Let `L` be a compact connected linearly ordered space
and `p : Y × L ⟶ Y` the projection. Let `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` be a short exact sequence of
sheaves on `Y × L` such that every germ of `S.X₁` at a point `(y, t)` comes from a section over
`V × L` for some neighbourhood `V` of `y`. Then `p_* S.X₂ ⟶ p_* S.X₃` is an epimorphism. -/
theorem epi_pushforward_fst_map
    {S : ShortComplex (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (TopCat.of (Y × L))) (ModuleCat.{max u v} R))}
    (hS : S.ShortExact)
    (h : ∀ x : Y × L, Function.Surjective (TopCat.Presheaf.stalkPushforward (ModuleCat.{max u v} R)
      (TopCat.ofHom (ContinuousMap.fst : C(Y × L, Y))) S.X₁.obj x)) :
    Epi ((TopCat.Sheaf.pushforward (ModuleCat.{max u v} R)
      (TopCat.ofHom (ContinuousMap.fst : C(Y × L, Y)))).map S.g) := by
  let p : TopCat.of (Y × L) ⟶ Y := TopCat.ofHom (ContinuousMap.fst : C(Y × L, Y))
  refine (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' _ _).1 ⟨fun {V} q y hy ↦ ?_⟩
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := L)).exists_isGreatest Set.univ_nonempty
  obtain ⟨N, hyN, hN, e, he⟩ := liftsUpTo (S := S) (M := (Opens.map p).obj V) q hS
    (fun s ↦ h (y, s)) (fun _ ↦ hy) t
  -- the lift is defined on `V' × L`, where `V'` is the open set of points whose fibre lies in `N`
  let V' : Opens Y := ⟨Set.kernImage p N,
    isClosedMap_iff_kernImage.mp (isClosedMap_fst_of_compactSpace (Y := L)) N.isOpen⟩
  have hV'N : (Opens.map p).obj V' ≤ N := Set.subset_kernImage_iff.mp subset_rfl
  have hV'V : V' ≤ V := fun z hz ↦ Opens.mem_map.1 (hN (hV'N (Opens.mem_map (x := (z, t)) |>.2 hz)))
  refine ⟨V', homOfLE hV'V, ⟨e |_ₕ homOfLE hV'N, ?_⟩, ?_⟩
  · refine (map_restrict S.g.hom hV'N e).trans ?_
    rw [he]
    exact restrict_restrict _ _ _
  · rintro ⟨z, s⟩ rfl
    exact hyN s (ht (Set.mem_univ _))

end CategoryTheory.ShortComplex.ShortExact
