/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.CompactApproximation
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.Topology.Homotopy.Path

/-!
# Homotopy groups of a space approximated on compact sets

Let `F` be a diagram of spaces with a cocone `gⱼ : Fⱼ → X`, for instance the spaces `𝓛ʳQ` of
closed broken geodesics with `r` breaks in a closed Riemannian manifold `Q`, mapped into the free
loop space `X = 𝓛Q` by the broken-geodesic maps `geoʳ`. When the diagram approximates `X` on
compact sets up to homotopy, every free homotopy class of maps from a compact space to `X` comes
from the diagram (`TauCeti.exists_ι_app_comp_homotopic`), and two maps into some `Fⱼ` which become
freely homotopic in `X` are freely homotopic further along the diagram
(`TauCeti.exists_map_comp_homotopic_map_comp`). This file gives the corresponding statements for
the homotopy groups `π_N(X, gⱼ(q))` at the points of the image of the legs. When the index
category is filtered, as for the sequences indexed by `ℕ` of the applications, they are the two
halves that make `π_N(X, gⱼ(q))` the colimit of the groups `π_N(Fₖ, F.map f q)` over the morphisms
`f : j ⟶ k`.

* Two classes of `π_N(Fⱼ, q)` with the same image in `π_N(X, gⱼ(q))` have the same image in
  `π_N(Fₖ, F.map f q)` for some `f : j ⟶ k`
  (`TauCeti.exists_homotopyGroupMap_map_eq_of_homotopyGroupMap_ι_app_eq`). The approximation
  needed is the one for free homotopy classes: a homotopy rel boundary in `X` between the images
  of the two classes has compact image `L`, and a map `e : L → Fₖ` with `e ∘ gⱼ` homotopic to
  `F.map f` carries it into `Fₖ`. The homotopy from `e ∘ gⱼ` to `F.map f` moves the base point
  along the same path for both classes, so transport along that path identifies their images.
* Every class of `π_N(X, gⱼ(q))` is the image of a class of some `π_N(Fₖ, F.map f q)`
  (`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.exists_homotopyGroupMap_ι_app_eq`). Here
  the free approximation does not suffice: a sphere `φ` in `X` is moved into the diagram by a map
  `e : L → Fₖ` with a homotopy `G` from `gₖ ∘ e` to the inclusion of `L`, which drags the base
  point `gⱼ(q)` along a path. The class of `e ∘ φ` lives at the base point `e(gⱼ(q))`, and the
  homotopy `H` from `e ∘ gⱼ` to `F.map f` at `q` is a path from it to `F.map f q`. Transport along
  `H` gives a class at `F.map f q`, and its image under `gₖ` is the class of `φ` exactly when the
  image of the path traced by `H` agrees with the path traced by `G` up to homotopy. This is the
  coherence of `CategoryTheory.Limits.Cocone.IsCoherentCompactApprox`.

Together these compute the homotopy groups of a coherently approximated space from those of the
diagram. So if `α : F ⟶ G` is a natural transformation whose components are weak homotopy
equivalences, every compatible map between spaces coherently approximated by `F` and by `G` is a
weak homotopy equivalence
(`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.isWeakHomotopyEquivalence_of_natTrans`). In
particular this holds for a morphism of cocones between two coherent approximations of the same
diagram (`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.isWeakHomotopyEquivalence`). A
sequential colimit of `T1` spaces whose maps from the stages to the colimit are embeddings is such
an approximation of itself, so the map from it to a coherently approximated space is a weak homotopy
equivalence (`TauCeti.TopCat.isWeakHomotopyEquivalence_desc_of_isColimit`).

The simplest approximations are by subspaces. If every compact subset of `Y` lies in a subspace
`S` containing the range of a map `f : X → Y` for which the corestriction `X → S` is a weak
homotopy equivalence, then `f` is a weak homotopy equivalence
(`ContinuousMap.isWeakHomotopyEquivalence_of_forall_isCompact_codRestrict`): a sphere in `Y`, or a
homotopy between two of them, has compact image and is read in such a subspace. No relation
between the subspaces is needed.

## Main results

* `TauCeti.exists_homotopyGroupMap_map_eq_of_homotopyGroupMap_ι_app_eq`: classes of the diagram
  with the same image in the apex have the same image further along the diagram.
* `CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.exists_homotopyGroupMap_ι_app_eq`: for a
  coherent approximation, every class of the apex at a point of the image of a leg comes from the
  diagram.
* `CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.isWeakHomotopyEquivalence_of_natTrans`: a
  levelwise weak homotopy equivalence of coherent approximations induces a weak homotopy equivalence
  of the approximated spaces.
* `CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.isWeakHomotopyEquivalence`: a morphism of
  coherent approximations of the same diagram is a weak homotopy equivalence.
* `TauCeti.TopCat.isWeakHomotopyEquivalence_desc_of_isColimit`: the map from a sequential colimit
  of `T1` spaces whose maps from the stages to the colimit are embeddings to a coherently
  approximated space is a weak homotopy equivalence.
* `ContinuousMap.isWeakHomotopyEquivalence_of_forall_isCompact_codRestrict`: a map is a weak
  homotopy equivalence if its corestrictions to subspaces containing the compact sets are.

## References

* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry
  and topology*, IRMA Lect. Math. Theor. Phys. 24 (2015), §11.2, Proposition 11.2.4.
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton, 1963, §16.
-/

public section

open CategoryTheory Limits Set
open scoped Topology Topology.Homotopy

universe w

namespace TauCeti

variable {N : Type*} [Finite N] {J : Type*} [Category J] {F : J ⥤ TopCat.{w}} {c : Cocone F}

/-- **Classes of the approximations with the same image in the approximated space have the same
image in a later approximation.** Let `c` be a cocone over a diagram of spaces such that, for every
compact subset `K` of a space `F j` of the diagram and every compact subset `L` of the apex
containing the image of `K` under the leg `c.ι.app j`, there are a morphism `f : j ⟶ k` and a map
`e : L → F k` with `e ∘ c.ι.app j` homotopic on `K` to `F.map f`. If two classes `a` and `b` of
`π_N(F j, q)` have the same image under the leg `c.ι.app j`, then they have the same image under
`F.map f` for some `f : j ⟶ k`.

Only this free approximation condition is needed, not the coherence of the two homotopies. A
coherent approximation satisfies it
(`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.exists_comp_ι_app_homotopic_map`). -/
theorem exists_homotopyGroupMap_map_eq_of_homotopyGroupMap_ι_app_eq
    (hcompat : ∀ (j : J) (K : Set (F.obj j)) (L : Set c.pt), IsCompact K → IsCompact L →
      ∀ hKL : MapsTo (c.ι.app j) K L, ∃ (k : J) (f : j ⟶ k) (e : C(L, F.obj k)),
        (e.comp ⟨hKL.restrict, (c.ι.app j).hom.continuous.restrict hKL⟩).Homotopic
          ((F.map f).hom.comp (ContinuousMap.subtypeVal K)))
    {j : J} {q : F.obj j} {a b : HomotopyGroup N (F.obj j) q}
    (h : HomotopyGroup.map (c.ι.app j).hom rfl a = HomotopyGroup.map (c.ι.app j).hom rfl b) :
    ∃ (k : J) (f : j ⟶ k),
      HomotopyGroup.map (F.map f).hom rfl a = HomotopyGroup.map (F.map f).hom rfl b := by
  have := Fintype.ofFinite N
  induction a using Quotient.inductionOn with | h α =>
  induction b using Quotient.inductionOn with | h β =>
  rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk] at h
  obtain ⟨Φ⟩ := Quotient.exact h
  -- The base point and the images of `α` and `β` form a compact set `K`, sent into the compact set
  -- `L` made of the image of the homotopy `Φ` and the image of the base point.
  set K : Set (F.obj j) := insert q (range α ∪ range β)
  set L : Set c.pt := insert (c.ι.app j q) (range Φ)
  have hαK (t) : α t ∈ K := mem_insert_of_mem _ (Or.inl ⟨t, rfl⟩)
  have hβK (t) : β t ∈ K := mem_insert_of_mem _ (Or.inr ⟨t, rfl⟩)
  have hKL : MapsTo (c.ι.app j) K L := by
    rintro _ (rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _
        ⟨(0, t), (Φ.apply_zero t).trans (_root_.GenLoop.map_apply _ _ _ t)⟩
    · exact mem_insert_of_mem _
        ⟨(1, t), (Φ.apply_one t).trans (_root_.GenLoop.map_apply _ _ _ t)⟩
  obtain ⟨k, f, e, ⟨H⟩⟩ := hcompat j K L (((isCompact_range (map_continuous α.val)).union
    (isCompact_range (map_continuous β.val))).insert q)
    ((isCompact_range (map_continuous Φ)).insert _) hKL
  refine ⟨k, f, ?_⟩
  let q' : K := ⟨q, mem_insert _ _⟩
  let r : C(K, L) := ⟨hKL.restrict, (c.ι.app j).hom.continuous.restrict hKL⟩
  -- A loop in `K` is carried by `F.map f` to the transport along the trace of `H` of its image
  -- under `e ∘ r`.
  have hK (γ : Ω^ N (F.obj j) q) (hγ : ∀ t, γ t ∈ K) :
      HomotopyGroup.map (F.map f).hom rfl ⟦γ⟧ =
        homotopyGroupTransport ((H.evalAt q').cast rfl rfl) (HomotopyGroup.map e rfl
          (HomotopyGroup.map r rfl ⟦_root_.GenLoop.codRestrict q'.property γ hγ⟧)) := by
    let γ' := _root_.GenLoop.codRestrict q'.property γ hγ
    -- Transport along the trace of `H` at `q` carries the class of `(e ∘ r) ∘ γ'`, the image under
    -- `e` of the class of `r ∘ γ'`, to the class of `(F.map f ∘ incl) ∘ γ'`.
    have hH := homotopyGroupTransport_map H (x := q') rfl rfl ⟦γ'⟧
    refine Eq.trans ?_ ((congrArg _ (HomotopyGroup.map_comp_apply e rfl r rfl ⟦γ'⟧)).trans hH).symm
    -- `γ` is `incl ∘ γ'`, so `F.map f ∘ γ` is `(F.map f ∘ incl) ∘ γ'`.
    have hγ' := _root_.GenLoop.map_subtypeVal_codRestrict q'.property γ hγ
    rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk]
    exact congrArg _ ((congrArg _ hγ').symm.trans (GenLoop.map_comp _ rfl _ rfl γ'))
  -- Read in `L`, the homotopy `Φ` joins the images of `α` and `β` under `r`.
  have hr : HomotopyGroup.map r rfl ⟦_root_.GenLoop.codRestrict q'.property α hαK⟧ =
      HomotopyGroup.map r rfl ⟦_root_.GenLoop.codRestrict q'.property β hβK⟧ := by
    rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk,
      _root_.GenLoop.map_codRestrict (c.ι.app j).hom r (fun _ ↦ rfl),
      _root_.GenLoop.map_codRestrict (c.ι.app j).hom r (fun _ ↦ rfl)]
    exact Quotient.sound (_root_.GenLoop.homotopic_codRestrict _ Φ
      (fun y ↦ mem_insert_of_mem _ (mem_range_self y)) _ _)
  rw [hK α hαK, hK β hβK, hr]

/-- **Every class of a coherently approximated space comes from the approximations.** Let `c` be a
cocone over a diagram of spaces which approximates its apex coherently on compact sets. Then for
every point `q` of a space `F j` of the diagram, every class `x` of `π_N(c.pt, c.ι.app j q)` is the
image under the leg `c.ι.app k` of a class of `π_N(F k, F.map f q)` for some `f : j ⟶ k`, the base
point `c.ι.app k (F.map f q)` being read as `c.ι.app j q` through the cocone condition. -/
theorem _root_.CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.exists_homotopyGroupMap_ι_app_eq
    (hc : c.IsCoherentCompactApprox) {j : J} (q : F.obj j)
    (x : HomotopyGroup N c.pt (c.ι.app j q)) :
    ∃ (k : J) (f : j ⟶ k) (y : HomotopyGroup N (F.obj k) (F.map f q)),
      HomotopyGroup.map (c.ι.app k).hom (ConcreteCategory.congr_hom (c.w f) q) y = x := by
  have := Fintype.ofFinite N
  induction x using Quotient.inductionOn with | h φ =>
  -- The image of `φ` and its base point form a compact set `K'` containing the image of `{q}`.
  set K' : Set c.pt := insert (c.ι.app j q) (range φ)
  have hKK' : MapsTo (c.ι.app j) {q} K' := by
    rintro _ rfl
    exact mem_insert _ _
  obtain ⟨k, f, e, G, H, hGH⟩ := hc.exists_homotopies j {q} K' isCompact_singleton
    ((isCompact_range (map_continuous φ.val)).insert _) hKK'
  let q' : ({q} : Set (F.obj j)) := ⟨q, rfl⟩
  let p' : K' := ⟨c.ι.app j q, mem_insert _ _⟩
  let φ' : Ω^ N K' p' :=
    _root_.GenLoop.codRestrict p'.property φ fun t ↦ mem_insert_of_mem _ ⟨t, rfl⟩
  -- Transport the class of `e ∘ φ` along the trace of `H` at `q`.
  refine ⟨k, f, homotopyGroupTransport ((H.evalAt q').cast rfl rfl)
    (HomotopyGroup.map e rfl ⟦φ'⟧), ?_⟩
  -- Its image is the transport along the trace of `G` at `gⱼ(q)` of the class of `gₖ ∘ e ∘ φ`, by
  -- the coherence of `G` and `H`; and `G` drags `gₖ ∘ e ∘ φ` to `φ` along that trace.
  have hφ : HomotopyGroup.map (ContinuousMap.subtypeVal K') rfl ⟦φ'⟧ = ⟦φ⟧ := by
    rw [HomotopyGroup.map_mk]
    -- `incl ∘ φ'` is `φ`; its base point `(p' : c.pt)` is `c.ι.app j q` by definition of `p'`.
    exact congrArg _ (_root_.GenLoop.map_subtypeVal_codRestrict p'.property φ _)
  refine (map_homotopyGroupTransport_of_homotopic (c.ι.app k).hom _ _
    (P := (G.evalAt p').cast rfl rfl) (hGH q') _).trans (Eq.trans ?_
      ((homotopyGroupTransport_map G rfl rfl ⟦φ'⟧).trans hφ))
  exact congrArg _ (HomotopyGroup.map_comp_apply _ rfl e rfl ⟦φ'⟧)

/-- `CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.exists_homotopyGroupMap_ι_app_eq` with
the base point `c.ι.app j q` of the apex given up to equality. -/
private theorem exists_homotopyGroupMap_ι_app_eq_of_eq (hc : c.IsCoherentCompactApprox) {j : J}
    (q : F.obj j) {x : c.pt} (hx : c.ι.app j q = x) (a : HomotopyGroup N c.pt x) :
    ∃ (k : J) (f : j ⟶ k) (a' : HomotopyGroup N (F.obj k) (F.map f q))
      (h : c.ι.app k (F.map f q) = x), HomotopyGroup.map (c.ι.app k).hom h a' = a := by
  subst hx
  obtain ⟨k, f, a', ha'⟩ := hc.exists_homotopyGroupMap_ι_app_eq q a
  exact ⟨k, f, a', _, ha'⟩

section NatTrans

variable {G : J ⥤ TopCat.{w}} {d : Cocone G} {α : F ⟶ G} {φ : c.pt ⟶ d.pt}

/-- The square of a leg of `c`, the corresponding leg of `d`, `φ` and the component of `α`, as
continuous maps. -/
private theorem hom_comp_hom_ι_app (w : ∀ j, c.ι.app j ≫ φ = α.app j ≫ d.ι.app j) (k : J) :
    φ.hom.comp (c.ι.app k).hom = (d.ι.app k).hom.comp (α.app k).hom := by
  rw [← TopCat.hom_comp, w, TopCat.hom_comp]

/-- Let `α : F ⟶ G` be a natural transformation of diagrams of spaces whose components are weak
homotopy equivalences, and `φ` a compatible map between the apices of cocones `c` over `F` and `d`
over `G` which approximate them coherently on compact sets. Then `φ` is injective on homotopy groups
at every point `c.ι.app j q` of the image of a leg. -/
private theorem injective_homotopyGroupMap_hom_ι_app (hc : c.IsCoherentCompactApprox)
    (hd : d.IsCoherentCompactApprox) (hα : ∀ j, (α.app j).hom.IsWeakHomotopyEquivalence)
    (w : ∀ j, c.ι.app j ≫ φ = α.app j ≫ d.ι.app j) {j : J} (q : F.obj j) :
    Function.Injective (HomotopyGroup.map (N := N) φ.hom
      (ConcreteCategory.congr_hom (w j) q : φ (c.ι.app j q) = d.ι.app j (α.app j q))) := by
  have hw {k k' : J} (f : k ⟶ k') : (c.ι.app k').hom.comp (F.map f).hom = (c.ι.app k).hom := by
    rw [← TopCat.hom_comp, c.w]
  intro a b hab
  -- Both classes come from a common stage `k'`: first `a` from `F k`, then `b` from a stage
  -- after `k`, at the base point of `F k` read in `F k'`.
  obtain ⟨k, f, a', hq, rfl⟩ := exists_homotopyGroupMap_ι_app_eq_of_eq hc q rfl a
  obtain ⟨k', g, b', hq', rfl⟩ := exists_homotopyGroupMap_ι_app_eq_of_eq hc (F.map f q) hq b
  have ha : HomotopyGroup.map (c.ι.app k).hom hq a' =
      HomotopyGroup.map (c.ι.app k').hom hq' (HomotopyGroup.map (F.map g).hom rfl a') :=
    (congrFun (HomotopyGroup.map_comp_map_of_comp_eq (hw g) hq' rfl hq) a').symm
  rw [ha] at hab ⊢
  -- The images of these classes under `α.app k'` have the same image under the leg of `d`, so
  -- they agree in a later stage `m`, where `α.app m` is injective on homotopy groups.
  have hd' (z : HomotopyGroup N (F.obj k') (F.map g (F.map f q))) :=
    HomotopyGroup.map_map_of_comp_eq_comp (hom_comp_hom_ι_app w k')
      (ConcreteCategory.congr_hom (w j) q) hq'
      ((ConcreteCategory.congr_hom (w k') _).symm.trans
        ((congrArg φ hq').trans (ConcreteCategory.congr_hom (w j) q))) rfl z
  rw [hd', hd', HomotopyGroup.map_eq_map_congr rfl _ rfl] at hab
  obtain ⟨m, h, hm⟩ := exists_homotopyGroupMap_map_eq_of_homotopyGroupMap_ι_app_eq
    hd.exists_comp_ι_app_homotopic_map hab
  have hαm (z : HomotopyGroup N (F.obj k') (F.map g (F.map f q))) :=
    HomotopyGroup.map_map_of_comp_eq_comp (f := (F.map h).hom) (g := (α.app m).hom)
      (f' := (α.app k').hom) (g' := (G.map h).hom)
      (by rw [← TopCat.hom_comp, α.naturality, TopCat.hom_comp])
      (ConcreteCategory.congr_hom (α.naturality h) _) rfl rfl rfl z
  rw [← hαm, ← hαm] at hm
  have hm' := ((HomotopyGroup.bijective_map_congr rfl rfl _).1
    ((hα m).map_bijective N _)).1 hm
  have hk' (z : HomotopyGroup N (F.obj k') (F.map g (F.map f q))) :
      HomotopyGroup.map (c.ι.app k').hom hq' z = HomotopyGroup.map (c.ι.app m).hom
        (ConcreteCategory.congr_hom (c.w h) _ |>.trans hq')
        (HomotopyGroup.map (F.map h).hom rfl z) :=
    (congrFun (HomotopyGroup.map_comp_map_of_comp_eq (hw h) _ rfl hq') z).symm
  rw [hk', hk', hm']

/-- In the situation of `injective_homotopyGroupMap_hom_ι_app`, the map `φ` is surjective on
homotopy groups at every point `c.ι.app j q` of the image of a leg. This does not use that `c`
approximates its apex. -/
private theorem surjective_homotopyGroupMap_hom_ι_app (hd : d.IsCoherentCompactApprox)
    (hα : ∀ j, (α.app j).hom.IsWeakHomotopyEquivalence)
    (w : ∀ j, c.ι.app j ≫ φ = α.app j ≫ d.ι.app j) {j : J} (q : F.obj j) :
    Function.Surjective (HomotopyGroup.map (N := N) φ.hom
      (ConcreteCategory.congr_hom (w j) q : φ (c.ι.app j q) = d.ι.app j (α.app j q))) := by
  intro β
  -- A class of `d` comes from a stage `G k`, there from a class of `F k`, and the image of the
  -- latter under `c.ι.app k` maps to it.
  obtain ⟨k, f, β, rfl⟩ := hd.exists_homotopyGroupMap_ι_app_eq (α.app j q) β
  have hq : (α.app k).hom (F.map f q) = G.map f (α.app j q) :=
    ConcreteCategory.congr_hom (α.naturality f) q
  obtain ⟨γ, rfl⟩ := ((HomotopyGroup.bijective_map_congr rfl rfl hq).1
    ((hα k).map_bijective N (F.map f q))).2 β
  exact ⟨HomotopyGroup.map (c.ι.app k).hom (ConcreteCategory.congr_hom (c.w f) q) γ,
    HomotopyGroup.map_map_of_comp_eq_comp (hom_comp_hom_ι_app w k) _ _ _ hq γ⟩

/-- **A levelwise weak homotopy equivalence of coherent compact approximations induces a weak
homotopy equivalence of the approximated spaces.** Let `F` and `G` be diagrams of spaces indexed by
a nonempty category, `c` and `d` cocones over them which approximate their apices coherently on
compact sets, and `α : F ⟶ G` a natural transformation whose components are weak homotopy
equivalences. Then every map `φ : c.pt ⟶ d.pt` compatible with `α` is a weak homotopy equivalence:
at a point of the image of a leg, the homotopy groups of both apices are the colimits of those of
the diagrams. -/
theorem
  _root_.CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.isWeakHomotopyEquivalence_of_natTrans
    [Nonempty J] (hc : c.IsCoherentCompactApprox) (hd : d.IsCoherentCompactApprox)
    (hα : ∀ j, (α.app j).hom.IsWeakHomotopyEquivalence)
    (w : ∀ j, c.ι.app j ≫ φ = α.app j ≫ d.ι.app j) : φ.hom.IsWeakHomotopyEquivalence where
  exists_joined y := by
    -- `y` is joined to a point of the image of a leg of `d`, and this to the image of a point of
    -- the corresponding stage of `F`.
    obtain ⟨j, e, ⟨H⟩⟩ := hd.exists_ι_app_comp_homotopic {y} isCompact_singleton
    let y' : ({y} : Set d.pt) := ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := (hα j).exists_joined (e y')
    have h := hx.map (d.ι.app j).hom.continuous
    rw [← ContinuousMap.comp_apply, ← TopCat.hom_comp, ← w j] at h
    exact ⟨c.ι.app j x, h.trans ⟨H.evalAt y'⟩⟩
  bijective n x := by
    -- `x` is joined to a point of the image of a leg, where `φ` is bijective on homotopy groups.
    obtain ⟨j, e, ⟨H⟩⟩ := hc.exists_ι_app_comp_homotopic {x} isCompact_singleton
    let x' : ({x} : Set c.pt) := ⟨x, rfl⟩
    have hφ : φ (c.ι.app j (e x')) = d.ι.app j (α.app j (e x')) :=
      ConcreteCategory.congr_hom (w j) (e x')
    exact (φ.hom.bijective_map_iff_of_path (H.evalAt x')).1
      ((HomotopyGroup.bijective_map_congr rfl rfl hφ).2
        ⟨injective_homotopyGroupMap_hom_ι_app hc hd hα w (e x'),
          surjective_homotopyGroupMap_hom_ι_app hd hα w (e x')⟩)

end NatTrans

/-- **A map of coherent compact approximations is a weak homotopy equivalence.** Let `c` and `d`
be cocones over a diagram of spaces indexed by a nonempty category, each of which approximates its
apex coherently on compact sets, and let `φ : c ⟶ d` be a morphism of cocones. Then `φ` is a weak
homotopy equivalence.

For a sequential colimit of `T1` spaces whose maps from the stages to the colimit are embeddings,
which approximates itself coherently (`TauCeti.TopCat.isCoherentCompactApprox_of_isColimit`), this
is `TauCeti.TopCat.isWeakHomotopyEquivalence_desc_of_isColimit`. -/
theorem _root_.CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.isWeakHomotopyEquivalence
    [Nonempty J] {c d : Cocone F} (hc : c.IsCoherentCompactApprox)
    (hd : d.IsCoherentCompactApprox) (φ : c ⟶ d) : φ.hom.hom.IsWeakHomotopyEquivalence :=
  hc.isWeakHomotopyEquivalence_of_natTrans hd (α := 𝟙 F) (fun _ ↦ .id) fun j ↦ by simp

/-- **The map from a sequential colimit to a coherently approximated space is a weak homotopy
equivalence.** Let `c` be a colimit of a sequence of `T1` spaces whose maps to the colimit are
embeddings, and `d` a cocone over the same sequence which approximates its apex coherently on
compact sets. Then the map `colim F → d.pt` induced by `d` is a weak homotopy equivalence. For
the closed broken geodesics with `n` breaks in a Riemannian manifold, mapped into its free loop
space, this is Abouzaid's comparison of the broken-geodesic approximation with the free loop
space, in its weak form. -/
theorem TopCat.isWeakHomotopyEquivalence_desc_of_isColimit {F : ℕ ⥤ TopCat.{w}} {c : Cocone F}
    [∀ n, T1Space (F.obj n)] (hc : IsColimit c) (hι : ∀ n, Topology.IsEmbedding (c.ι.app n))
    {d : Cocone F} (hd : d.IsCoherentCompactApprox) : (hc.desc d).hom.IsWeakHomotopyEquivalence :=
  (TopCat.isCoherentCompactApprox_of_isColimit hc hι).isWeakHomotopyEquivalence hd
    (hc.descCoconeMorphism d)

end TauCeti

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Weak homotopy equivalences are detected on subspaces containing the compact sets.** Let
`f : X → Y` be a continuous map such that every compact subset `K` of `Y` lies in a subspace `S`
of `Y` which contains the range of `f` and for which the corestriction `X → S` of `f` is a weak
homotopy equivalence. Then `f` is a weak homotopy equivalence: a sphere in `Y`, or a homotopy
between two spheres, has compact image, and so lies in such a subspace. -/
theorem isWeakHomotopyEquivalence_of_forall_isCompact_codRestrict {f : C(X, Y)}
    (h : ∀ K : Set Y, IsCompact K → ∃ (S : Set Y) (hS : ∀ x, f x ∈ S), K ⊆ S ∧
      (f.codRestrict S hS).IsWeakHomotopyEquivalence) :
    f.IsWeakHomotopyEquivalence := by
  -- The corestriction is bijective on homotopy groups at `⟨f x, hS x⟩`, and there the image of a
  -- generalized loop under it is its image under `f`, read in `S`.
  have hpt {S : Set Y} (hS : ∀ x, f x ∈ S) (x : X) : f.codRestrict S hS x = ⟨f x, hS x⟩ :=
    Subtype.ext (coe_codRestrict_apply f S hS x)
  have hbij {S : Set Y} {hS : ∀ x, f x ∈ S} (hf : (f.codRestrict S hS).IsWeakHomotopyEquivalence)
      (n : ℕ) (x : X) : Function.Bijective (HomotopyGroup.map (N := Fin n) _ (hpt hS x)) :=
    (HomotopyGroup.bijective_map_congr rfl rfl (hpt hS x)).1 (hf.bijective n x)
  have hmap {S : Set Y} (hS : ∀ x, f x ∈ S) {n : ℕ} {x : X} (γ : Ω^ (Fin n) X x) :
      GenLoop.map (f.codRestrict S hS) (hpt hS x) γ =
        GenLoop.codRestrict (hS x) (GenLoop.map f rfl γ) fun t ↦ by simpa using hS (γ t) :=
    _root_.GenLoop.ext _ _ fun _ ↦ Subtype.ext (by simp)
  refine ⟨fun y ↦ ?_, fun n x ↦ ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩⟩
  · obtain ⟨S, hS, hyS, hf⟩ := h {y} isCompact_singleton
    obtain ⟨x, hx⟩ := hf.exists_joined ⟨y, hyS rfl⟩
    exact ⟨x, by simpa using hx.map continuous_subtypeVal⟩
  · -- A homotopy in `Y` between the images of `a` and `b` lies in some `S`, where `f` is injective
    -- on homotopy groups.
    induction a using Quotient.inductionOn with | h α =>
    induction b using Quotient.inductionOn with | h β =>
    rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk] at hab
    obtain ⟨Φ⟩ := Quotient.exact hab
    obtain ⟨S, hS, hΦS, hf⟩ := h (range Φ) (isCompact_range (map_continuous Φ))
    refine (hbij hf n x).1 ?_
    rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk, hmap, hmap]
    exact Quotient.sound (GenLoop.homotopic_codRestrict (hS x) Φ (fun w ↦ hΦS ⟨w, rfl⟩) _ _)
  · -- A sphere in `Y` lies in some `S`, where `f` is surjective on homotopy groups.
    induction a using Quotient.inductionOn with | h γ =>
    obtain ⟨S, hS, hγS, hf⟩ := h (range γ) (isCompact_range (map_continuous γ.val))
    obtain ⟨a, ha⟩ := (hbij hf n x).2 ⟦GenLoop.codRestrict (hS x) γ fun t ↦ hγS ⟨t, rfl⟩⟧
    refine ⟨a, ((HomotopyGroup.map_congr (subtypeVal_comp_codRestrict f S hS) (by simp) rfl
      a).symm.trans (HomotopyGroup.map_comp_apply _ rfl _ (hpt hS x) a).symm).trans ?_⟩
    exact (congrArg (HomotopyGroup.map (subtypeVal S) rfl) ha).trans
      (congrArg _ (GenLoop.map_subtypeVal_codRestrict (hS x) γ _))

end ContinuousMap
