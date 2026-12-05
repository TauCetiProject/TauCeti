/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.CompactApproximation
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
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

## Main results

* `TauCeti.exists_homotopyGroupMap_map_eq_of_homotopyGroupMap_ι_app_eq`: classes of the diagram
  with the same image in the apex have the same image further along the diagram.
* `CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.exists_homotopyGroupMap_ι_app_eq`: for a
  coherent approximation, every class of the apex at a point of the image of a leg comes from the
  diagram.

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

end TauCeti
