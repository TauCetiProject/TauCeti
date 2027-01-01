/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Microbundles

A **microbundle** over a space `B` with fibre model `F` is a space `E` together with maps
`zeroSection : B → E` and `proj : E → B`, `proj ∘ zeroSection = id`, which is locally a product
near the zero section: every point of `B` has a chart of `E` around its image in `B × F`, which
covers the projection and sends the zero section to `B × {0}`. Only the germ of `E` along the
zero section matters, and `Microbundle.Equivalence` identifies microbundles over the same base
with homeomorphic neighbourhoods of their zero sections. Milnor's microbundles of fibre dimension
`n` are the case `F = ℝⁿ`.

For a real normed fibre model the charts can be chosen with image `U × F`
(`Microbundle.exists_chart_target_eq`), which is the form of local triviality in Milnor's
definition.

## Main definitions

* `TauCeti.Microbundle`: microbundles.
* `TauCeti.Microbundle.trivial`: the product microbundle `B × F`.
* `TauCeti.Microbundle.comap`: the pullback of a microbundle along a continuous map.
* `TauCeti.Microbundle.Equivalence`: equivalence of microbundles over the same base, with
  `refl`, `symm` and `trans`.

## References

* J. Milnor, *Microbundles, Part I*, Topology 3 (1964), 53–80, §§1–3.
-/

public section

noncomputable section

open Set Topology

namespace TauCeti

variable {B E E' E'' F : Type*} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace E''] [TopologicalSpace F] [Zero F]

/-- A microbundle over `B` with total space `E` and fibre model `F`: a zero section and a
projection which, near every point of the zero section, are those of the product `B × F`. -/
structure Microbundle (B E F : Type*) [TopologicalSpace B] [TopologicalSpace E]
    [TopologicalSpace F] [Zero F] where
  /-- the zero section -/
  zeroSection : C(B, E)
  /-- the projection -/
  proj : C(E, B)
  /-- the zero section is a section of the projection -/
  proj_zeroSection : ∀ b, proj (zeroSection b) = b
  /-- the microbundle is locally a product near the zero section -/
  exists_chart : ∀ b : B, ∃ e : OpenPartialHomeomorph E (B × F),
    zeroSection b ∈ e.source ∧ (∀ z ∈ e.source, (e z).1 = proj z) ∧
      ∀ b', zeroSection b' ∈ e.source → e (zeroSection b') = (b', 0)

namespace Microbundle

attribute [simp] proj_zeroSection

variable (B F) in
/-- The product microbundle `B × F`. -/
@[expose] def trivial : Microbundle B (B × F) F where
  zeroSection := ⟨fun b => (b, 0), by fun_prop⟩
  proj := ⟨Prod.fst, continuous_fst⟩
  proj_zeroSection _ := rfl
  exists_chart _ := ⟨OpenPartialHomeomorph.refl _, mem_univ _, fun _ _ => rfl, fun _ _ => rfl⟩

@[simp]
theorem trivial_zeroSection_apply (b : B) : (trivial B F).zeroSection b = (b, 0) := rfl

@[simp]
theorem trivial_proj_apply (z : B × F) : (trivial B F).proj z = z.1 := rfl

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A microbundle with real normed fibre model is locally trivial with full fibres: around every
point of the zero section there is a chart with image `U × V` for a neighbourhood `U` of the base
point, which covers the projection and sends the zero section over `U` to `U × {0}`. -/
theorem exists_chart_target_eq (b : Microbundle B E V) (x : B) :
    ∃ (U : Set B) (e : OpenPartialHomeomorph E (B × V)), IsOpen U ∧ x ∈ U ∧ e.target = U ×ˢ univ ∧
      (∀ z ∈ e.source, (e z).1 = b.proj z) ∧
        ∀ y ∈ U, b.zeroSection y ∈ e.source ∧ e (b.zeroSection y) = (y, 0) := by
  obtain ⟨e, hx, hp, hs⟩ := b.exists_chart x
  obtain ⟨U, W, hU, hW, hxU, h0W, hUW⟩ :=
    isOpen_prod_iff.mp e.open_target x 0 (hs x hx ▸ e.map_source hx)
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds h0W)
  set U' := U ∩ b.zeroSection ⁻¹' e.source
  have hU' : IsOpen U' := hU.inter (e.open_source.preimage b.zeroSection.continuous)
  -- shrink the chart to `U' × ball 0 r` and rescale the ball to all of `V`
  let p := (OpenPartialHomeomorph.ofSet U' hU').prod (OpenPartialHomeomorph.univBall (0 : V) r).symm
  have hpSource : p.source = U' ×ˢ Metric.ball (0 : V) r := by
    simp [p, OpenPartialHomeomorph.univBall_target _ hr]
  have hpTarget : p.target = U' ×ˢ univ := by
    simp [p, OpenPartialHomeomorph.univBall_source]
  have hpsub : p.source ⊆ e.target :=
    hpSource ▸ (prod_mono inter_subset_left hrW).trans hUW
  have htarget : (e.trans p).target = U' ×ˢ univ := by
    rw [OpenPartialHomeomorph.trans_target, ← hpTarget]
    exact inter_eq_left.mpr fun z hz => hpsub (p.map_target hz)
  refine ⟨U', e.trans p, hU', ⟨hxU, hx⟩, htarget, fun z hz => ?_, fun y hy => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source] at hz
    exact hp z hz.1
  have hey := hs y hy.2
  refine ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hy.2, ?_⟩
    rw [mem_preimage, hey, hpSource]
    exact ⟨hy, Metric.mem_ball_self hr⟩
  · rw [OpenPartialHomeomorph.trans_apply, hey]
    exact Prod.ext rfl (OpenPartialHomeomorph.univBall_symm_apply_center (0 : V) r)

end Normed

section Comap

variable {Y : Type*} [TopologicalSpace Y]

/-- The total space of the pullback of `b` along `f`. -/
abbrev ComapTotal (b : Microbundle B E F) (f : C(Y, B)) : Type _ :=
  {z : Y × E // f z.1 = b.proj z.2}

variable (b : Microbundle B E F) (f : C(Y, B))

/-- The pullback along `f` of a chart of `b` around `f y₀` is a chart of the fibre product
around `y₀`. -/
theorem exists_chart_comap (y₀ : Y) :
    ∃ e : OpenPartialHomeomorph (b.ComapTotal f) (Y × F),
      (⟨(y₀, b.zeroSection (f y₀)), (b.proj_zeroSection _).symm⟩ : b.ComapTotal f) ∈ e.source ∧
      (∀ z ∈ e.source, (e z).1 = z.val.1) ∧
        ∀ y, (⟨(y, b.zeroSection (f y)), (b.proj_zeroSection _).symm⟩ : b.ComapTotal f) ∈ e.source →
          e ⟨(y, b.zeroSection (f y)), (b.proj_zeroSection _).symm⟩ = (y, 0) := by
  classical
  obtain ⟨e, hx, hp, hs⟩ := b.exists_chart (f y₀)
  have hback (w : Y × F) (hw : (f w.1, w.2) ∈ e.target) : b.proj (e.symm (f w.1, w.2)) = f w.1 := by
    rw [← hp _ (e.map_target hw), e.right_inv hw]
  have hforth (z : E) (hz : z ∈ e.source) : (b.proj z, (e z).2) = e z :=
    Prod.ext (hp z hz).symm rfl
  have hg : Continuous fun w : Y × F => (f w.1, w.2) := by fun_prop
  let c : OpenPartialHomeomorph (b.ComapTotal f) (Y × F) :=
    { toFun := fun z => (z.val.1, (e z.val.2).2)
      invFun := fun w => if h : b.proj (e.symm (f w.1, w.2)) = f w.1 then
        ⟨(w.1, e.symm (f w.1, w.2)), h.symm⟩
        else ⟨(w.1, b.zeroSection (f w.1)), (b.proj_zeroSection _).symm⟩
      source := (fun z => z.val.2) ⁻¹' e.source
      target := (fun w : Y × F => (f w.1, w.2)) ⁻¹' e.target
      map_source' := fun z hz => by
        rw [mem_preimage, z.property, hforth _ hz]
        exact e.map_source hz
      map_target' := fun w hw => by
        rw [mem_preimage, dite_eq_left (hback w hw)]
        exact e.map_target hw
      left_inv' := fun z hz => by
        have h : e.symm (f z.val.1, (e z.val.2).2) = z.val.2 := by
          rw [z.property, hforth _ hz, e.left_inv hz]
        rw [dite_eq_left (by rw [h, z.property])]
        exact Subtype.ext (Prod.ext rfl h)
      right_inv' := fun w hw => by
        rw [dite_eq_left (hback w hw)]
        change (w.1, (e (e.symm (f w.1, w.2))).2) = w
        rw [e.right_inv hw]
      open_source := e.open_source.preimage (by fun_prop)
      open_target := e.open_target.preimage hg
      continuousOn_toFun := by
        refine (continuous_fst.comp continuous_subtypeVal).continuousOn.prodMk
          (continuous_snd.comp_continuousOn (e.continuousOn.comp ?_ fun _ h => h))
        exact (continuous_snd.comp continuous_subtypeVal).continuousOn
      continuousOn_invFun := by
        have hval : IsInducing (Subtype.val : b.ComapTotal f → Y × E) :=
          IsEmbedding.subtypeVal.isInducing
        refine hval.continuousOn_iff.mpr ?_
        refine (continuous_fst.continuousOn.prodMk
          (e.continuousOn_symm.comp hg.continuousOn fun _ h => h)).congr fun w hw => ?_
        simp only [Function.comp_apply, dite_eq_left (hback w hw)] }
  refine ⟨c, hx, fun _ _ => rfl, fun y hy => ?_⟩
  change (y, (e (b.zeroSection (f y))).2) = (y, 0)
  rw [hs (f y) hy]

/-- The **pullback** of the microbundle `b` along `f`, with total space the fibre product of `f`
and the projection of `b`. -/
@[expose] def comap : Microbundle Y (b.ComapTotal f) F where
  zeroSection := ⟨fun y => ⟨(y, b.zeroSection (f y)), (b.proj_zeroSection _).symm⟩, by fun_prop⟩
  proj := ⟨fun z => z.val.1, by fun_prop⟩
  proj_zeroSection _ := rfl
  exists_chart := b.exists_chart_comap f

@[simp]
theorem comap_zeroSection_apply_val (y : Y) :
    ((b.comap f).zeroSection y).val = (y, b.zeroSection (f y)) := rfl

@[simp]
theorem comap_proj_apply (z : b.ComapTotal f) : (b.comap f).proj z = z.val.1 := rfl

end Comap

/-- An **equivalence** of microbundles over the same base: a homeomorphism between open
neighbourhoods of the two zero sections which respects the zero sections and the projections. -/
structure Equivalence (b : Microbundle B E F) (b' : Microbundle B E' F) where
  /-- the homeomorphism between neighbourhoods of the zero sections -/
  toOpenPartialHomeomorph : OpenPartialHomeomorph E E'
  /-- the zero section lies in the domain -/
  zeroSection_mem_source : ∀ x, b.zeroSection x ∈ toOpenPartialHomeomorph.source
  /-- the zero section is preserved -/
  map_zeroSection : ∀ x, toOpenPartialHomeomorph (b.zeroSection x) = b'.zeroSection x
  /-- the projection is preserved -/
  proj_map : ∀ z ∈ toOpenPartialHomeomorph.source,
    b'.proj (toOpenPartialHomeomorph z) = b.proj z

namespace Equivalence

variable {b : Microbundle B E F} {b' : Microbundle B E' F} {b'' : Microbundle B E'' F}

variable (b) in
/-- Every microbundle is equivalent to itself. -/
@[expose] protected def refl : Equivalence b b where
  toOpenPartialHomeomorph := OpenPartialHomeomorph.refl E
  zeroSection_mem_source _ := mem_univ _
  map_zeroSection _ := rfl
  proj_map _ _ := rfl

/-- The inverse of an equivalence of microbundles. -/
@[expose] protected def symm (h : Equivalence b b') : Equivalence b' b where
  toOpenPartialHomeomorph := h.toOpenPartialHomeomorph.symm
  zeroSection_mem_source x :=
    h.map_zeroSection x ▸ h.toOpenPartialHomeomorph.map_source (h.zeroSection_mem_source x)
  map_zeroSection x := by
    rw [← h.map_zeroSection, h.toOpenPartialHomeomorph.left_inv (h.zeroSection_mem_source x)]
  proj_map z hz := by
    rw [← h.proj_map _ (h.toOpenPartialHomeomorph.map_target hz),
      h.toOpenPartialHomeomorph.right_inv hz]

/-- The composite of two equivalences of microbundles. -/
@[expose] protected def trans (h : Equivalence b b') (h' : Equivalence b' b'') :
    Equivalence b b'' where
  toOpenPartialHomeomorph := h.toOpenPartialHomeomorph.trans h'.toOpenPartialHomeomorph
  zeroSection_mem_source x := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨h.zeroSection_mem_source x, ?_⟩
    rw [mem_preimage, h.map_zeroSection]
    exact h'.zeroSection_mem_source x
  map_zeroSection x := by
    rw [OpenPartialHomeomorph.trans_apply, h.map_zeroSection, h'.map_zeroSection]
  proj_map z hz := by
    rw [OpenPartialHomeomorph.trans_source] at hz
    rw [OpenPartialHomeomorph.trans_apply, h'.proj_map _ hz.2, h.proj_map _ hz.1]

end Equivalence

end Microbundle

end TauCeti
