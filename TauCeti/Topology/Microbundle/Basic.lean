/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import TauCeti.Topology.Constructions.Basic
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions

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
* `TauCeti.Microbundle.pullback`: the pullback of a microbundle along a continuous map, with
  `pullbackId` and `pullbackComp`.
* `TauCeti.Microbundle.Equivalence`: equivalence of microbundles over the same base, with
  `refl`, `symm`, `trans`, `ofHomeomorph` and `pullback`.

## References

* J. Milnor, *Microbundles, Part I*, Topology 3 (1964), 53–80, §§1–3.
* Ported from `Novikov/TopologicalPontryagin.lean` and `Novikov/Microbundle/Basic.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu.
-/

public section

noncomputable section

open Set Topology

namespace TauCeti

variable {B E E' E'' F : Type*} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace E''] [TopologicalSpace F] [Zero F]

/-- A microbundle over `B` with total space `E` and fibre model `F`: a zero section and a
projection which, near every point of the zero section, are those of the product `B × F`. -/
@[ext]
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
def trivial : Microbundle B (B × F) F where
  zeroSection := ⟨fun b => (b, 0), by fun_prop⟩
  proj := ⟨Prod.fst, continuous_fst⟩
  proj_zeroSection _ := rfl
  exists_chart _ := ⟨OpenPartialHomeomorph.refl _, mem_univ _, fun _ _ => rfl, fun _ _ => rfl⟩

@[simp]
theorem trivial_zeroSection_apply (b : B) : (trivial B F).zeroSection b = (b, 0) := (rfl)

@[simp]
theorem trivial_proj_apply (z : B × F) : (trivial B F).proj z = z.1 := (rfl)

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

section Pullback

variable {Y : Type*} [TopologicalSpace Y] (b : Microbundle B E F) (f : C(Y, B))

/-- Around the zero-section point over `y₀`, the fibre product has a chart to `Y × F` which covers
the projection to `Y` and sends the pulled-back zero section to `Y × {0}`. -/
private theorem exists_chart_pullback (y₀ : Y) :
    ∃ e : OpenPartialHomeomorph ((f : Y → B).Pullback b.proj) (Y × F),
      (⟨(y₀, b.zeroSection (f y₀)), (b.proj_zeroSection _).symm⟩ :
          (f : Y → B).Pullback b.proj) ∈ e.source ∧
      (∀ z ∈ e.source, (e z).1 = z.fst) ∧
        ∀ y, (⟨(y, b.zeroSection (f y)), (b.proj_zeroSection _).symm⟩ :
              (f : Y → B).Pullback b.proj) ∈ e.source →
          e ⟨(y, b.zeroSection (f y)), (b.proj_zeroSection _).symm⟩ = (y, 0) := by
  obtain ⟨e, hx, hp, hs⟩ := b.exists_chart (f y₀)
  -- restrict `id × e` to the fibre product, read in the coordinates `(y, v) ↦ (y, (f y, v))`
  let c := ((OpenPartialHomeomorph.refl Y).prod e).subtypeCoord {p | f p.1 = b.proj p.2}
    ⟨⟨(y₀, b.zeroSection (f y₀)), (b.proj_zeroSection _).symm⟩⟩
    (fun w : Y × F => (w.1, (f w.1, w.2))) (Prod.map id Prod.snd)
    (fun {w} hw => by
      rw [OpenPartialHomeomorph.prod_target] at hw
      simp only [mem_ofPred_eq, OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.refl_symm,
        OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply, id_eq]
      rw [← hp _ (e.map_target hw.2), e.right_inv hw.2])
    (fun {z} hz (hz' : f z.1 = b.proj z.2) => by
      rw [OpenPartialHomeomorph.prod_source] at hz
      rw [OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply]
      exact Prod.ext rfl (Prod.ext (hz'.trans (hp _ hz.2).symm) rfl))
    (fun _ _ => rfl) (by fun_prop) (by fun_prop)
  have happ (z : {p : Y × E | f p.1 = b.proj p.2}) : c z = (z.val.1, (e z.val.2).2) := by
    refine (OpenPartialHomeomorph.subtypeCoord_apply _ _ _ _ _ _ _ _ _ _ z).trans ?_
    simp only [OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply, Prod.map_apply,
      id_eq]
  have hsrc (z : {p : Y × E | f p.1 = b.proj p.2}) : z ∈ c.source ↔ z.val.2 ∈ e.source := by
    refine (Set.ext_iff.mp (OpenPartialHomeomorph.subtypeCoord_source ..) z).trans ?_
    simp only [mem_preimage, OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.refl_source,
      mem_prod, mem_univ, true_and]
  refine ⟨c, (hsrc _).2 hx, fun z _ => congrArg Prod.fst (happ z), fun y hy => ?_⟩
  have h0 : (e (b.zeroSection (f y))).2 = 0 :=
    congrArg Prod.snd (hs (f y) ((hsrc _).1 hy))
  exact (happ _).trans (Prod.ext rfl h0)

/-- The **pullback** of the microbundle `b` along `f`, with total space the fibre product of `f`
and the projection of `b`. -/
def pullback : Microbundle Y ((f : Y → B).Pullback b.proj) F where
  zeroSection := ⟨fun y => ⟨(y, b.zeroSection (f y)), (b.proj_zeroSection _).symm⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  proj := ContinuousMap.pullbackFst f b.proj
  proj_zeroSection _ := congrFun (ContinuousMap.coe_pullbackFst ..) _
  exists_chart y₀ := by
    obtain ⟨e, h₁, h₂, h₃⟩ := b.exists_chart_pullback f y₀
    exact ⟨e, h₁, fun z hz => (h₂ z hz).trans (congrFun (ContinuousMap.coe_pullbackFst ..) z).symm,
      h₃⟩

@[simp]
theorem pullback_zeroSection_apply_val (y : Y) :
    ((b.pullback f).zeroSection y).val = (y, b.zeroSection (f y)) := (rfl)

@[simp]
theorem pullback_proj_apply (z : (f : Y → B).Pullback b.proj) : (b.pullback f).proj z = z.fst :=
  congrFun (ContinuousMap.coe_pullbackFst ..) z

end Pullback

/-- An **equivalence** of microbundles over the same base: a homeomorphism between open
neighbourhoods of the two zero sections which respects the zero sections and the projections. -/
@[ext]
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

/-- A homeomorphism of total spaces respecting zero sections and projections is an
equivalence. -/
def ofHomeomorph (e : E ≃ₜ E') (h0 : ∀ x, e (b.zeroSection x) = b'.zeroSection x)
    (hp : ∀ z, b'.proj (e z) = b.proj z) : Equivalence b b' where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph
  zeroSection_mem_source _ := mem_univ _
  map_zeroSection := h0
  proj_map z _ := hp z

@[simp]
theorem ofHomeomorph_toOpenPartialHomeomorph (e : E ≃ₜ E')
    (h0 : ∀ x, e (b.zeroSection x) = b'.zeroSection x) (hp : ∀ z, b'.proj (e z) = b.proj z) :
    (ofHomeomorph e h0 hp).toOpenPartialHomeomorph = e.toOpenPartialHomeomorph := (rfl)

variable (b) in
/-- Every microbundle is equivalent to itself. -/
protected def refl : Equivalence b b where
  toOpenPartialHomeomorph := OpenPartialHomeomorph.refl E
  zeroSection_mem_source _ := mem_univ _
  map_zeroSection _ := rfl
  proj_map _ _ := rfl

variable (b) in
@[simp]
theorem refl_toOpenPartialHomeomorph :
    (Equivalence.refl b).toOpenPartialHomeomorph = OpenPartialHomeomorph.refl E := (rfl)

/-- The inverse of an equivalence of microbundles. -/
protected def symm (h : Equivalence b b') : Equivalence b' b where
  toOpenPartialHomeomorph := h.toOpenPartialHomeomorph.symm
  zeroSection_mem_source x :=
    h.map_zeroSection x ▸ h.toOpenPartialHomeomorph.map_source (h.zeroSection_mem_source x)
  map_zeroSection x := by
    rw [← h.map_zeroSection, h.toOpenPartialHomeomorph.left_inv (h.zeroSection_mem_source x)]
  proj_map z hz := by
    rw [← h.proj_map _ (h.toOpenPartialHomeomorph.map_target hz),
      h.toOpenPartialHomeomorph.right_inv hz]

@[simp]
theorem symm_toOpenPartialHomeomorph (h : Equivalence b b') :
    h.symm.toOpenPartialHomeomorph = h.toOpenPartialHomeomorph.symm := (rfl)

/-- The composite of two equivalences of microbundles. -/
protected def trans (h : Equivalence b b') (h' : Equivalence b' b'') : Equivalence b b'' where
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

@[simp]
theorem trans_toOpenPartialHomeomorph (h : Equivalence b b') (h' : Equivalence b' b'') :
    (h.trans h').toOpenPartialHomeomorph =
      h.toOpenPartialHomeomorph.trans h'.toOpenPartialHomeomorph := (rfl)

section Pullback

variable {Y : Type*} [TopologicalSpace Y] (h : Equivalence b b') (f : C(Y, B))

/-- `h` applied to the second coordinate of the fibre product, wherever `h` is defined; elsewhere
the value is the zero section, which is irrelevant to the equivalence. -/
private def pullbackMap (w : (f : Y → B).Pullback b.proj) : (f : Y → B).Pullback b'.proj :=
  open Classical in
  if hw : w.snd ∈ h.toOpenPartialHomeomorph.source then
    ⟨(w.fst, h.toOpenPartialHomeomorph w.snd), w.property.trans (h.proj_map _ hw).symm⟩
  else ⟨(w.fst, b'.zeroSection (f w.fst)), (b'.proj_zeroSection _).symm⟩

private theorem pullbackMap_val
    {w : (f : Y → B).Pullback b.proj} (hw : w.snd ∈ h.toOpenPartialHomeomorph.source) :
    (h.pullbackMap f w).val = (w.fst, h.toOpenPartialHomeomorph w.snd) := by
  rw [pullbackMap, dite_eq_left hw]

private theorem continuousOn_pullbackMap :
    ContinuousOn (h.pullbackMap f)
      (Function.Pullback.snd ⁻¹' h.toOpenPartialHomeomorph.source) := by
  have hval : IsInducing (Subtype.val : (f : Y → B).Pullback b'.proj → Y × E') :=
    IsEmbedding.subtypeVal.isInducing
  refine hval.continuousOn_iff.mpr ?_
  refine (Function.Pullback.continuous_fst.continuousOn.prodMk
    (h.toOpenPartialHomeomorph.continuousOn.comp Function.Pullback.continuous_snd.continuousOn
      (mapsTo_preimage _ _))).congr fun w hw => ?_
  exact h.pullbackMap_val f hw

private theorem mapsTo_pullbackMap :
    MapsTo (h.pullbackMap f) (Function.Pullback.snd ⁻¹' h.toOpenPartialHomeomorph.source)
      (Function.Pullback.snd ⁻¹' h.toOpenPartialHomeomorph.target) := fun w hw => by
  rw [mem_preimage, Function.Pullback.snd, h.pullbackMap_val f hw]
  exact h.toOpenPartialHomeomorph.map_source hw

private theorem leftInvOn_pullbackMap :
    LeftInvOn (h.symm.pullbackMap f) (h.pullbackMap f)
      (Function.Pullback.snd ⁻¹' h.toOpenPartialHomeomorph.source) := fun w hw => by
  have h₁ := h.pullbackMap_val f hw
  have h₂ : (h.pullbackMap f w).snd ∈ h.symm.toOpenPartialHomeomorph.source :=
    h.mapsTo_pullbackMap f hw
  refine Subtype.ext ((h.symm.pullbackMap_val f h₂).trans ?_)
  rw [Function.Pullback.fst, Function.Pullback.snd, h₁]
  exact Prod.ext rfl (h.toOpenPartialHomeomorph.left_inv hw)

private theorem zeroSection_snd_mem_source (y : Y) :
    ((b.pullback f).zeroSection y).snd ∈ h.toOpenPartialHomeomorph.source := by
  rw [Function.Pullback.snd, pullback_zeroSection_apply_val]
  exact h.zeroSection_mem_source _

private theorem pullbackMap_zeroSection (y : Y) :
    h.pullbackMap f ((b.pullback f).zeroSection y) = (b'.pullback f).zeroSection y := by
  refine Subtype.ext ((h.pullbackMap_val f (h.zeroSection_snd_mem_source f y)).trans ?_)
  rw [Function.Pullback.fst, Function.Pullback.snd, pullback_zeroSection_apply_val,
    pullback_zeroSection_apply_val, h.map_zeroSection]

/-- Equivalent microbundles have equivalent pullbacks. -/
protected def pullback : Equivalence (b.pullback f) (b'.pullback f) where
  toOpenPartialHomeomorph :=
    { toFun := h.pullbackMap f
      invFun := h.symm.pullbackMap f
      source := Function.Pullback.snd ⁻¹' h.toOpenPartialHomeomorph.source
      target := Function.Pullback.snd ⁻¹' h.toOpenPartialHomeomorph.target
      map_source' := fun _ hw => h.mapsTo_pullbackMap f hw
      map_target' := fun _ hw => h.symm.mapsTo_pullbackMap f hw
      left_inv' := fun _ hw => h.leftInvOn_pullbackMap f hw
      right_inv' := fun _ hw => h.symm.leftInvOn_pullbackMap f hw
      open_source := h.toOpenPartialHomeomorph.open_source.preimage
        Function.Pullback.continuous_snd
      open_target := h.toOpenPartialHomeomorph.open_target.preimage
        Function.Pullback.continuous_snd
      continuousOn_toFun := h.continuousOn_pullbackMap f
      continuousOn_invFun := h.symm.continuousOn_pullbackMap f }
  zeroSection_mem_source := h.zeroSection_snd_mem_source f
  map_zeroSection := h.pullbackMap_zeroSection f
  proj_map w hw := by
    rw [pullback_proj_apply, pullback_proj_apply]
    exact congrArg Prod.fst (h.pullbackMap_val f hw)

@[simp]
theorem pullback_source :
    (h.pullback f).toOpenPartialHomeomorph.source =
      Function.Pullback.snd ⁻¹' h.toOpenPartialHomeomorph.source := (rfl)

@[simp]
theorem pullback_target :
    (h.pullback f).toOpenPartialHomeomorph.target =
      Function.Pullback.snd ⁻¹' h.toOpenPartialHomeomorph.target := (rfl)

theorem pullback_apply_val {w : (f : Y → B).Pullback b.proj}
    (hw : w.snd ∈ h.toOpenPartialHomeomorph.source) :
    ((h.pullback f).toOpenPartialHomeomorph w).val =
      (w.fst, h.toOpenPartialHomeomorph w.snd) :=
  h.pullbackMap_val f hw

end Pullback

end Equivalence

section PullbackLaws

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (b : Microbundle B E F)

/-- The fibre product of the identity and `p` is the source of `p`. -/
private def pullbackIdHomeomorph : (ContinuousMap.id B : B → B).Pullback b.proj ≃ₜ E where
  toFun w := w.snd
  invFun z := ⟨(b.proj z, z), rfl⟩
  left_inv w := Subtype.ext (Prod.ext w.property.symm rfl)
  right_inv _ := rfl
  continuous_toFun := Function.Pullback.continuous_snd
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- Pulling back along the identity does not change a microbundle, up to equivalence. -/
def pullbackId : Equivalence (b.pullback (.id B)) b :=
  .ofHomeomorph b.pullbackIdHomeomorph
    (fun x => congrArg Prod.snd (b.pullback_zeroSection_apply_val (.id B) x))
    fun w => by
      rw [pullback_proj_apply]
      exact w.property.symm

@[simp]
theorem pullbackId_apply (w : (ContinuousMap.id B : B → B).Pullback b.proj) :
    b.pullbackId.toOpenPartialHomeomorph w = w.snd := (rfl)

variable (f : C(Y, B)) (g : C(Z, Y))

/-- Pulling back along `f ∘ g` is pulling back along `f` and then along `g`, on total spaces. -/
private def pullbackCompHomeomorph :
    (f.comp g : Z → B).Pullback b.proj ≃ₜ (g : Z → Y).Pullback (b.pullback f).proj where
  toFun w := ⟨(w.fst, ⟨(g w.fst, w.snd), w.property⟩),
    (b.pullback_proj_apply f ⟨(g w.fst, w.snd), w.property⟩).symm⟩
  invFun w := ⟨(w.fst, w.snd.snd),
    (congrArg f (w.property.trans (b.pullback_proj_apply f w.snd))).trans w.snd.property⟩
  left_inv _ := rfl
  right_inv w := Subtype.ext (Prod.ext rfl (Subtype.ext
    (Prod.ext (w.property.trans (b.pullback_proj_apply f w.snd)) rfl)))
  continuous_toFun := Continuous.subtype_mk (Function.Pullback.continuous_fst.prodMk
    (Continuous.subtype_mk ((g.continuous.comp Function.Pullback.continuous_fst).prodMk
      Function.Pullback.continuous_snd) _)) _
  continuous_invFun := Continuous.subtype_mk (Function.Pullback.continuous_fst.prodMk
    (Function.Pullback.continuous_snd.comp Function.Pullback.continuous_snd)) _

private theorem pullbackCompHomeomorph_val (w : (f.comp g : Z → B).Pullback b.proj) :
    (b.pullbackCompHomeomorph f g w).val.1 = w.fst ∧
      (b.pullbackCompHomeomorph f g w).val.2.val = (g w.fst, w.snd) :=
  ⟨rfl, rfl⟩

/-- Pulling back along a composite is equivalent to pulling back twice. -/
def pullbackComp : Equivalence (b.pullback (f.comp g)) ((b.pullback f).pullback g) :=
  .ofHomeomorph (b.pullbackCompHomeomorph f g)
    (fun z => by
      have h₁ := b.pullback_zeroSection_apply_val (f.comp g) z
      have h := b.pullbackCompHomeomorph_val f g ((b.pullback (f.comp g)).zeroSection z)
      refine Subtype.ext ?_
      rw [(b.pullback f).pullback_zeroSection_apply_val g z]
      refine Prod.ext (h.1.trans (congrArg Prod.fst h₁)) (Subtype.ext (h.2.trans ?_))
      rw [b.pullback_zeroSection_apply_val f (g z)]
      rw [Function.Pullback.fst, Function.Pullback.snd, h₁, ContinuousMap.comp_apply])
    fun w => by
      rw [pullback_proj_apply, pullback_proj_apply]
      exact (b.pullbackCompHomeomorph_val f g w).1

@[simp]
theorem pullbackComp_apply_val (w : (f.comp g : Z → B).Pullback b.proj) :
    ((b.pullbackComp f g).toOpenPartialHomeomorph w).fst = w.fst ∧
      ((b.pullbackComp f g).toOpenPartialHomeomorph w).snd.val = (g w.fst, w.snd) := by
  rw [pullbackComp, Equivalence.ofHomeomorph_toOpenPartialHomeomorph,
    Homeomorph.toOpenPartialHomeomorph_apply]
  exact b.pullbackCompHomeomorph_val f g w

end PullbackLaws

end Microbundle

end TauCeti
