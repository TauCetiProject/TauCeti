/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.Homeomorph.Lemmas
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
  `pullbackId`, `pullbackComp` and `pullbackTrivial`.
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
  have hpApply (w : B × V) : p w = (w.1, (OpenPartialHomeomorph.univBall (0 : V) r).symm w.2) := by
    simp [p]
  have hpsub : p.source ⊆ e.target :=
    hpSource ▸ (prod_mono inter_subset_left hrW).trans hUW
  have htarget : (e.trans p).target = U' ×ˢ univ := by
    rw [OpenPartialHomeomorph.trans_target, ← hpTarget]
    exact inter_eq_left.mpr fun z hz => hpsub (p.map_target hz)
  refine ⟨U', e.trans p, hU', ⟨hxU, hx⟩, htarget, fun z hz => ?_, fun y hy => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source] at hz
    rw [OpenPartialHomeomorph.trans_apply, hpApply]
    exact hp z hz.1
  have hey := hs y hy.2
  refine ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hy.2, ?_⟩
    rw [mem_preimage, hey, hpSource]
    exact ⟨hy, Metric.mem_ball_self hr⟩
  · rw [OpenPartialHomeomorph.trans_apply, hey, hpApply,
      OpenPartialHomeomorph.univBall_symm_apply_center]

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
  -- `Function.Pullback f b.proj` is by definition the subtype of `{p | f p.1 = b.proj p.2}`,
  -- with the same subspace topology, so `c` is a chart on the fibre product.
  let c : OpenPartialHomeomorph ((f : Y → B).Pullback b.proj) (Y × F) :=
    ((OpenPartialHomeomorph.refl Y).prod e).subtypeCoord {p | f p.1 = b.proj p.2}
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
  have happ (z : (f : Y → B).Pullback b.proj) : c z = (z.fst, (e z.snd).2) := by
    refine (OpenPartialHomeomorph.subtypeCoord_apply _ {p : Y × E | f p.1 = b.proj p.2}
      _ _ _ _ _ _ _ _ z).trans ?_
    simp only [OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply, Prod.map_apply,
      id_eq, Function.Pullback.fst, Function.Pullback.snd]
  have hsrc (z : (f : Y → B).Pullback b.proj) : z ∈ c.source ↔ z.snd ∈ e.source := by
    refine (Set.ext_iff.mp
      (OpenPartialHomeomorph.subtypeCoord_source _ {p : Y × E | f p.1 = b.proj p.2}
      _ _ _ _ _ _ _ _) z).trans ?_
    simp only [mem_preimage, OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.refl_source,
      mem_prod, mem_univ, true_and, Function.Pullback.snd]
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
theorem pullback_zeroSection_apply_fst (y : Y) : ((b.pullback f).zeroSection y).fst = y := by
  rw [Function.Pullback.fst, pullback_zeroSection_apply_val]

@[simp]
theorem pullback_zeroSection_apply_snd (y : Y) :
    ((b.pullback f).zeroSection y).snd = b.zeroSection (f y) := by
  rw [Function.Pullback.snd, pullback_zeroSection_apply_val]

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

attribute [simp] zeroSection_mem_source map_zeroSection proj_map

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

variable (b) in
@[simp]
theorem refl_symm : (Equivalence.refl b).symm = Equivalence.refl b := by
  ext1
  rw [symm_toOpenPartialHomeomorph, refl_toOpenPartialHomeomorph,
    OpenPartialHomeomorph.refl_symm]

theorem symm_trans (h : Equivalence b b') (h' : Equivalence b' b'') :
    (h.trans h').symm = h'.symm.trans h.symm := by
  ext1
  rw [symm_toOpenPartialHomeomorph, trans_toOpenPartialHomeomorph,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, trans_toOpenPartialHomeomorph,
    symm_toOpenPartialHomeomorph, symm_toOpenPartialHomeomorph]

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

private theorem pullbackMap_val_of_notMem
    {w : (f : Y → B).Pullback b.proj} (hw : w.snd ∉ h.toOpenPartialHomeomorph.source) :
    (h.pullbackMap f w).val = (w.fst, b'.zeroSection (f w.fst)) := by
  rw [pullbackMap, dite_eq_right hw]

private theorem pullbackMap_fst (w : (f : Y → B).Pullback b.proj) :
    (h.pullbackMap f w).fst = w.fst := by
  by_cases hw : w.snd ∈ h.toOpenPartialHomeomorph.source
  · exact congrArg Prod.fst (h.pullbackMap_val f hw)
  · exact congrArg Prod.fst (h.pullbackMap_val_of_notMem f hw)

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

@[simp]
theorem pullback_apply_val {w : (f : Y → B).Pullback b.proj}
    (hw : w.snd ∈ h.toOpenPartialHomeomorph.source) :
    ((h.pullback f).toOpenPartialHomeomorph w).val =
      (w.fst, h.toOpenPartialHomeomorph w.snd) :=
  h.pullbackMap_val f hw

@[simp]
theorem pullback_apply_fst (w : (f : Y → B).Pullback b.proj) :
    ((h.pullback f).toOpenPartialHomeomorph w).fst = w.fst :=
  h.pullbackMap_fst f w

@[simp]
theorem pullback_apply_snd {w : (f : Y → B).Pullback b.proj}
    (hw : w.snd ∈ h.toOpenPartialHomeomorph.source) :
    ((h.pullback f).toOpenPartialHomeomorph w).snd = h.toOpenPartialHomeomorph w.snd :=
  congrArg Prod.snd (h.pullback_apply_val f hw)

/-- The inverse of a pulled-back equivalence is the pullback of the inverse. -/
@[simp]
theorem pullback_symm : (h.pullback f).symm = h.symm.pullback f :=
  Equivalence.ext (OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) rfl)

private theorem pullbackMap_refl : (Equivalence.refl b).pullbackMap f = id := by
  funext w
  have hw : w.snd ∈ (Equivalence.refl b).toOpenPartialHomeomorph.source := by
    rw [refl_toOpenPartialHomeomorph]
    exact mem_univ _
  refine Subtype.ext (((Equivalence.refl b).pullbackMap_val f hw).trans ?_)
  rw [refl_toOpenPartialHomeomorph, OpenPartialHomeomorph.refl_apply]
  rfl

private theorem pullbackMap_trans (h' : Equivalence b' b'') :
    (h.trans h').pullbackMap f = h'.pullbackMap f ∘ h.pullbackMap f := by
  funext w
  have hsrc : w.snd ∈ (h.trans h').toOpenPartialHomeomorph.source ↔
      w.snd ∈ h.toOpenPartialHomeomorph.source ∧
        h.toOpenPartialHomeomorph w.snd ∈ h'.toOpenPartialHomeomorph.source := by
    rw [trans_toOpenPartialHomeomorph, OpenPartialHomeomorph.trans_source, mem_inter_iff,
      mem_preimage]
  have hfst : (h.pullbackMap f w).fst = w.fst := h.pullbackMap_fst f w
  refine Subtype.ext ?_
  by_cases hw : w.snd ∈ h.toOpenPartialHomeomorph.source
  · have hsnd : (h.pullbackMap f w).snd = h.toOpenPartialHomeomorph w.snd :=
      congrArg Prod.snd (h.pullbackMap_val f hw)
    by_cases hw' : h.toOpenPartialHomeomorph w.snd ∈ h'.toOpenPartialHomeomorph.source
    · rw [(h.trans h').pullbackMap_val f (hsrc.2 ⟨hw, hw'⟩), Function.comp_apply,
        h'.pullbackMap_val f (hsnd ▸ hw'), hfst, hsnd, trans_toOpenPartialHomeomorph,
        OpenPartialHomeomorph.trans_apply]
    · rw [(h.trans h').pullbackMap_val_of_notMem f (fun h₁ => hw' (hsrc.1 h₁).2),
        Function.comp_apply, h'.pullbackMap_val_of_notMem f (hsnd ▸ hw'), hfst]
  · have hsnd : (h.pullbackMap f w).snd = b'.zeroSection (f w.fst) :=
      congrArg Prod.snd (h.pullbackMap_val_of_notMem f hw)
    have hmem : (h.pullbackMap f w).snd ∈ h'.toOpenPartialHomeomorph.source :=
      hsnd ▸ h'.zeroSection_mem_source _
    rw [(h.trans h').pullbackMap_val_of_notMem f (fun h₁ => hw (hsrc.1 h₁).1),
      Function.comp_apply, h'.pullbackMap_val f hmem, hfst, hsnd, h'.map_zeroSection]

@[simp]
theorem pullback_refl : (Equivalence.refl b).pullback f = Equivalence.refl (b.pullback f) := by
  refine Equivalence.ext (OpenPartialHomeomorph.ext _ _ (fun w => ?_) (fun w => ?_) ?_)
  · exact congrFun (pullbackMap_refl (b := b) f) w
  · change (Equivalence.refl b).symm.pullbackMap f w = _
    rw [refl_symm, pullbackMap_refl, refl_toOpenPartialHomeomorph,
      OpenPartialHomeomorph.refl_symm]
    rfl
  · rw [pullback_source, refl_toOpenPartialHomeomorph, refl_toOpenPartialHomeomorph]
    rfl

@[simp]
theorem pullback_trans (h' : Equivalence b' b'') :
    (h.trans h').pullback f = (h.pullback f).trans (h'.pullback f) := by
  refine Equivalence.ext (OpenPartialHomeomorph.ext _ _ (fun w => ?_) (fun w => ?_) ?_)
  · exact congrFun (h.pullbackMap_trans f h') w
  · -- the inverse of the pullback of `h` is by construction the pullback map of `h.symm`
    change (h.trans h').symm.pullbackMap f w = h.symm.pullbackMap f (h'.symm.pullbackMap f w)
    rw [symm_trans, pullbackMap_trans, Function.comp_apply]
  · ext w
    rw [pullback_source, trans_toOpenPartialHomeomorph, trans_toOpenPartialHomeomorph,
      OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source, pullback_source]
    simp only [mem_preimage, mem_inter_iff, pullback_source]
    refine and_congr_right fun hw => ?_
    rw [h.pullback_apply_snd f hw]

end Pullback

end Equivalence

section PullbackLaws

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (b : Microbundle B E F)

/-- The fibre product of the identity and the projection of `b` is the total space of `b`. -/
private def pullbackIdHomeomorph : (ContinuousMap.id B : B → B).Pullback b.proj ≃ₜ E :=
  (Homeomorph.pullbackComm _ _).trans (Homeomorph.pullbackId b.proj)

private theorem pullbackIdHomeomorph_apply (w : (ContinuousMap.id B : B → B).Pullback b.proj) :
    b.pullbackIdHomeomorph w = w.snd := by
  rw [pullbackIdHomeomorph, Homeomorph.trans_apply, Homeomorph.pullbackId_apply,
    Homeomorph.coe_pullbackComm_apply]
  rfl

private theorem pullbackIdHomeomorph_symm_apply_val (z : E) :
    (b.pullbackIdHomeomorph.symm z).val = (b.proj z, z) := by
  rw [pullbackIdHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.pullbackComm_symm,
    Homeomorph.coe_pullbackComm_apply, Homeomorph.coe_pullbackId_symm_apply, Prod.swap_prod_mk]

/-- Pulling back along the identity does not change a microbundle, up to equivalence. -/
def pullbackId : Equivalence (b.pullback (.id B)) b :=
  .ofHomeomorph b.pullbackIdHomeomorph
    (fun x => by rw [pullbackIdHomeomorph_apply, pullback_zeroSection_apply_snd,
      ContinuousMap.id_apply])
    fun w => by
      rw [pullback_proj_apply, pullbackIdHomeomorph_apply]
      exact w.property.symm

private theorem pullbackId_toOpenPartialHomeomorph :
    b.pullbackId.toOpenPartialHomeomorph = b.pullbackIdHomeomorph.toOpenPartialHomeomorph := by
  rw [pullbackId, Equivalence.ofHomeomorph_toOpenPartialHomeomorph]

@[simp]
theorem pullbackId_apply (w : (ContinuousMap.id B : B → B).Pullback b.proj) :
    b.pullbackId.toOpenPartialHomeomorph w = w.snd := by
  rw [pullbackId_toOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_apply,
    pullbackIdHomeomorph_apply]

@[simp]
theorem pullbackId_symm_apply_val (z : E) :
    (b.pullbackId.toOpenPartialHomeomorph.symm z).val = (b.proj z, z) := by
  rw [pullbackId_toOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_symm_apply,
    pullbackIdHomeomorph_symm_apply_val]

@[simp]
theorem pullbackId_source : b.pullbackId.toOpenPartialHomeomorph.source = univ := by
  rw [pullbackId_toOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_source]

@[simp]
theorem pullbackId_target : b.pullbackId.toOpenPartialHomeomorph.target = univ := by
  rw [pullbackId_toOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_target]

variable (f : C(Y, B)) (g : C(Z, Y))

/-- The projection of the pullback of `b` is the first projection of the fibre product. -/
private theorem coe_pullback_proj :
    ⇑(b.pullback f).proj = ⇑(ContinuousMap.pullbackFst f b.proj) :=
  funext fun z => by rw [pullback_proj_apply, ContinuousMap.coe_pullbackFst]

/-- Pulling back along `f ∘ g` is pulling back along `f` and then along `g`, on total spaces. -/
private def pullbackCompHomeomorph :
    (f.comp g : Z → B).Pullback b.proj ≃ₜ (g : Z → Y).Pullback (b.pullback f).proj :=
  (Homeomorph.pullbackComp f g b.proj).trans
    (Homeomorph.setCongr
      (s := {p : Z × (f : Y → B).Pullback b.proj |
        g p.1 = ContinuousMap.pullbackFst f b.proj p.2})
      (t := {p | g p.1 = (b.pullback f).proj p.2}) (by rw [coe_pullback_proj]))

private theorem pullbackCompHomeomorph_val (w : (f.comp g : Z → B).Pullback b.proj) :
    (b.pullbackCompHomeomorph f g w).val = (Homeomorph.pullbackComp f g b.proj w).val := by
  rw [pullbackCompHomeomorph, Homeomorph.trans_apply]
  rfl

private theorem pullbackCompHomeomorph_symm_apply_val
    (w : (g : Z → Y).Pullback (b.pullback f).proj) :
    ((b.pullbackCompHomeomorph f g).symm w).val = (w.fst, w.snd.snd) := by
  rw [pullbackCompHomeomorph, Homeomorph.symm_trans_apply]
  exact Homeomorph.pullbackComp_symm_apply_val ..

private theorem pullbackCompHomeomorph_fst_snd (w : (f.comp g : Z → B).Pullback b.proj) :
    (b.pullbackCompHomeomorph f g w).val.1 = w.fst ∧
      (b.pullbackCompHomeomorph f g w).val.2.val = (g w.fst, w.snd) := by
  rw [pullbackCompHomeomorph_val]
  exact ⟨Homeomorph.pullbackComp_apply_fst f g b.proj w,
    Homeomorph.pullbackComp_apply_snd_val f g b.proj w⟩

/-- Pulling back along a composite is equivalent to pulling back twice. -/
def pullbackComp : Equivalence (b.pullback (f.comp g)) ((b.pullback f).pullback g) :=
  .ofHomeomorph (b.pullbackCompHomeomorph f g)
    (fun z => by
      have h := b.pullbackCompHomeomorph_fst_snd f g ((b.pullback (f.comp g)).zeroSection z)
      refine Subtype.ext ?_
      rw [(b.pullback f).pullback_zeroSection_apply_val g z]
      refine Prod.ext (h.1.trans (pullback_zeroSection_apply_fst b (f.comp g) z))
        (Subtype.ext (h.2.trans ?_))
      rw [b.pullback_zeroSection_apply_val f (g z), pullback_zeroSection_apply_fst,
        pullback_zeroSection_apply_snd, ContinuousMap.comp_apply])
    fun w => by
      rw [pullback_proj_apply, pullback_proj_apply]
      exact (b.pullbackCompHomeomorph_fst_snd f g w).1

private theorem pullbackComp_toOpenPartialHomeomorph :
    (b.pullbackComp f g).toOpenPartialHomeomorph =
      (b.pullbackCompHomeomorph f g).toOpenPartialHomeomorph := by
  rw [pullbackComp, Equivalence.ofHomeomorph_toOpenPartialHomeomorph]

@[simp]
theorem pullbackComp_apply_val (w : (f.comp g : Z → B).Pullback b.proj) :
    ((b.pullbackComp f g).toOpenPartialHomeomorph w).fst = w.fst ∧
      ((b.pullbackComp f g).toOpenPartialHomeomorph w).snd.val = (g w.fst, w.snd) := by
  rw [pullbackComp_toOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_apply]
  exact b.pullbackCompHomeomorph_fst_snd f g w

@[simp]
theorem pullbackComp_symm_apply_val (w : (g : Z → Y).Pullback (b.pullback f).proj) :
    ((b.pullbackComp f g).toOpenPartialHomeomorph.symm w).val = (w.fst, w.snd.snd) := by
  rw [pullbackComp_toOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_symm_apply,
    pullbackCompHomeomorph_symm_apply_val]

@[simp]
theorem pullbackComp_source : (b.pullbackComp f g).toOpenPartialHomeomorph.source = univ := by
  rw [pullbackComp_toOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_source]

@[simp]
theorem pullbackComp_target : (b.pullbackComp f g).toOpenPartialHomeomorph.target = univ := by
  rw [pullbackComp_toOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_target]

/-- The fibre product of `f` with the product `B × F` is `Y × F`. -/
private def pullbackTrivialHomeomorph : (f : Y → B).Pullback (trivial B F).proj ≃ₜ Y × F where
  toFun w := (w.fst, w.snd.2)
  invFun z := ⟨(z.1, (f z.1, z.2)), (trivial_proj_apply (f z.1, z.2)).symm⟩
  left_inv w := Subtype.ext (Prod.ext rfl
    (Prod.ext (w.property.trans (trivial_proj_apply w.snd)) rfl))
  right_inv _ := rfl
  continuous_toFun := Function.Pullback.continuous_fst.prodMk
    (continuous_snd.comp Function.Pullback.continuous_snd)
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

private theorem pullbackTrivialHomeomorph_apply (w : (f : Y → B).Pullback (trivial B F).proj) :
    pullbackTrivialHomeomorph (F := F) f w = (w.fst, w.snd.2) :=
  (rfl)

private theorem pullbackTrivialHomeomorph_symm_apply_val (z : Y × F) :
    ((pullbackTrivialHomeomorph (F := F) f).symm z).val = (z.1, (f z.1, z.2)) :=
  (rfl)

/-- The pullback of a product microbundle is a product microbundle. -/
def pullbackTrivial : Equivalence ((trivial B F).pullback f) (trivial Y F) :=
  .ofHomeomorph (pullbackTrivialHomeomorph f)
    (fun y => by
      rw [pullbackTrivialHomeomorph_apply, pullback_zeroSection_apply_fst,
        pullback_zeroSection_apply_snd, trivial_zeroSection_apply, trivial_zeroSection_apply])
    fun w => by
      rw [trivial_proj_apply, pullback_proj_apply, pullbackTrivialHomeomorph_apply]

private theorem pullbackTrivial_toOpenPartialHomeomorph :
    (pullbackTrivial (F := F) f).toOpenPartialHomeomorph =
      (pullbackTrivialHomeomorph f).toOpenPartialHomeomorph := by
  rw [pullbackTrivial, Equivalence.ofHomeomorph_toOpenPartialHomeomorph]

@[simp]
theorem pullbackTrivial_apply (w : (f : Y → B).Pullback (trivial B F).proj) :
    (pullbackTrivial f).toOpenPartialHomeomorph w = (w.fst, w.snd.2) := by
  rw [pullbackTrivial_toOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_apply,
    pullbackTrivialHomeomorph_apply]

@[simp]
theorem pullbackTrivial_symm_apply_val (z : Y × F) :
    ((pullbackTrivial f).toOpenPartialHomeomorph.symm z).val = (z.1, (f z.1, z.2)) := by
  rw [pullbackTrivial_toOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_symm_apply,
    pullbackTrivialHomeomorph_symm_apply_val]

@[simp]
theorem pullbackTrivial_source :
    (pullbackTrivial (F := F) f).toOpenPartialHomeomorph.source = univ := by
  rw [pullbackTrivial_toOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_source]

@[simp]
theorem pullbackTrivial_target :
    (pullbackTrivial (F := F) f).toOpenPartialHomeomorph.target = univ := by
  rw [pullbackTrivial_toOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_target]

end PullbackLaws

end Microbundle

end TauCeti
