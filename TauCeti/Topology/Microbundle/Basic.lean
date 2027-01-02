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
  `refl`, `symm`, `trans`, `ofHomeomorph`, `ofOpenPartialHomeomorph` and `pullback`.
* `TauCeti.Microbundle.Equivalence.GermEq`: two equivalences agree near the zero section.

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

/-- The two coordinates of a point of a fibre product over `B` lie over the same point. -/
private theorem apply_fst_eq_proj_snd {p : C(E, B)} {f : C(Y, B)} (w : (f : Y → B).Pullback p) :
    f w.fst = p w.snd :=
  w.property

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
neighbourhoods of the two zero sections which respects the zero sections and the projections.
Outside these neighbourhoods both maps take the value on the zero section over the same base point,
so that an equivalence is determined by its neighbourhood and its values there
(`Equivalence.ext`). -/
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
  /-- outside the source the map takes the value on the zero section -/
  map_of_notMem_source : ∀ z ∉ toOpenPartialHomeomorph.source,
    toOpenPartialHomeomorph z = b'.zeroSection (b.proj z)
  /-- outside the target the inverse takes the value on the zero section -/
  symm_of_notMem_target : ∀ w ∉ toOpenPartialHomeomorph.target,
    toOpenPartialHomeomorph.symm w = b.zeroSection (b'.proj w)

namespace Equivalence

variable {b : Microbundle B E F} {b' : Microbundle B E' F} {b'' : Microbundle B E'' F}

attribute [simp] zeroSection_mem_source map_zeroSection

/-- An equivalence preserves the projection everywhere, also off its source, where it takes the
value on the zero section. -/
@[simp]
theorem proj_apply (h : Equivalence b b') (z : E) :
    b'.proj (h.toOpenPartialHomeomorph z) = b.proj z := by
  by_cases hz : z ∈ h.toOpenPartialHomeomorph.source
  · exact h.proj_map z hz
  rw [h.map_of_notMem_source z hz, b'.proj_zeroSection]

/-- An equivalence is determined by its underlying open partial homeomorphism. -/
theorem toOpenPartialHomeomorph_injective :
    Function.Injective (toOpenPartialHomeomorph : Equivalence b b' → OpenPartialHomeomorph E E') :=
  fun h h' heq => by
    cases h
    cases h'
    subst heq
    rfl

/-- Two equivalences are equal if they have the same source and agree on it. -/
@[ext (iff := false)]
protected theorem ext {h h' : Equivalence b b'}
    (hsource : h.toOpenPartialHomeomorph.source = h'.toOpenPartialHomeomorph.source)
    (heq : EqOn h.toOpenPartialHomeomorph h'.toOpenPartialHomeomorph
      h.toOpenPartialHomeomorph.source) : h = h' := by
  have hfun (z : E) : h.toOpenPartialHomeomorph z = h'.toOpenPartialHomeomorph z := by
    by_cases hz : z ∈ h.toOpenPartialHomeomorph.source
    · exact heq hz
    · rw [h.map_of_notMem_source z hz, h'.map_of_notMem_source z (hsource ▸ hz)]
  have htarget : h.toOpenPartialHomeomorph.target = h'.toOpenPartialHomeomorph.target := by
    rw [← h.toOpenPartialHomeomorph.image_source_eq_target,
      ← h'.toOpenPartialHomeomorph.image_source_eq_target, ← hsource, heq.image_eq]
  refine toOpenPartialHomeomorph_injective
    (OpenPartialHomeomorph.ext _ _ hfun (fun w => ?_) hsource)
  by_cases hw : w ∈ h.toOpenPartialHomeomorph.target
  · have hmem : h.toOpenPartialHomeomorph.symm w ∈ h'.toOpenPartialHomeomorph.source :=
      hsource ▸ h.toOpenPartialHomeomorph.map_target hw
    have hinv := h'.toOpenPartialHomeomorph.left_inv hmem
    rwa [← hfun, h.toOpenPartialHomeomorph.right_inv hw, eq_comm] at hinv
  · rw [h.symm_of_notMem_target w hw, h'.symm_of_notMem_target w (htarget ▸ hw)]

/-- A homeomorphism of total spaces respecting zero sections and projections is an
equivalence. -/
def ofHomeomorph (e : E ≃ₜ E') (h0 : ∀ x, e (b.zeroSection x) = b'.zeroSection x)
    (hp : ∀ z, b'.proj (e z) = b.proj z) : Equivalence b b' where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph
  zeroSection_mem_source _ := mem_univ _
  map_zeroSection := h0
  proj_map z _ := hp z
  map_of_notMem_source z hz := (hz (mem_univ z)).elim
  symm_of_notMem_target w hw := (hw (mem_univ w)).elim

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
  map_of_notMem_source z hz := (hz (mem_univ z)).elim
  symm_of_notMem_target w hw := (hw (mem_univ w)).elim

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
  map_of_notMem_source := h.symm_of_notMem_target
  symm_of_notMem_target := h.map_of_notMem_source

@[simp]
theorem symm_toOpenPartialHomeomorph (h : Equivalence b b') :
    h.symm.toOpenPartialHomeomorph = h.toOpenPartialHomeomorph.symm := (rfl)

private theorem trans_map_of_notMem (h : Equivalence b b') (h' : Equivalence b' b'') (z : E)
    (hz : z ∉ (h.toOpenPartialHomeomorph.trans h'.toOpenPartialHomeomorph).source) :
    (h.toOpenPartialHomeomorph.trans h'.toOpenPartialHomeomorph) z =
      b''.zeroSection (b.proj z) := by
  rw [OpenPartialHomeomorph.trans_apply]
  by_cases h₁ : z ∈ h.toOpenPartialHomeomorph.source
  · have h₂ : h.toOpenPartialHomeomorph z ∉ h'.toOpenPartialHomeomorph.source := fun h₂ =>
      hz (by rw [OpenPartialHomeomorph.trans_source]; exact ⟨h₁, h₂⟩)
    rw [h'.map_of_notMem_source _ h₂, h.proj_map _ h₁]
  · rw [h.map_of_notMem_source _ h₁, h'.map_zeroSection]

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
  map_of_notMem_source := trans_map_of_notMem h h'
  symm_of_notMem_target w hw := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    refine trans_map_of_notMem h'.symm h.symm w fun hmem => hw ?_
    rw [← OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    exact hmem

@[simp]
theorem trans_toOpenPartialHomeomorph (h : Equivalence b b') (h' : Equivalence b' b'') :
    (h.trans h').toOpenPartialHomeomorph =
      h.toOpenPartialHomeomorph.trans h'.toOpenPartialHomeomorph := (rfl)

variable (b) in
@[simp]
theorem refl_symm : (Equivalence.refl b).symm = Equivalence.refl b :=
  toOpenPartialHomeomorph_injective <| by
    rw [symm_toOpenPartialHomeomorph, refl_toOpenPartialHomeomorph,
      OpenPartialHomeomorph.refl_symm]

@[simp]
theorem symm_symm (h : Equivalence b b') : h.symm.symm = h :=
  toOpenPartialHomeomorph_injective <| by
    rw [symm_toOpenPartialHomeomorph, symm_toOpenPartialHomeomorph,
      OpenPartialHomeomorph.symm_symm]

@[simp]
theorem refl_trans (h : Equivalence b b') : (Equivalence.refl b).trans h = h :=
  toOpenPartialHomeomorph_injective <| by
    rw [trans_toOpenPartialHomeomorph, refl_toOpenPartialHomeomorph,
      OpenPartialHomeomorph.refl_trans]

@[simp]
theorem trans_refl (h : Equivalence b b') : h.trans (Equivalence.refl b') = h :=
  toOpenPartialHomeomorph_injective <| by
    rw [trans_toOpenPartialHomeomorph, refl_toOpenPartialHomeomorph,
      OpenPartialHomeomorph.trans_refl]

theorem trans_assoc {G : Type*} [TopologicalSpace G] {c : Microbundle B G F}
    (h : Equivalence b b') (h' : Equivalence b' b'') (h'' : Equivalence b'' c) :
    (h.trans h').trans h'' = h.trans (h'.trans h'') :=
  toOpenPartialHomeomorph_injective <| by
    simp only [trans_toOpenPartialHomeomorph, OpenPartialHomeomorph.trans_assoc]

/-- Composing with the inverse gives the identity on the source. It is not `refl` unless the
source is everything. -/
theorem self_trans_symm_source (h : Equivalence b b') :
    (h.trans h.symm).toOpenPartialHomeomorph.source = h.toOpenPartialHomeomorph.source := by
  rw [trans_toOpenPartialHomeomorph, symm_toOpenPartialHomeomorph,
    h.toOpenPartialHomeomorph.self_trans_symm.source_eq, OpenPartialHomeomorph.ofSet_source]

theorem self_trans_symm_apply (h : Equivalence b b') {z : E}
    (hz : z ∈ h.toOpenPartialHomeomorph.source) :
    (h.trans h.symm).toOpenPartialHomeomorph z = z := by
  rw [trans_toOpenPartialHomeomorph, symm_toOpenPartialHomeomorph,
    OpenPartialHomeomorph.trans_apply, h.toOpenPartialHomeomorph.left_inv hz]

/-- Composing the inverse with the equivalence gives the identity on the target. -/
theorem symm_trans_self_source (h : Equivalence b b') :
    (h.symm.trans h).toOpenPartialHomeomorph.source = h.toOpenPartialHomeomorph.target := by
  have h₁ := h.symm.self_trans_symm_source
  rwa [symm_symm, symm_toOpenPartialHomeomorph, OpenPartialHomeomorph.symm_source] at h₁

theorem symm_trans_self_apply (h : Equivalence b b') {w : E'}
    (hw : w ∈ h.toOpenPartialHomeomorph.target) :
    (h.symm.trans h).toOpenPartialHomeomorph w = w := by
  rw [trans_toOpenPartialHomeomorph, symm_toOpenPartialHomeomorph,
    OpenPartialHomeomorph.trans_apply, h.toOpenPartialHomeomorph.right_inv hw]

theorem symm_trans (h : Equivalence b b') (h' : Equivalence b' b'') :
    (h.trans h').symm = h'.symm.trans h.symm :=
  toOpenPartialHomeomorph_injective <| by
    simp [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]

@[simp]
theorem zeroSection_mem_target (h : Equivalence b b') (x : B) :
    b'.zeroSection x ∈ h.toOpenPartialHomeomorph.target :=
  h.symm.zeroSection_mem_source x

@[simp]
theorem symm_map_zeroSection (h : Equivalence b b') (x : B) :
    h.toOpenPartialHomeomorph.symm (b'.zeroSection x) = b.zeroSection x :=
  h.symm.map_zeroSection x

/-- The inverse of an equivalence preserves the projection everywhere. -/
@[simp]
theorem proj_symm_apply (h : Equivalence b b') (w : E') :
    b.proj (h.toOpenPartialHomeomorph.symm w) = b'.proj w :=
  h.symm.proj_apply w

/-! ### Agreement near the zero section -/

/-- Two equivalences of microbundles define the same germ: they agree near the zero section. -/
def GermEq (h h' : Equivalence b b') : Prop :=
  h.toOpenPartialHomeomorph =ᶠ[𝓝ˢ (range b.zeroSection)] h'.toOpenPartialHomeomorph

theorem germEq_iff {h h' : Equivalence b b'} : h.GermEq h' ↔
    h.toOpenPartialHomeomorph =ᶠ[𝓝ˢ (range b.zeroSection)] h'.toOpenPartialHomeomorph :=
  (Iff.rfl)

/-- Two equivalences have the same germ exactly when they agree on some open neighbourhood of the
zero section. -/
theorem germEq_iff_exists_eqOn {h h' : Equivalence b b'} : h.GermEq h' ↔
    ∃ U : Set E, IsOpen U ∧ (∀ x, b.zeroSection x ∈ U) ∧
      EqOn h.toOpenPartialHomeomorph h'.toOpenPartialHomeomorph U := by
  simp only [germEq_iff, Filter.EventuallyEq, eventually_nhdsSet_iff_exists, range_subset_iff,
    EqOn]

namespace GermEq

variable {h h' h'' : Equivalence b b'}

variable (h) in
protected theorem refl : h.GermEq h := germEq_iff.2 (Filter.EventuallyEq.refl _ _)

protected theorem symm (hh : h.GermEq h') : h'.GermEq h :=
  germEq_iff.2 (germEq_iff.1 hh).symm

protected theorem trans (hh : h.GermEq h') (hh' : h'.GermEq h'') : h.GermEq h'' :=
  germEq_iff.2 ((germEq_iff.1 hh).trans (germEq_iff.1 hh'))

/-- Equivalences with the same germ have inverses with the same germ. -/
theorem congr_symm (hh : h.GermEq h') : h.symm.GermEq h'.symm := by
  obtain ⟨U, hU, h0, heq⟩ := germEq_iff_exists_eqOn.1 hh
  set e := h.toOpenPartialHomeomorph with he
  set e' := h'.toOpenPartialHomeomorph with he'
  have hW : IsOpen (U ∩ e.source ∩ e'.source) := (hU.inter e.open_source).inter e'.open_source
  refine germEq_iff_exists_eqOn.2 ⟨e '' (U ∩ e.source ∩ e'.source),
    e.isOpen_image_of_subset_source hW (inter_subset_left.trans inter_subset_right),
    fun x => ⟨b.zeroSection x, ⟨⟨h0 x, h.zeroSection_mem_source x⟩, h'.zeroSection_mem_source x⟩,
      h.map_zeroSection x⟩, ?_⟩
  rintro w ⟨z, hz, rfl⟩
  rw [symm_toOpenPartialHomeomorph, symm_toOpenPartialHomeomorph, ← he, ← he',
    e.left_inv hz.1.2, heq hz.1.1, e'.left_inv hz.2]

/-- Composition respects having the same germ. -/
theorem congr_trans {k k' : Equivalence b' b''} (hh : h.GermEq h') (hk : k.GermEq k') :
    (h.trans k).GermEq (h'.trans k') := by
  obtain ⟨U, hU, h0, heq⟩ := germEq_iff_exists_eqOn.1 hh
  obtain ⟨V, hV, k0, keq⟩ := germEq_iff_exists_eqOn.1 hk
  set e := h.toOpenPartialHomeomorph with he
  refine germEq_iff_exists_eqOn.2 ⟨U ∩ (e.source ∩ e ⁻¹' V),
    hU.inter (e.isOpen_inter_preimage hV), fun x => ⟨h0 x, h.zeroSection_mem_source x, ?_⟩,
    fun z hz => ?_⟩
  · rw [mem_preimage, h.map_zeroSection]
    exact k0 x
  rw [trans_toOpenPartialHomeomorph, trans_toOpenPartialHomeomorph,
    OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply, ← he, ← heq hz.1]
  exact keq hz.2.2

end GermEq

/-- Composing an equivalence with its inverse has the germ of the identity. -/
theorem germEq_self_trans_symm (h : Equivalence b b') :
    (h.trans h.symm).GermEq (Equivalence.refl b) :=
  germEq_iff_exists_eqOn.2 ⟨h.toOpenPartialHomeomorph.source,
    h.toOpenPartialHomeomorph.open_source, h.zeroSection_mem_source, fun z hz => by
      rw [h.self_trans_symm_apply hz, refl_toOpenPartialHomeomorph,
        OpenPartialHomeomorph.refl_apply, id_eq]⟩

/-- Composing the inverse of an equivalence with it has the germ of the identity. -/
theorem germEq_symm_trans_self (h : Equivalence b b') :
    (h.symm.trans h).GermEq (Equivalence.refl b') := by
  have h₁ := h.symm.germEq_self_trans_symm
  rwa [symm_symm] at h₁

/-- An open partial homeomorphism whose source contains the zero section and which respects zero
sections and projections on it defines an equivalence. Its values and those of its inverse outside
the source and target are replaced by values on the zero section. -/
def ofOpenPartialHomeomorph (e : OpenPartialHomeomorph E E')
    (h0 : ∀ x, b.zeroSection x ∈ e.source) (hz : ∀ x, e (b.zeroSection x) = b'.zeroSection x)
    (hp : ∀ z ∈ e.source, b'.proj (e z) = b.proj z) : Equivalence b b' :=
  open Classical in
  { toOpenPartialHomeomorph :=
      { toFun := fun z => if z ∈ e.source then e z else b'.zeroSection (b.proj z)
        invFun := fun w => if w ∈ e.target then e.symm w else b.zeroSection (b'.proj w)
        source := e.source
        target := e.target
        map_source' := fun z h => by
          rw [ite_eq_left h]
          exact e.map_source h
        map_target' := fun w h => by
          rw [ite_eq_left h]
          exact e.map_target h
        left_inv' := fun z h => by
          rw [ite_eq_left h, ite_eq_left (e.map_source h), e.left_inv h]
        right_inv' := fun w h => by
          rw [ite_eq_left h, ite_eq_left (e.map_target h), e.right_inv h]
        open_source := e.open_source
        open_target := e.open_target
        continuousOn_toFun := e.continuousOn.congr fun _ h => ite_eq_left h
        continuousOn_invFun := e.continuousOn_symm.congr fun _ h => ite_eq_left h }
    zeroSection_mem_source := h0
    map_zeroSection := fun x => (ite_eq_left (h0 x)).trans (hz x)
    proj_map := fun z h => (congrArg b'.proj (ite_eq_left h)).trans (hp z h)
    map_of_notMem_source := fun _ h => ite_eq_right h
    symm_of_notMem_target := fun _ h => ite_eq_right h }

section OfOpenPartialHomeomorph

variable (e : OpenPartialHomeomorph E E') (h0 : ∀ x, b.zeroSection x ∈ e.source)
  (hz : ∀ x, e (b.zeroSection x) = b'.zeroSection x)
  (hp : ∀ z ∈ e.source, b'.proj (e z) = b.proj z)

@[simp]
theorem ofOpenPartialHomeomorph_source :
    (ofOpenPartialHomeomorph e h0 hz hp).toOpenPartialHomeomorph.source = e.source := (rfl)

@[simp]
theorem ofOpenPartialHomeomorph_target :
    (ofOpenPartialHomeomorph e h0 hz hp).toOpenPartialHomeomorph.target = e.target := (rfl)

@[simp]
theorem ofOpenPartialHomeomorph_apply {z : E} (h : z ∈ e.source) :
    (ofOpenPartialHomeomorph e h0 hz hp).toOpenPartialHomeomorph z = e z := by
  classical
  exact ite_eq_left h

@[simp]
theorem ofOpenPartialHomeomorph_symm_apply {w : E'} (h : w ∈ e.target) :
    (ofOpenPartialHomeomorph e h0 hz hp).toOpenPartialHomeomorph.symm w = e.symm w := by
  classical
  exact ite_eq_left h

end OfOpenPartialHomeomorph

section Pullback

variable {Y : Type*} [TopologicalSpace Y] (h : Equivalence b b') (f : C(Y, B))

/-- `h` applied to the second coordinate of the fibre product. -/
private def pullbackMap (w : (f : Y → B).Pullback b.proj) : (f : Y → B).Pullback b'.proj :=
  ⟨(w.fst, h.toOpenPartialHomeomorph w.snd),
    (apply_fst_eq_proj_snd w).trans (h.proj_apply _).symm⟩

private theorem pullbackMap_val (w : (f : Y → B).Pullback b.proj) :
    (h.pullbackMap f w).val = (w.fst, h.toOpenPartialHomeomorph w.snd) :=
  (rfl)

private theorem pullbackMap_fst (w : (f : Y → B).Pullback b.proj) :
    (h.pullbackMap f w).fst = w.fst :=
  (rfl)

private theorem pullbackMap_of_notMem {w : (f : Y → B).Pullback b.proj}
    (hw : w.snd ∉ h.toOpenPartialHomeomorph.source) :
    h.pullbackMap f w = (b'.pullback f).zeroSection ((b.pullback f).proj w) := by
  refine Subtype.ext ?_
  rw [pullbackMap_val, pullback_proj_apply, pullback_zeroSection_apply_val,
    h.map_of_notMem_source _ hw, ← apply_fst_eq_proj_snd w]

private theorem continuousOn_pullbackMap :
    ContinuousOn (h.pullbackMap f)
      (Function.Pullback.snd ⁻¹' h.toOpenPartialHomeomorph.source) := by
  have hval : IsInducing (Subtype.val : (f : Y → B).Pullback b'.proj → Y × E') :=
    IsEmbedding.subtypeVal.isInducing
  refine hval.continuousOn_iff.mpr ?_
  refine (Function.Pullback.continuous_fst.continuousOn.prodMk
    (h.toOpenPartialHomeomorph.continuousOn.comp Function.Pullback.continuous_snd.continuousOn
      (mapsTo_preimage _ _))).congr fun w _ => ?_
  exact h.pullbackMap_val f w

private theorem mapsTo_pullbackMap :
    MapsTo (h.pullbackMap f) (Function.Pullback.snd ⁻¹' h.toOpenPartialHomeomorph.source)
      (Function.Pullback.snd ⁻¹' h.toOpenPartialHomeomorph.target) := fun w hw => by
  rw [mem_preimage, Function.Pullback.snd, h.pullbackMap_val]
  exact h.toOpenPartialHomeomorph.map_source hw

private theorem leftInvOn_pullbackMap :
    LeftInvOn (h.symm.pullbackMap f) (h.pullbackMap f)
      (Function.Pullback.snd ⁻¹' h.toOpenPartialHomeomorph.source) := fun w hw => by
  refine Subtype.ext ?_
  simp only [pullbackMap_val, Function.Pullback.fst, Function.Pullback.snd,
    symm_toOpenPartialHomeomorph]
  exact Prod.ext rfl (h.toOpenPartialHomeomorph.left_inv hw)

private theorem zeroSection_snd_mem_source (y : Y) :
    ((b.pullback f).zeroSection y).snd ∈ h.toOpenPartialHomeomorph.source := by
  rw [Function.Pullback.snd, pullback_zeroSection_apply_val]
  exact h.zeroSection_mem_source _

private theorem pullbackMap_zeroSection (y : Y) :
    h.pullbackMap f ((b.pullback f).zeroSection y) = (b'.pullback f).zeroSection y := by
  refine Subtype.ext ((h.pullbackMap_val f _).trans ?_)
  simp only [pullback_zeroSection_apply_fst, pullback_zeroSection_apply_snd,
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
  proj_map w _ := by
    rw [pullback_proj_apply, pullback_proj_apply]
    exact h.pullbackMap_fst f w
  map_of_notMem_source _ hw := h.pullbackMap_of_notMem f hw
  symm_of_notMem_target _ hw := h.symm.pullbackMap_of_notMem f hw

@[simp]
theorem pullback_source :
    (h.pullback f).toOpenPartialHomeomorph.source =
      Function.Pullback.snd ⁻¹' h.toOpenPartialHomeomorph.source := (rfl)

@[simp]
theorem pullback_target :
    (h.pullback f).toOpenPartialHomeomorph.target =
      Function.Pullback.snd ⁻¹' h.toOpenPartialHomeomorph.target := (rfl)

@[simp]
theorem pullback_apply_val (w : (f : Y → B).Pullback b.proj) :
    ((h.pullback f).toOpenPartialHomeomorph w).val =
      (w.fst, h.toOpenPartialHomeomorph w.snd) :=
  h.pullbackMap_val f w

@[simp]
theorem pullback_apply_fst (w : (f : Y → B).Pullback b.proj) :
    ((h.pullback f).toOpenPartialHomeomorph w).fst = w.fst :=
  h.pullbackMap_fst f w

@[simp]
theorem pullback_apply_snd (w : (f : Y → B).Pullback b.proj) :
    ((h.pullback f).toOpenPartialHomeomorph w).snd = h.toOpenPartialHomeomorph w.snd := by
  rw [Function.Pullback.snd, pullback_apply_val]

@[simp]
theorem pullback_symm_apply_val (w : (f : Y → B).Pullback b'.proj) :
    ((h.pullback f).toOpenPartialHomeomorph.symm w).val =
      (w.fst, h.toOpenPartialHomeomorph.symm w.snd) :=
  -- the inverse of the pullback of `h` is by construction the pullback map of `h.symm`
  (rfl)

@[simp]
theorem pullback_symm_apply_fst (w : (f : Y → B).Pullback b'.proj) :
    ((h.pullback f).toOpenPartialHomeomorph.symm w).fst = w.fst := by
  rw [Function.Pullback.fst, pullback_symm_apply_val]

@[simp]
theorem pullback_symm_apply_snd (w : (f : Y → B).Pullback b'.proj) :
    ((h.pullback f).toOpenPartialHomeomorph.symm w).snd =
      h.toOpenPartialHomeomorph.symm w.snd := by
  rw [Function.Pullback.snd, pullback_symm_apply_val]

/-- The inverse of a pulled-back equivalence is the pullback of the inverse. -/
@[simp]
theorem pullback_symm : (h.pullback f).symm = h.symm.pullback f := by
  refine Equivalence.ext (by simp) fun w _ => Subtype.ext ?_
  simp

@[simp]
theorem pullback_refl : (Equivalence.refl b).pullback f = Equivalence.refl (b.pullback f) := by
  refine Equivalence.ext (by simp) fun w _ => Subtype.ext ?_
  simp [Function.Pullback.fst, Function.Pullback.snd]

@[simp]
theorem pullback_trans (h' : Equivalence b' b'') :
    (h.trans h').pullback f = (h.pullback f).trans (h'.pullback f) := by
  have hsource : ((h.trans h').pullback f).toOpenPartialHomeomorph.source =
      ((h.pullback f).trans (h'.pullback f)).toOpenPartialHomeomorph.source := by
    ext w
    simp
  refine Equivalence.ext hsource fun w _ => Subtype.ext ?_
  simp

/-- Pullback respects having the same germ. -/
theorem GermEq.congr_pullback {h h' : Equivalence b b'} (hh : h.GermEq h') (f : C(Y, B)) :
    (h.pullback f).GermEq (h'.pullback f) := by
  obtain ⟨U, hU, h0, heq⟩ := germEq_iff_exists_eqOn.1 hh
  refine germEq_iff_exists_eqOn.2 ⟨Function.Pullback.snd ⁻¹' U,
    hU.preimage Function.Pullback.continuous_snd, fun y => ?_, fun w hw => Subtype.ext ?_⟩
  · rw [mem_preimage, pullback_zeroSection_apply_snd]
    exact h0 _
  rw [pullback_apply_val, pullback_apply_val, heq hw]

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
    Homeomorph.coe_pullbackComm_apply, Prod.fst_swap, Function.Pullback.snd]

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
      rw [pullback_proj_apply, pullbackIdHomeomorph_apply, ← apply_fst_eq_proj_snd w,
        ContinuousMap.id_apply]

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
theorem pullbackId_symm_apply_fst (z : E) :
    (b.pullbackId.toOpenPartialHomeomorph.symm z).fst = b.proj z := by
  rw [Function.Pullback.fst, pullbackId_symm_apply_val]

@[simp]
theorem pullbackId_symm_apply_snd (z : E) :
    (b.pullbackId.toOpenPartialHomeomorph.symm z).snd = z := by
  rw [Function.Pullback.snd, pullbackId_symm_apply_val]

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
    ((Homeomorph.refl _).subtype fun _ => by
      rw [coe_pullback_proj, Homeomorph.refl_apply, id_eq])

private theorem pullbackCompHomeomorph_val (w : (f.comp g : Z → B).Pullback b.proj) :
    (b.pullbackCompHomeomorph f g w).val = (Homeomorph.pullbackComp f g b.proj w).val := by
  rw [pullbackCompHomeomorph, Homeomorph.trans_apply, Homeomorph.subtype_apply_coe,
    Homeomorph.refl_apply, id_eq]

private theorem pullbackCompHomeomorph_symm_apply_val
    (w : (g : Z → Y).Pullback (b.pullback f).proj) :
    ((b.pullbackCompHomeomorph f g).symm w).val = (w.fst, w.snd.snd) := by
  rw [pullbackCompHomeomorph, Homeomorph.symm_trans_apply,
    Homeomorph.pullbackComp_symm_apply_val]
  simp only [Function.Pullback.fst, Function.Pullback.snd, Homeomorph.subtype_symm_apply_coe,
    Homeomorph.refl_symm, Homeomorph.refl_apply, id_eq]

private theorem pullbackCompHomeomorph_fst_snd (w : (f.comp g : Z → B).Pullback b.proj) :
    (b.pullbackCompHomeomorph f g w).fst = w.fst ∧
      (b.pullbackCompHomeomorph f g w).snd.val = (g w.fst, w.snd) := by
  have h₁ := Homeomorph.pullbackComp_apply_fst f g b.proj w
  have h₂ := Homeomorph.pullbackComp_apply_snd_val f g b.proj w
  rw [Function.Pullback.fst] at h₁
  rw [Function.Pullback.snd] at h₂
  rw [Function.Pullback.fst, Function.Pullback.snd, pullbackCompHomeomorph_val]
  exact ⟨h₁, h₂⟩

/-- Pulling back along a composite is equivalent to pulling back twice. -/
def pullbackComp : Equivalence (b.pullback (f.comp g)) ((b.pullback f).pullback g) :=
  .ofHomeomorph (b.pullbackCompHomeomorph f g)
    (fun z => by
      have h := b.pullbackCompHomeomorph_fst_snd f g ((b.pullback (f.comp g)).zeroSection z)
      rw [Function.Pullback.fst, Function.Pullback.snd] at h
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
theorem pullbackComp_apply_fst (w : (f.comp g : Z → B).Pullback b.proj) :
    ((b.pullbackComp f g).toOpenPartialHomeomorph w).fst = w.fst := by
  rw [pullbackComp_toOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_apply]
  exact (b.pullbackCompHomeomorph_fst_snd f g w).1

@[simp]
theorem pullbackComp_apply_snd_val (w : (f.comp g : Z → B).Pullback b.proj) :
    ((b.pullbackComp f g).toOpenPartialHomeomorph w).snd.val = (g w.fst, w.snd) := by
  rw [pullbackComp_toOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_apply]
  exact (b.pullbackCompHomeomorph_fst_snd f g w).2

@[simp]
theorem pullbackComp_apply_snd_fst (w : (f.comp g : Z → B).Pullback b.proj) :
    ((b.pullbackComp f g).toOpenPartialHomeomorph w).snd.fst = g w.fst := by
  rw [Function.Pullback.fst, pullbackComp_apply_snd_val]

@[simp]
theorem pullbackComp_apply_snd_snd (w : (f.comp g : Z → B).Pullback b.proj) :
    ((b.pullbackComp f g).toOpenPartialHomeomorph w).snd.snd = w.snd := by
    -- unfold the outer projection only, keeping the inner one for `pullbackComp_apply_snd_val`
    rw [Function.Pullback.snd.eq_def ((b.pullbackComp f g).toOpenPartialHomeomorph w).snd,
      pullbackComp_apply_snd_val]

@[simp]
theorem pullbackComp_symm_apply_val (w : (g : Z → Y).Pullback (b.pullback f).proj) :
    ((b.pullbackComp f g).toOpenPartialHomeomorph.symm w).val = (w.fst, w.snd.snd) := by
  rw [pullbackComp_toOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_symm_apply,
    pullbackCompHomeomorph_symm_apply_val]

@[simp]
theorem pullbackComp_symm_apply_fst (w : (g : Z → Y).Pullback (b.pullback f).proj) :
    ((b.pullbackComp f g).toOpenPartialHomeomorph.symm w).fst = w.fst := by
  rw [Function.Pullback.fst, pullbackComp_symm_apply_val]

@[simp]
theorem pullbackComp_symm_apply_snd (w : (g : Z → Y).Pullback (b.pullback f).proj) :
    ((b.pullbackComp f g).toOpenPartialHomeomorph.symm w).snd = w.snd.snd := by
  rw [Function.Pullback.snd, pullbackComp_symm_apply_val]

@[simp]
theorem pullbackComp_source : (b.pullbackComp f g).toOpenPartialHomeomorph.source = univ := by
  rw [pullbackComp_toOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_source]

@[simp]
theorem pullbackComp_target : (b.pullbackComp f g).toOpenPartialHomeomorph.target = univ := by
  rw [pullbackComp_toOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_target]

private theorem coe_trivial_proj : ⇑(trivial B F).proj = (Prod.fst : B × F → B) :=
  funext trivial_proj_apply

/-- The total space of the pullback of the product microbundle is `Y × F`. -/
private def pullbackTrivialHomeomorph : (f : Y → B).Pullback (trivial B F).proj ≃ₜ Y × F :=
  ((Homeomorph.refl _).subtype fun _ => by
    rw [coe_trivial_proj, Homeomorph.refl_apply, id_eq]).trans (Homeomorph.pullbackProdFst f)

private theorem pullbackTrivialHomeomorph_apply (w : (f : Y → B).Pullback (trivial B F).proj) :
    pullbackTrivialHomeomorph (F := F) f w = (w.fst, w.snd.2) := by
  simp only [pullbackTrivialHomeomorph, Homeomorph.trans_apply, Homeomorph.pullbackProdFst_apply,
    Function.Pullback.fst, Function.Pullback.snd, Homeomorph.subtype_apply_coe,
    Homeomorph.refl_apply, id_eq]

private theorem pullbackTrivialHomeomorph_symm_apply_val (z : Y × F) :
    ((pullbackTrivialHomeomorph (F := F) f).symm z).val = (z.1, (f z.1, z.2)) := by
  rw [pullbackTrivialHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.subtype_symm_apply_coe,
    Homeomorph.refl_symm, Homeomorph.refl_apply, id_eq]
  exact Homeomorph.pullbackProdFst_symm_apply_val ..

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
theorem pullbackTrivial_symm_apply_fst (z : Y × F) :
    ((pullbackTrivial f).toOpenPartialHomeomorph.symm z).fst = z.1 := by
  rw [Function.Pullback.fst, pullbackTrivial_symm_apply_val]

@[simp]
theorem pullbackTrivial_symm_apply_snd (z : Y × F) :
    ((pullbackTrivial f).toOpenPartialHomeomorph.symm z).snd = (f z.1, z.2) := by
  rw [Function.Pullback.snd, pullbackTrivial_symm_apply_val]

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
