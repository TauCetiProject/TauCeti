/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.UnitInterval

/-!
# Fibre bundles over the unit interval are trivial

A map `p : Z → [0, 1]` that is locally trivial with fibre `F`, in the sense that every point of
`[0, 1]` lies in the base set of some `Bundle.Trivialization F p`, is a product: there is a
homeomorphism `Z ≃ₜ [0, 1] × F` over `[0, 1]`
(`TauCeti.exists_homeomorph_prod_unitInterval_of_exists_trivialization`). Moreover the
identification of the fibre over `0` with `F` can be prescribed: it may be taken to be the one
given by any trivialization whose base set contains `0`. No assumption is made on `F`. In
particular the total space of every fibre bundle over `[0, 1]`, in Mathlib's sense
(`FiberBundle F E`), is homeomorphic to `[0, 1] × F` over `[0, 1]`
(`FiberBundle.exists_homeomorph_prod_unitInterval`).

This is the statement that makes transport along paths possible: pulling a bundle back along a
path `γ` and trivializing it identifies the fibre over `γ 0` with the fibre over `γ 1`.

## Implementation notes

The proof subdivides the interval. By the Lebesgue number lemma
(`exists_monotone_Icc_subset_open_cover_unitInterval`) there are points
`0 = t₀ ≤ t₁ ≤ ⋯ ≤ tₙ = 1` such that each `[tₘ, tₘ₊₁]` lies in the base set of a single
trivialization `eₘ`. A trivialization over `[0, tₘ]` is extended over `[0, tₘ₊₁]` by reading a
point `z` over `[tₘ, tₘ₊₁]` in `eₘ`, moving it in its `eₘ`-coordinates to the fibre over `tₘ`, and
taking the fibre coordinate there in the trivialization already built. The two definitions agree
over `tₘ`, so they glue.

The gluing step is carried out for a trivialization over an arbitrary closed set `S` of the base
and a trivialization `e` whose base set contains a closed set `R`, given a retraction of `R` onto
`S ∩ R` (over the interval, the constant map to `tₘ`). A trivialization over a closed set, which is
not open in general, is recorded by its fibre coordinate and its inverse, mutually inverse and
continuous on the preimage of the set.

## References

* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §11.
-/

public section

noncomputable section

open Set Bundle unitInterval

namespace TauCeti

variable {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
  {p : Z → B} {S R : Set B}

variable (p F S) in
/-- A trivialization of `p : Z → B` with fibre `F` over a subset `S` of the base: a fibre
coordinate `toFiber` and an inverse `ofFiber`, mutually inverse over `S` and continuous on the
preimage of `S` and on `S × F` respectively. Unlike `Bundle.Trivialization`, the set `S` need not be
open. -/
private structure TrivializationOn where
  /-- The fibre coordinate of a point of `Z` lying over `S`. -/
  toFiber : Z → F
  /-- The point of `Z` over `b ∈ S` with fibre coordinate `y`. -/
  ofFiber : B × F → Z
  continuousOn_toFiber : ContinuousOn toFiber (p ⁻¹' S)
  continuousOn_ofFiber : ContinuousOn ofFiber (S ×ˢ univ)
  ofFiber_toFiber {z : Z} (hz : p z ∈ S) : ofFiber (p z, toFiber z) = z
  proj_ofFiber {b : B} (hb : b ∈ S) (y : F) : p (ofFiber (b, y)) = b
  toFiber_ofFiber {b : B} (hb : b ∈ S) (y : F) : toFiber (ofFiber (b, y)) = y

namespace TrivializationOn

/-- A trivialization restricts to every subset of its base set. -/
private def ofTrivialization (e : Trivialization F p) (hS : S ⊆ e.baseSet) :
    TrivializationOn F p S where
  toFiber z := (e z).2
  ofFiber := e.toOpenPartialHomeomorph.symm
  continuousOn_toFiber := continuous_snd.comp_continuousOn <|
    e.toOpenPartialHomeomorph.continuousOn.mono fun _ hz ↦ e.mem_source.2 (hS hz)
  continuousOn_ofFiber :=
    e.toOpenPartialHomeomorph.continuousOn_symm.mono fun _ hx ↦ e.mem_target.2 (hS hx.1)
  ofFiber_toFiber hz := e.symm_apply_mk_proj (e.mem_source.2 (hS hz))
  proj_ofFiber hb _ := e.proj_symm_apply' (hS hb)
  toFiber_ofFiber hb y := by rw [e.apply_symm_apply' (hS hb)]

private theorem ofTrivialization_toFiber (e : Trivialization F p) (hS : S ⊆ e.baseSet) (z : Z) :
    (ofTrivialization e hS).toFiber z = (e z).2 := rfl

/-- A trivialization over `S` restricts to a trivialization over every subset of `S`. -/
private def restrict (T : TrivializationOn F p S) (h : R ⊆ S) : TrivializationOn F p R where
  toFiber := T.toFiber
  ofFiber := T.ofFiber
  continuousOn_toFiber := T.continuousOn_toFiber.mono (preimage_mono h)
  continuousOn_ofFiber := T.continuousOn_ofFiber.mono (prod_mono h subset_rfl)
  ofFiber_toFiber hz := T.ofFiber_toFiber (h hz)
  proj_ofFiber hb := T.proj_ofFiber (h hb)
  toFiber_ofFiber hb := T.toFiber_ofFiber (h hb)

/-- A trivialization over the whole base is a homeomorphism with the product over the base. -/
private def toHomeomorph (T : TrivializationOn F p univ) (hp : Continuous p) : Z ≃ₜ B × F where
  toFun z := (p z, T.toFiber z)
  invFun := T.ofFiber
  left_inv _ := T.ofFiber_toFiber (mem_univ _)
  right_inv x :=
    Prod.ext (T.proj_ofFiber (mem_univ x.1) x.2) (T.toFiber_ofFiber (mem_univ x.1) x.2)
  continuous_toFun := hp.prodMk (continuousOn_univ.1 T.continuousOn_toFiber)
  continuous_invFun := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact T.continuousOn_ofFiber

private theorem toHomeomorph_apply (T : TrivializationOn F p univ) (hp : Continuous p) (z : Z) :
    T.toHomeomorph hp z = (p z, T.toFiber z) := rfl

/-! ### Gluing a trivialization over a closed set with a chart -/

section Glue

/-- In the chart `e`, the point over `r (p z)` with the same `e`-coordinate as `z`. -/
private def retractPoint (e : Trivialization F p) (r : B → B) (z : Z) : Z :=
  e.toOpenPartialHomeomorph.symm (r (p z), (e z).2)

/-- In the chart `e`, the point over `x.1` with the same `e`-coordinate as the point of `T` over
`r x.1` with fibre coordinate `x.2`. -/
private def extendPoint (T : TrivializationOn F p S) (e : Trivialization F p) (r : B → B)
    (x : B × F) : Z :=
  e.toOpenPartialHomeomorph.symm (x.1, (e (T.ofFiber (r x.1, x.2))).2)

variable {e : Trivialization F p} {r : B → B}

private theorem proj_retractPoint (hRe : R ⊆ e.baseSet) (hrR : MapsTo r R (S ∩ R)) {z : Z}
    (hz : p z ∈ R) : p (retractPoint e r z) = r (p z) :=
  e.proj_symm_apply' (hRe (hrR hz).2)

private theorem retractPoint_of_mem (hRe : R ⊆ e.baseSet) {z : Z} (hz : p z ∈ R)
    (hr : r (p z) = p z) : retractPoint e r z = z := by
  rw [retractPoint, hr, e.symm_apply_mk_proj (e.mem_source.2 (hRe hz))]

private theorem proj_extendPoint (T : TrivializationOn F p S) (hRe : R ⊆ e.baseSet) {x : B × F}
    (hx : x.1 ∈ R) : p (extendPoint T e r x) = x.1 :=
  e.proj_symm_apply' (hRe hx)

/-- The point of `T` over `b` is the point over `b` with its own `e`-coordinate. -/
private theorem symm_apply_ofFiber (T : TrivializationOn F p S) {b : B} (hbS : b ∈ S)
    (hbe : b ∈ e.baseSet) (y : F) :
    e.toOpenPartialHomeomorph.symm (b, (e (T.ofFiber (b, y))).2) = T.ofFiber (b, y) := by
  have hp : p (T.ofFiber (b, y)) = b := T.proj_ofFiber hbS y
  have h := e.symm_apply_mk_proj
    (e.mem_source.2 (by rwa [hp] : p (T.ofFiber (b, y)) ∈ e.baseSet))
  rwa [hp] at h

private theorem extendPoint_of_mem (T : TrivializationOn F p S) (hRe : R ⊆ e.baseSet)
    {x : B × F} (hxS : x.1 ∈ S) (hxR : x.1 ∈ R) (hr : r x.1 = x.1) :
    extendPoint T e r x = T.ofFiber x := by
  rw [extendPoint, hr]
  exact symm_apply_ofFiber T hxS (hRe hxR) x.2

private theorem retractPoint_extendPoint (T : TrivializationOn F p S) (hRe : R ⊆ e.baseSet)
    (hrR : MapsTo r R (S ∩ R)) {x : B × F} (hx : x.1 ∈ R) :
    retractPoint e r (extendPoint T e r x) = T.ofFiber (r x.1, x.2) := by
  rw [retractPoint, proj_extendPoint T hRe hx, extendPoint, e.apply_symm_apply' (hRe hx)]
  exact symm_apply_ofFiber T (hrR hx).1 (hRe (hrR hx).2) x.2

private theorem extendPoint_retractPoint (T : TrivializationOn F p S) (hRe : R ⊆ e.baseSet)
    (hrR : MapsTo r R (S ∩ R)) {z : Z} (hz : p z ∈ R) :
    extendPoint T e r (p z, T.toFiber (retractPoint e r z)) = z := by
  have hy := proj_retractPoint hRe hrR hz
  have hyS : p (retractPoint e r z) ∈ S := hy ▸ (hrR hz).1
  rw [extendPoint, ← hy, T.ofFiber_toFiber hyS, retractPoint,
    e.apply_symm_apply' (hRe (hrR hz).2)]
  exact e.symm_apply_mk_proj (e.mem_source.2 (hRe hz))

private theorem continuousOn_retractPoint (hRe : R ⊆ e.baseSet) (hrR : MapsTo r R (S ∩ R))
    (hp : Continuous p) (hr : ContinuousOn r R) : ContinuousOn (retractPoint e r) (p ⁻¹' R) :=
  e.toOpenPartialHomeomorph.continuousOn_symm.comp
    ((hr.comp hp.continuousOn (mapsTo_preimage p R)).prodMk
      (continuous_snd.comp_continuousOn
        (e.toOpenPartialHomeomorph.continuousOn.mono fun _ hz ↦ e.mem_source.2 (hRe hz))))
    fun _ hz ↦ e.mem_target.2 (hRe (hrR hz).2)

private theorem continuousOn_extendPoint (T : TrivializationOn F p S) (hRe : R ⊆ e.baseSet)
    (hrR : MapsTo r R (S ∩ R)) (hr : ContinuousOn r R) :
    ContinuousOn (extendPoint T e r) (R ×ˢ univ) := by
  have hT : ContinuousOn (fun x : B × F ↦ T.ofFiber (r x.1, x.2)) (R ×ˢ univ) :=
    T.continuousOn_ofFiber.comp
      ((hr.comp continuousOn_fst fun (x : B × F) (hx : x ∈ R ×ˢ univ) ↦ hx.1).prodMk
        continuousOn_snd)
      fun (x : B × F) (hx : x ∈ R ×ˢ univ) ↦ ⟨(hrR hx.1).1, mem_univ _⟩
  refine e.toOpenPartialHomeomorph.continuousOn_symm.comp (continuousOn_fst.prodMk
    (continuous_snd.comp_continuousOn (e.toOpenPartialHomeomorph.continuousOn.comp hT
      fun x hx ↦ e.mem_source.2 ?_))) fun _ hx ↦ e.mem_target.2 (hRe hx.1)
  rw [T.proj_ofFiber (hrR hx.1).1]
  exact hRe (hrR hx.1).2

end Glue

open Classical in
/-- Glue a trivialization `T` over a closed set `S` with a chart `e` whose base set contains a
closed set `R`, along a retraction `r` of `R` onto `S ∩ R`. Over `S` the result is `T`; a point
over `R ∖ S` gets the fibre coordinate, in `T`, of the point over the image under `r` of its base
point with the same `e`-coordinate. -/
private def glue (T : TrivializationOn F p S) (e : Trivialization F p) (hp : Continuous p)
    (hS : IsClosed S) (hR : IsClosed R) (hRe : R ⊆ e.baseSet) {r : B → B} (hr : ContinuousOn r R)
    (hrR : MapsTo r R (S ∩ R)) (hrS : ∀ b ∈ S ∩ R, r b = b) : TrivializationOn F p (S ∪ R) where
  toFiber z := if p z ∈ S then T.toFiber z else T.toFiber (retractPoint e r z)
  ofFiber x := if x.1 ∈ S then T.ofFiber x else extendPoint T e r x
  continuousOn_toFiber := by
    rw [preimage_union]
    refine .union_of_isClosed (T.continuousOn_toFiber.congr fun z hz ↦ ite_eq_left hz)
      ((T.continuousOn_toFiber.comp (continuousOn_retractPoint hRe hrR hp hr) fun z hz ↦ ?_).congr
        fun z hz ↦ ?_) (hS.preimage hp) (hR.preimage hp)
    · rw [mem_preimage, proj_retractPoint hRe hrR hz]
      exact (hrR hz).1
    · by_cases hzS : p z ∈ S
      · rw [ite_eq_left hzS, Function.comp_apply,
          retractPoint_of_mem hRe hz (hrS _ ⟨hzS, hz⟩)]
      · exact ite_eq_right hzS
  continuousOn_ofFiber := by
    rw [union_prod]
    refine .union_of_isClosed (T.continuousOn_ofFiber.congr fun x hx ↦ ite_eq_left hx.1)
      ((continuousOn_extendPoint T hRe hrR hr).congr fun x hx ↦ ?_)
      (hS.prod isClosed_univ) (hR.prod isClosed_univ)
    by_cases hxS : x.1 ∈ S
    · rw [ite_eq_left hxS, extendPoint_of_mem T hRe hxS hx.1 (hrS _ ⟨hxS, hx.1⟩)]
    · exact ite_eq_right hxS
  ofFiber_toFiber {z} hz := by
    by_cases hzS : p z ∈ S
    · rw [ite_eq_left hzS, ite_eq_left hzS, T.ofFiber_toFiber hzS]
    · rw [ite_eq_right hzS, ite_eq_right hzS,
        extendPoint_retractPoint T hRe hrR (hz.resolve_left hzS)]
  proj_ofFiber {b} hb y := by
    by_cases hbS : b ∈ S
    · rw [ite_eq_left hbS, T.proj_ofFiber hbS]
    · rw [ite_eq_right hbS, proj_extendPoint T hRe (hb.resolve_left hbS)]
  toFiber_ofFiber {b} hb y := by
    by_cases hbS : b ∈ S
    · rw [ite_eq_left hbS, ite_eq_left (by rwa [T.proj_ofFiber hbS]), T.toFiber_ofFiber hbS]
    have hbR : b ∈ R := hb.resolve_left hbS
    rw [ite_eq_right hbS, ite_eq_right (by rwa [proj_extendPoint T hRe hbR]),
      retractPoint_extendPoint T hRe hrR hbR, T.toFiber_ofFiber (hrR hbR).1]

/-- Over `S`, the glued trivialization has the fibre coordinate of `T`. -/
private theorem glue_toFiber_of_mem (T : TrivializationOn F p S) (e : Trivialization F p)
    (hp : Continuous p) (hS : IsClosed S) (hR : IsClosed R) (hRe : R ⊆ e.baseSet) {r : B → B}
    (hr : ContinuousOn r R) (hrR : MapsTo r R (S ∩ R)) (hrS : ∀ b ∈ S ∩ R, r b = b) {z : Z}
    (hz : p z ∈ S) : (T.glue e hp hS hR hRe hr hrR hrS).toFiber z = T.toFiber z := by
  dsimp only [glue]
  exact ite_eq_left hz

end TrivializationOn

/-! ### The unit interval -/

/-- A trivialization over `[0, t]` extends over `[0, t']` when `[t, t']` lies in the base set of a
single chart, keeping the fibre coordinate over `[0, t]`. -/
private theorem exists_trivializationOn_Iic_of_Icc_subset {p : Z → I} (hp : Continuous p)
    {t t' : I} (htt' : t ≤ t') (T : TrivializationOn F p (Iic t)) (e : Trivialization F p)
    (he : Icc t t' ⊆ e.baseSet) :
    ∃ T' : TrivializationOn F p (Iic t'), ∀ z, p z ≤ t → T'.toFiber z = T.toFiber z := by
  have hrR : MapsTo (fun _ ↦ t) (Icc t t') (Iic t ∩ Icc t t') :=
    fun _ _ ↦ ⟨le_rfl, le_rfl, htt'⟩
  have hrS : ∀ b ∈ Iic t ∩ Icc t t', (fun _ ↦ t) b = b := fun _ hb ↦ le_antisymm hb.2.1 hb.1
  refine ⟨(T.glue e hp isClosed_Iic isClosed_Icc he continuousOn_const hrR hrS).restrict
    fun b hb ↦ (le_total b t).imp id fun h ↦ ⟨h, hb⟩, fun z hz ↦ ?_⟩
  exact T.glue_toFiber_of_mem e hp isClosed_Iic isClosed_Icc he continuousOn_const hrR hrS hz

/-- **Bundles over the unit interval are trivial.** Let `p : Z → [0, 1]` be locally trivial with
fibre `F`, every point of `[0, 1]` lying in the base set of some trivialization. Then there is a
homeomorphism `Z ≃ₜ [0, 1] × F` over `[0, 1]`, which over `0` agrees with any prescribed
trivialization `e₀` whose base set contains `0`. -/
theorem exists_homeomorph_prod_unitInterval_of_exists_trivialization {p : Z → I}
    (h : ∀ t, ∃ e : Trivialization F p, t ∈ e.baseSet) (e₀ : Trivialization F p)
    (h₀ : 0 ∈ e₀.baseSet) :
    ∃ φ : Z ≃ₜ I × F, (∀ z, (φ z).1 = p z) ∧ ∀ z, p z = 0 → (φ z).2 = (e₀ z).2 := by
  have hp := continuous_of_forall_exists_trivialization h
  choose e he using h
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun b ↦ (e b).baseSet)
      (fun b ↦ (e b).open_baseSet) fun b _ ↦ mem_iUnion.2 ⟨b, he b⟩
  choose i hi using hsub
  have key : ∀ m, ∃ T : TrivializationOn F p (Iic (t m)),
      ∀ z, p z = 0 → T.toFiber z = (e₀ z).2 := by
    intro m
    induction m with
    | zero =>
      refine ⟨.ofTrivialization e₀ fun b hb ↦ ?_,
        fun z _ ↦ TrivializationOn.ofTrivialization_toFiber _ _ z⟩
      rw [ht0, mem_Iic] at hb
      rwa [le_antisymm hb nonneg']
    | succ m ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨T', hT'⟩ := exists_trivializationOn_Iic_of_Icc_subset hp (htm m.le_succ) T _ (hi m)
      exact ⟨T', fun z hz ↦ (hT' z (hz.le.trans nonneg')).trans (hT z hz)⟩
  obtain ⟨T, hT⟩ := key n
  exact ⟨(T.restrict fun _ _ ↦ le_one'.trans (hn n le_rfl).ge).toHomeomorph hp,
    fun z ↦ by rw [TrivializationOn.toHomeomorph_apply], fun z hz ↦ by
      rw [TrivializationOn.toHomeomorph_apply]
      exact hT z hz⟩

end TauCeti

namespace FiberBundle

variable {F : Type*} [TopologicalSpace F]

/-- **Fibre bundles over the unit interval are trivial.** The total space of every fibre bundle
over `[0, 1]`, with an arbitrary fibre `F`, is homeomorphic to `[0, 1] × F` over `[0, 1]`. -/
theorem exists_homeomorph_prod_unitInterval (E : I → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] :
    ∃ φ : TotalSpace F E ≃ₜ I × F, ∀ x, (φ x).1 = x.proj :=
  let ⟨φ, hφ, _⟩ := TauCeti.exists_homeomorph_prod_unitInterval_of_exists_trivialization
    (exists_trivialization_mem_baseSet F E) (trivializationAt F E 0)
    (mem_baseSet_trivializationAt F E 0)
  ⟨φ, hφ⟩

end FiberBundle
