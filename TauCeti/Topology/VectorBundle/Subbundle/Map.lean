/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Constructions
public import TauCeti.Topology.VectorBundle.Subbundle

/-!
# Images and pullbacks of subbundles

Let `V` be a family of subspaces of the fibres of a bundle `E₁ → B` with continuous local frames
(`TauCeti.HasLocalSubbundleFrames`). The images of `V` under a continuous fibrewise injective linear
map `E₁ → E₂` have continuous local frames of the same size
(`TauCeti.HasLocalSubbundleFrames.map`), and so do the subspaces `V (f x)` of the fibres of the
pullback `f *ᵖ E₁` along a continuous map `f` (`TauCeti.HasLocalSubbundleFrames.pullback`).

In particular a subbundle of a subbundle is a subbundle, and a subbundle of an iterated pullback is
one of the pullback along the composite. Conversely a subbundle contained in a second one is a
subbundle of it (`TauCeti.HasLocalSubbundleFrames.comap_subtype`).

## Main results

* `TauCeti.HasLocalSubbundleFrames.map`: the image of a subbundle under a continuous fibrewise
  injective linear map is a subbundle.
* `TauCeti.HasLocalSubbundleFrames.comap_subtype`: a subbundle contained in a second one is a
  subbundle of it.
* `TauCeti.HasLocalSubbundleFrames.pullback`: the pullback of a subbundle is a subbundle of the
  pullback.
* `TauCeti.HasLocalSubbundleFrames.pullback_comp`: a subbundle of an iterated pullback is one of the
  pullback along the composite.
-/

public section

open Bundle Function Set

namespace TauCeti

variable {𝕜 B : Type*} [TopologicalSpace B] {ι : Type*}

section Map

variable [Ring 𝕜] {F₁ F₂ : Type*} {E₁ E₂ : B → Type*}
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  {V : Π x, Submodule 𝕜 (E₁ x)} {φ : Π x, E₁ x →ₗ[𝕜] E₂ x}

/-- The image of a continuous local frame under a continuous fibrewise injective linear map is a
continuous local frame of the image subspaces. -/
theorem IsSubbundleFrameOn.map {X : ι → Π x, E₁ x} {U : Set B} (hX : IsSubbundleFrameOn F₁ V X U)
    (hφ : Continuous fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (φ p.proj p.snd))
    (hinj : ∀ x, Injective (φ x)) :
    IsSubbundleFrameOn F₂ (fun x ↦ (V x).map (φ x)) (fun i x ↦ φ x (X i x)) U where
  continuousOn i := hφ.comp_continuousOn (hX.continuousOn i)
  linearIndependent {x} hx := (hX.linearIndependent hx).map' (φ x) (LinearMap.ker_eq_bot.2 (hinj x))
  span_eq {x} hx := by rw [← hX.span_eq hx, Submodule.map_span, ← range_comp, comp_def]

/-- **The image of a subbundle** under a continuous fibrewise injective linear map has continuous
local frames of the same size. -/
theorem HasLocalSubbundleFrames.map (hV : HasLocalSubbundleFrames F₁ ι V)
    (hφ : Continuous fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (φ p.proj p.snd))
    (hinj : ∀ x, Injective (φ x)) :
    HasLocalSubbundleFrames F₂ ι fun x ↦ (V x).map (φ x) :=
  hasLocalSubbundleFrames_iff.2 fun x ↦
    let ⟨U, hU, hx, _, hX⟩ := hasLocalSubbundleFrames_iff.1 hV x
    ⟨U, hU, hx, _, hX.map hφ hinj⟩

end Map

section Comap

variable [Ring 𝕜] {F F' : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] {V W : Π x, Submodule 𝕜 (E x)}

/-- **A subbundle contained in a second one is a subbundle of it.** If `V ≤ W` and `V` has
continuous local frames as a family of subspaces of the fibres of `E`, then it has local frames of
the same size as a family of subspaces of the fibres of `W`, for the subspace topology on the total
space of `W`. -/
theorem HasLocalSubbundleFrames.comap_subtype (hV : HasLocalSubbundleFrames F ι V)
    (hVW : ∀ x, V x ≤ W x) :
    letI := subbundleTopology F (F' := F') W
    HasLocalSubbundleFrames F' ι (E := fun x ↦ W x) fun x ↦ (V x).comap (W x).subtype := by
  classical
  let := subbundleTopology F (F' := F') W
  refine hasLocalSubbundleFrames_iff.2 fun x ↦ ?_
  obtain ⟨U, hU, hx, X, hX⟩ := hasLocalSubbundleFrames_iff.1 hV x
  -- The frame `X`, read in `W` where it takes values there, in particular on `U`.
  let Y : ι → Π x, W x := fun i y ↦ if h : X i y ∈ W y then ⟨X i y, h⟩ else 0
  have hY (i) {y} (hy : y ∈ U) : (Y i y : E y) = X i y := by
    simp only [Y, dite_eq_left (hVW y (hX.apply_mem i hy))]
  have hY' {y} (hy : y ∈ U) : (W y).subtype ∘ (Y · y) = (X · y) := funext fun i ↦ hY i hy
  refine ⟨U, hU, hx, Y, ⟨fun i ↦ ?_, fun {y} hy ↦ ?_, fun {y} hy ↦ ?_⟩⟩
  · refine (isEmbedding_totalSpace_subbundle F F' W).isInducing.continuousOn_iff.2 ?_
    exact (hX.continuousOn i).congr fun y hy ↦ congrArg (TotalSpace.mk y) (hY i hy)
  · refine .of_comp (W y).subtype ?_
    rw [hY' hy]
    exact hX.linearIndependent hy
  · refine Submodule.map_injective_of_injective (W y).subtype_injective ?_
    rw [Submodule.map_span, ← range_comp, hY' hy, hX.span_eq hy, Submodule.map_comap_subtype,
      inf_eq_right.2 (hVW y)]

end Comap

section Pullback

variable [Semiring 𝕜] {F : Type*} {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  {V : Π x, Submodule 𝕜 (E x)} {B' : Type*} [TopologicalSpace B']

/-- The pullback of a continuous local frame of `V` is a continuous local frame of the pullback of
`V`, on the preimage. -/
theorem IsSubbundleFrameOn.pullback {X : ι → Π x, E x} {U : Set B} (hX : IsSubbundleFrameOn F V X U)
    (f : C(B', B)) :
    IsSubbundleFrameOn F (E := (f : B' → B) *ᵖ E) (fun y ↦ V (f y)) (fun i y ↦ X i (f y))
      (f ⁻¹' U) where
  continuousOn i := (inducing_pullbackTotalSpaceEmbedding F E f).continuousOn_iff.2 <|
    continuousOn_id.prodMk ((hX.continuousOn i).comp f.continuous.continuousOn fun _ hy ↦ hy)
  linearIndependent hy := hX.linearIndependent hy
  span_eq hy := hX.span_eq hy

/-- **The pullback of a subbundle** `V` of `E` along `f` has continuous local frames of the same
size, as a family of subspaces of the fibres of the pullback of `E`. -/
theorem HasLocalSubbundleFrames.pullback (hV : HasLocalSubbundleFrames F ι V) (f : C(B', B)) :
    HasLocalSubbundleFrames F ι (E := (f : B' → B) *ᵖ E) fun y ↦ V (f y) :=
  hasLocalSubbundleFrames_iff.2 fun y ↦
    let ⟨U, hU, hy, _, hX⟩ := hasLocalSubbundleFrames_iff.1 hV (f y)
    ⟨f ⁻¹' U, hU.preimage f.continuous, hy, _, hX.pullback f⟩

/-- **A subbundle of an iterated pullback is one of the pullback along the composite.** If `V` is a
subbundle of the pullback of `E` along `f`, then `V (g x)` has continuous local frames of the same
size, as a family of subspaces of the fibres of the pullback of `E` along `f ∘ g`. -/
theorem HasLocalSubbundleFrames.pullback_comp {B'' : Type*} [TopologicalSpace B''] {f : C(B', B)}
    {V : Π y, Submodule 𝕜 (((f : B' → B) *ᵖ E) y)} (hV : HasLocalSubbundleFrames F ι V)
    (g : C(B'', B')) :
    HasLocalSubbundleFrames F ι (E := ((f.comp g : C(B'', B)) : B'' → B) *ᵖ E) fun x ↦ V (g x) :=
  hasLocalSubbundleFrames_iff.2 fun x ↦
    let ⟨U, hU, hx, X, hX⟩ := hasLocalSubbundleFrames_iff.1 hV (g x)
    ⟨g ⁻¹' U, hU.preimage g.continuous, hx, fun i x ↦ X i (g x),
      { continuousOn := fun i ↦
          (inducing_pullbackTotalSpaceEmbedding F E (f.comp g)).continuousOn_iff.2 <|
            continuousOn_id.prodMk <| (Pullback.continuous_lift F E f).comp_continuousOn <|
              (hX.continuousOn i).comp g.continuous.continuousOn fun _ hy ↦ hy
        linearIndependent := fun hx ↦ hX.linearIndependent hx
        span_eq := fun hx ↦ hX.span_eq hx }⟩

end Pullback

end TauCeti
