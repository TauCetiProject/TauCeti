/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.BasedTopologicalSpace
public import Mathlib.Topology.Connected.PathConnected
import TauCeti.Topology.Category.BasedTopologicalSpace.TrackSpace
import TauCeti.Topology.Coherent
import TauCeti.Topology.Homotopy.Homotopic.Rel
import TauCeti.Topology.Separation.Sigma

/-!
# The reduced mapping telescope

For a sequence of based maps `f n : X n ⟶ X (n + 1)`, the reduced mapping telescope is the quotient
of the disjoint union of the cylinders `X n × I` which glues the end `(x, 1)` of the `n`-th cylinder
to the beginning `(f n x, 0)` of the next one, and collapses all segments `{x₀} × I` over the
basepoints to the basepoint. A based map out of it is a sequence of based maps `X n → Z` together
with pointed homotopies from each to the composite of `f n` with the next.

The quotient is presented as the quotient by the kernel of a normalization, as in
`TauCeti.MappingCylinder`, so that the fibres of the quotient map are explicit. In particular the
telescope of a sequence of `T₁` spaces is `T₁`, and the telescope contains each `X n` as a closed
subspace as soon as the basepoints are closed.

## Main declarations

* `TauCeti.BasedTopologicalSpace.reducedTelescope`: the reduced mapping telescope, with its
  cylinders `TauCeti.BasedTopologicalSpace.reducedTelescope.cyl`, the inclusions
  `TauCeti.BasedTopologicalSpace.reducedTelescope.ι` of the spaces `X n`, and the universal property
  `TauCeti.BasedTopologicalSpace.reducedTelescope.desc`.
* `TauCeti.BasedTopologicalSpace.reducedTelescope.exists_comp_ι_eq_iff`: a sequence of based maps
  `X n → Z` extends to the telescope exactly when it is compatible up to pointed homotopy.
* `TauCeti.BasedTopologicalSpace.reducedTelescope.exists_homotopicRel_ι_comp`: if the `X n` are
  `T₁`, every based map from a compact space to the telescope factors, up to pointed homotopy,
  through a stage `X n`. A compact subset lies in finitely many cylinders
  (`TauCeti.BasedTopologicalSpace.reducedTelescope.exists_subset_iUnion_range_cyl`), and the first
  cylinder can be pushed into the next one.
* `TauCeti.BasedTopologicalSpace.reducedTelescope.tailIncl`,
  `TauCeti.BasedTopologicalSpace.reducedTelescope.tailProj`: the telescope of the sequence without
  its first space is a retract of the telescope, and a pointed homotopy equivalence
  (`TauCeti.BasedTopologicalSpace.reducedTelescope.homotopicRel_id_tailIncl_comp_tailProj`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.F (mapping
  telescopes) and Section 4.E.
-/

public section

noncomputable section

universe u

open Topology Set
open scoped unitInterval

namespace TauCeti.BasedTopologicalSpace

variable (X : ℕ → BasedTopologicalSpace.{u}) (f : ∀ n, Hom (X n) (X (n + 1)))

/-- The point `(x, 1)` of the `n`-th cylinder, moved to `(f n x, 0)` in the next one; the other
points are fixed. -/
private def telescopeShift (p : Σ n, (X n).carrier × I) : Σ n, (X n).carrier × I :=
  open Classical in if p.2.2 = 1 then ⟨p.1 + 1, f p.1 p.2.1, 0⟩ else p

private theorem telescopeShift_one (n : ℕ) (x : (X n).carrier) :
    telescopeShift X f ⟨n, x, 1⟩ = ⟨n + 1, f n x, 0⟩ :=
  ite_eq_left rfl

private theorem telescopeShift_of_ne_one (n : ℕ) (x : (X n).carrier) {t : I} (ht : t ≠ 1) :
    telescopeShift X f ⟨n, x, t⟩ = ⟨n, x, t⟩ :=
  ite_eq_right ht

/-- The points of the cylinders over the basepoints, moved to one point; the others are fixed. -/
private def telescopeCollapse (p : Σ n, (X n).carrier × I) : Σ n, (X n).carrier × I :=
  open Classical in if p.2.1 = (X p.1).basepoint then ⟨0, (X 0).basepoint, 0⟩ else p

private theorem telescopeCollapse_basepoint (n : ℕ) (t : I) :
    telescopeCollapse X ⟨n, (X n).basepoint, t⟩ = ⟨0, (X 0).basepoint, 0⟩ :=
  ite_eq_left rfl

/-- The normal form of a point of the disjoint union of the cylinders: the ends of the cylinders are
moved to the beginning of the next one, and then the points over the basepoints to one point. -/
private def telescopeNormalize (p : Σ n, (X n).carrier × I) : Σ n, (X n).carrier × I :=
  telescopeCollapse X (telescopeShift X f p)

/-- The **reduced mapping telescope** of a sequence of based maps. -/
def reducedTelescope : BasedTopologicalSpace.{u} where
  carrier := Quotient (Setoid.ker (telescopeNormalize X f))
  basepoint := Quotient.mk _ ⟨0, (X 0).basepoint, 0⟩

namespace reducedTelescope

/-- The `n`-th cylinder of the telescope. -/
def cyl (n : ℕ) : C((X n).carrier × I, (reducedTelescope X f).carrier) where
  toFun p := Quotient.mk _ ⟨n, p⟩
  continuous_toFun := continuous_quotient_mk'.comp continuous_sigmaMk

/-- The cylinders cover the telescope, which carries the quotient topology. -/
theorem isQuotientMap_cyl :
    IsQuotientMap fun p : Σ n, (X n).carrier × I ↦ cyl X f p.1 p.2 :=
  isQuotientMap_quotient_mk'

/-- Every point of the telescope lies in a cylinder. -/
theorem exists_cyl_eq (z : (reducedTelescope X f).carrier) : ∃ n p, cyl X f n p = z :=
  let ⟨⟨n, p⟩, h⟩ := (isQuotientMap_cyl X f).surjective z
  ⟨n, p, h⟩

/-- Two points of the cylinders have the same image exactly when their normal forms agree. -/
private theorem cyl_eq_cyl_iff {n m : ℕ} {p : (X n).carrier × I} {q : (X m).carrier × I} :
    cyl X f n p = cyl X f m q ↔ telescopeNormalize X f ⟨n, p⟩ = telescopeNormalize X f ⟨m, q⟩ :=
  Quotient.eq (r := Setoid.ker (telescopeNormalize X f))

/-- The end of a cylinder is glued to the beginning of the next one. -/
@[simp]
theorem cyl_one (n : ℕ) (x : (X n).carrier) :
    cyl X f n (x, 1) = cyl X f (n + 1) (f n x, 0) := by
  rw [cyl_eq_cyl_iff, telescopeNormalize, telescopeNormalize, telescopeShift_one,
    telescopeShift_of_ne_one X f _ _ zero_ne_one]

/-- The segments over the basepoints are collapsed to the basepoint. -/
@[simp]
theorem cyl_basepoint (n : ℕ) (t : I) :
    cyl X f n ((X n).basepoint, t) = (reducedTelescope X f).basepoint := by
  refine (cyl_eq_cyl_iff X f (m := 0) (q := ((X 0).basepoint, 0))).2 ?_
  rw [telescopeNormalize, telescopeNormalize, telescopeShift_of_ne_one X f _ _ zero_ne_one,
    telescopeCollapse_basepoint]
  by_cases ht : t = 1
  · rw [ht, telescopeShift_one, (f n).map_basepoint_apply, telescopeCollapse_basepoint]
  · rw [telescopeShift_of_ne_one X f _ _ ht, telescopeCollapse_basepoint]

/-- When two points of the cylinders, the second one not at the end of its cylinder, have the same
image in the telescope: both lie over the basepoint, or they are equal, or the first one is the end
of a cylinder and is glued to the second one. -/
theorem cyl_eq_cyl_iff_of_ne_one {p q : Σ n, (X n).carrier × I} (hq : q.2.2 ≠ 1) :
    cyl X f p.1 p.2 = cyl X f q.1 q.2 ↔
      (cyl X f p.1 p.2 = (reducedTelescope X f).basepoint ∧ q.2.1 = (X q.1).basepoint) ∨
        p = q ∨ p.2.2 = 1 ∧ ⟨p.1 + 1, f p.1 p.2.1, 0⟩ = q := by
  constructor
  · intro h
    have hn := (cyl_eq_cyl_iff X f).1 h
    rw [telescopeNormalize, telescopeNormalize, telescopeShift_of_ne_one X f _ _ hq] at hn
    by_cases hb : q.2.1 = (X q.1).basepoint
    · exact Or.inl ⟨h.trans (by rw [← Prod.mk.eta (p := q.2), hb, cyl_basepoint]), hb⟩
    · have hs : telescopeShift X f p = q := by
        rw [telescopeCollapse, telescopeCollapse, ite_eq_right hb] at hn
        split_ifs at hn
        · exact (hb (by obtain ⟨n, x, t⟩ := q; cases hn; rfl)).elim
        · exact hn
      by_cases hp : p.2.2 = 1
      · exact Or.inr (Or.inr ⟨hp, by rwa [telescopeShift, ite_eq_left hp] at hs⟩)
      · exact Or.inr (Or.inl (by rwa [telescopeShift, ite_eq_right hp] at hs))
  · rintro (⟨h, hb⟩ | rfl | ⟨hp, rfl⟩)
    · rw [h, ← Prod.mk.eta (p := q.2), hb, cyl_basepoint]
    · rfl
    · rw [← cyl_one, ← hp]

/-- The points of the cylinders which are sent to the basepoint of the telescope. -/
@[simp]
theorem cyl_eq_basepoint_iff {n : ℕ} {x : (X n).carrier} {t : I} :
    cyl X f n (x, t) = (reducedTelescope X f).basepoint ↔
      x = (X n).basepoint ∨ t = 1 ∧ f n x = (X (n + 1)).basepoint := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases ht : t = 1
    · subst ht
      have h' : cyl X f n ((X n).basepoint, 1) = cyl X f (n + 1) (f n x, 0) := by
        rw [cyl_basepoint, ← cyl_one, h]
      rcases (cyl_eq_cyl_iff_of_ne_one X f (p := ⟨n, (X n).basepoint, 1⟩)
        (q := ⟨n + 1, f n x, 0⟩) zero_ne_one).1 h' with h | h | h
      · exact Or.inr ⟨rfl, h.2⟩
      · simp at h
      · simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq, and_true] at h
        exact Or.inr ⟨rfl, h.symm.trans (f n).map_basepoint_apply⟩
    · have h' : cyl X f n ((X n).basepoint, 0) = cyl X f n (x, t) := by rw [cyl_basepoint, h]
      rcases (cyl_eq_cyl_iff_of_ne_one X f (p := ⟨n, (X n).basepoint, 0⟩)
        (q := ⟨n, x, t⟩) ht).1 h' with h | h | h
      · exact Or.inl h.2
      · simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at h
        exact Or.inl h.1.symm
      · exact (zero_ne_one h.1).elim
  · rintro (rfl | ⟨rfl, h⟩)
    · exact cyl_basepoint X f n t
    · rw [cyl_one, h, cyl_basepoint]

/-- A closed subset of the disjoint union of the cylinders which avoids their ends has closed image
in the telescope, when the basepoints of the sequence are closed. -/
private theorem isClosed_image_of_forall_ne_one
    (hX : ∀ n, IsClosed ({(X n).basepoint} : Set (X n).carrier))
    {S : Set (Σ n, (X n).carrier × I)} (hS : IsClosed S) (hS₁ : ∀ p ∈ S, p.2.2 ≠ 1) :
    IsClosed ((fun p : Σ n, (X n).carrier × I ↦ cyl X f p.1 p.2) '' S) := by
  rw [← (isQuotientMap_cyl X f).isClosed_preimage, isClosed_sigma_iff]
  intro k
  have hb : IsClosed (cyl X f k ⁻¹' {(reducedTelescope X f).basepoint}) := by
    have : cyl X f k ⁻¹' {(reducedTelescope X f).basepoint} =
        Prod.fst ⁻¹' {(X k).basepoint} ∪
          (Prod.snd ⁻¹' {1} ∩ (f k ∘ Prod.fst) ⁻¹' {(X (k + 1)).basepoint}) :=
      Set.ext fun _ ↦ cyl_eq_basepoint_iff X f
    rw [this]
    exact ((hX k).preimage continuous_fst).union
      ((isClosed_singleton.preimage continuous_snd).inter
        ((hX (k + 1)).preimage ((map_continuous (f k)).comp continuous_fst)))
  -- The preimage in the `k`-th cylinder consists of the points of `S`, the ends which are glued to
  -- points of `S`, and, if `S` contains a point over a basepoint, those sent to the basepoint.
  have : Sigma.mk (β := fun n ↦ (X n).carrier × I) k ⁻¹'
        ((fun p : Σ n, (X n).carrier × I ↦ cyl X f p.1 p.2) ⁻¹'
          ((fun p : Σ n, (X n).carrier × I ↦ cyl X f p.1 p.2) '' S)) =
      (cyl X f k ⁻¹' {(reducedTelescope X f).basepoint} ∩
          {_p | ∃ q ∈ S, q.2.1 = (X q.1).basepoint}) ∪
        (Sigma.mk (β := fun n ↦ (X n).carrier × I) k ⁻¹' S ∪ (Prod.snd ⁻¹' {1} ∩
          (fun p : (X k).carrier × I ↦ (⟨k + 1, f k p.1, 0⟩ : Σ n, (X n).carrier × I)) ⁻¹' S)) := by
    ext p
    constructor
    · rintro ⟨q, hq, h⟩
      rcases (cyl_eq_cyl_iff_of_ne_one X f (p := ⟨k, p⟩) (hS₁ q hq)).1 h.symm with h | h | h
      · exact Or.inl ⟨h.1, q, hq, h.2⟩
      · exact Or.inr (Or.inl (mem_preimage.2 (h.symm ▸ hq)))
      · exact Or.inr (Or.inr ⟨h.1, mem_preimage.2 (h.2.symm ▸ hq)⟩)
    · rintro (⟨h, q, hq, hb⟩ | h | ⟨h, h'⟩)
      · exact ⟨q, hq, ((cyl_eq_cyl_iff_of_ne_one X f (p := ⟨k, p⟩) (hS₁ q hq)).2
          (Or.inl ⟨h, hb⟩)).symm⟩
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h', ((cyl_eq_cyl_iff_of_ne_one X f (p := ⟨k, p⟩) (hS₁ _ h')).2
          (Or.inr (Or.inr ⟨h, rfl⟩))).symm⟩
  rw [this]
  refine (hb.inter isClosed_const).union ((hS.preimage continuous_sigmaMk).union
    ((isClosed_singleton.preimage continuous_snd).inter (hS.preimage ?_)))
  exact continuous_sigmaMk.comp (((map_continuous (f k)).comp continuous_fst).prodMk
    continuous_const)

/-- The telescope of a sequence of `T₁` spaces is `T₁`. -/
instance [∀ n, T1Space (X n).carrier] : T1Space (reducedTelescope X f).carrier := by
  -- Every point is the image of a point which is not the end of its cylinder.
  have h (z : (reducedTelescope X f).carrier) : ∃ n x t, t ≠ 1 ∧ cyl X f n (x, t) = z := by
    obtain ⟨n, ⟨x, t⟩, rfl⟩ := exists_cyl_eq X f z
    by_cases ht : t = 1
    · exact ⟨n + 1, f n x, 0, zero_ne_one, by rw [ht, cyl_one]⟩
    · exact ⟨n, x, t, ht, rfl⟩
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨n, x, t, ht, rfl⟩ := h z
  simpa using isClosed_image_of_forall_ne_one X f (fun _ ↦ isClosed_singleton)
    (S := {⟨n, x, t⟩}) isClosed_singleton
    (by simpa using ht)

/-- The inclusion of the `n`-th space, as the beginning of the `n`-th cylinder. -/
def ι (n : ℕ) : Hom (X n) (reducedTelescope X f) :=
  ⟨(cyl X f n).comp ⟨fun x ↦ (x, 0), by fun_prop⟩, cyl_basepoint X f n 0⟩

/-- The inclusion of the `n`-th space sends `x` to the point `(x, 0)` of the `n`-th cylinder, which
is the normal form for `simp`. -/
@[simp]
theorem ι_apply (n : ℕ) (x : (X n).carrier) :
    ι X f n x = cyl X f n (x, 0) :=
  (rfl)

/-- The inclusions of the stages are injective. -/
theorem ι_injective (n : ℕ) : Function.Injective (ι X f n) := by
  intro x y h
  rw [ι_apply, ι_apply] at h
  rcases (cyl_eq_cyl_iff_of_ne_one X f (p := ⟨n, x, 0⟩) (q := ⟨n, y, 0⟩) zero_ne_one).1 h with
    h | h | h
  · rcases (cyl_eq_basepoint_iff X f).1 h.1 with h' | h'
    · exact h'.trans h.2.symm
    · exact (zero_ne_one h'.1).elim
  · simpa using h
  · exact (zero_ne_one h.1).elim

/-- The stages of the telescope are closed subspaces, if the basepoints of the sequence are
closed. -/
theorem isClosedEmbedding_ι (hX : ∀ n, IsClosed ({(X n).basepoint} : Set (X n).carrier)) (n : ℕ) :
    IsClosedEmbedding (ι X f n) := by
  refine .of_continuous_injective_isClosedMap (map_continuous _) (ι_injective X f n) fun C hC ↦ ?_
  have hS : IsClosed (Sigma.mk (β := fun n ↦ (X n).carrier × I) n '' (C ×ˢ {0})) :=
    isClosedMap_sigmaMk _ (hC.prod isClosed_singleton)
  convert isClosed_image_of_forall_ne_one X f hX hS (by
    rintro _ ⟨p, hp, rfl⟩ h
    exact zero_ne_one (hp.2.symm.trans h)) using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩, (ι_apply X f n x).symm⟩
  · rintro ⟨_, ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, hx, ι_apply X f n x⟩

/-- The inclusion of a stage is pointed homotopic to `f n` followed by the inclusion of the next
stage. -/
theorem homotopicRel_ι_ι_comp (n : ℕ) :
    (ι X f n).toContinuousMap.HomotopicRel
      ((ι X f (n + 1)).toContinuousMap.comp (f n).toContinuousMap) {(X n).basepoint} :=
  ⟨{ toFun p := cyl X f n (p.2, p.1)
     map_zero_left x := by simp
     map_one_left x := by simp
     prop' t x hx := by simp [Set.mem_singleton_iff.1 hx] }⟩

section Desc

variable {X f} {Z : BasedTopologicalSpace.{u}} (H : ∀ n, C((X n).carrier × I, Z.carrier))
  (h₁ : ∀ n x, H n (x, 1) = H (n + 1) (f n x, 0))
  (h₀ : ∀ n t, H n ((X n).basepoint, t) = Z.basepoint)

include h₁ h₀ in
private theorem eq_of_telescopeNormalize_eq (p : Σ n, (X n).carrier × I) :
    H p.1 p.2 = H (telescopeNormalize X f p).1 (telescopeNormalize X f p).2 := by
  have hc (q : Σ n, (X n).carrier × I) :
      H q.1 q.2 = H (telescopeCollapse X q).1 (telescopeCollapse X q).2 := by
    obtain ⟨n, x, t⟩ := q
    by_cases hx : x = (X n).basepoint
    · rw [hx, telescopeCollapse_basepoint, h₀, h₀]
    · rw [telescopeCollapse, ite_eq_right hx]
  rw [telescopeNormalize, ← hc]
  obtain ⟨n, x, t⟩ := p
  by_cases ht : t = 1
  · rw [ht, telescopeShift_one, h₁]
  · rw [telescopeShift_of_ne_one X f _ _ ht]

/-- **Based maps out of the telescope**: a sequence of pointed homotopies `H n` on the `X n`, each
ending where the next, composed with `f n`, begins. -/
def desc : Hom (reducedTelescope X f) Z where
  toContinuousMap :=
    ⟨Quotient.lift (fun p ↦ H p.1 p.2) fun p q h ↦
      (eq_of_telescopeNormalize_eq H h₁ h₀ p).trans <|
        (congrArg (fun r ↦ H r.1 r.2) (Setoid.ker_def.1 h)).trans
          (eq_of_telescopeNormalize_eq H h₁ h₀ q).symm,
      (continuous_sigma fun n ↦ (H n).continuous).quotient_lift _⟩
  map_basepoint := h₀ 0 0

@[simp]
theorem desc_cyl (n : ℕ) (p : (X n).carrier × I) :
    desc H h₁ h₀ (cyl X f n p) = H n p :=
  (rfl)

/-- Two based maps out of the telescope agree if they agree on the cylinders. -/
@[ext]
theorem hom_ext {g h : Hom (reducedTelescope X f) Z}
    (w : ∀ n p, g (cyl X f n p) = h (cyl X f n p)) : g = h :=
  DFunLike.ext _ _ fun z ↦ by
    obtain ⟨n, p, rfl⟩ := exists_cyl_eq X f z
    exact w n p

/-- **The telescope as a weak colimit**: based maps `h n : X n → Z` are the restrictions of a based
map out of the telescope exactly when each `h n` is pointed homotopic to the composite of `f n` with
`h (n + 1)`. -/
theorem exists_comp_ι_eq_iff (h : ∀ n, Hom (X n) Z) :
    (∃ d : Hom (reducedTelescope X f) Z, ∀ n, d.comp (ι X f n) = h n) ↔
      ∀ n, (h n).toContinuousMap.HomotopicRel
        ((h (n + 1)).toContinuousMap.comp (f n).toContinuousMap) {(X n).basepoint} := by
  constructor
  · rintro ⟨d, hd⟩ n
    simpa [← hd, ContinuousMap.comp_assoc] using
      (homotopicRel_ι_ι_comp X f n).comp_continuousMap d.toContinuousMap
  · intro H
    refine ⟨desc (fun n ↦ (H n).some.toContinuousMap.comp .prodSwap) (fun n x ↦ by simp)
      fun n t ↦ ((H n).some.eq_fst t rfl).trans (h n).map_basepoint, fun n ↦
        DFunLike.ext _ _ fun x ↦ (Hom.comp_apply _ _ x).trans <|
          (congrArg _ (ι_apply X f n x)).trans <|
            (desc_cyl _ _ _ n (x, 0)).trans ((H n).some.apply_zero x)⟩

end Desc

/-- The telescope of a sequence of path-connected spaces is path-connected. -/
instance [∀ n, PathConnectedSpace (X n).carrier] :
    PathConnectedSpace (reducedTelescope X f).carrier := by
  refine ⟨⟨(reducedTelescope X f).basepoint⟩, fun z w ↦ ?_⟩
  have h (z : (reducedTelescope X f).carrier) : Joined (reducedTelescope X f).basepoint z := by
    obtain ⟨n, ⟨x, t⟩, rfl⟩ := exists_cyl_eq X f z
    rw [← cyl_basepoint X f n t]
    exact (PathConnectedSpace.joined (X n).basepoint x).map (f := fun x ↦ cyl X f n (x, t))
      (by fun_prop)
  exact (h z).symm.trans (h w)

/-! ### Compact subsets -/

/-- The union of the first stage and the first `N` cylinders. -/
private def initialPart (N : ℕ) : Set (reducedTelescope X f).carrier :=
  range (ι X f 0) ∪ ⋃ k < N, range (cyl X f k)

private theorem monotone_initialPart : Monotone (initialPart X f) := fun _ _ h ↦
  union_subset_union_right _ <|
    iUnion_mono fun _ ↦ iUnion_mono' fun hk ↦ ⟨lt_of_lt_of_le hk h, subset_rfl⟩

private theorem cyl_mem_initialPart {k N : ℕ} (h : k < N) (p : (X k).carrier × I) :
    cyl X f k p ∈ initialPart X f N :=
  Or.inr (mem_iUnion₂.2 ⟨k, h, mem_range_self p⟩)

private theorem isCoherentWith_initialPart : IsCoherentWith (range (initialPart X f)) := by
  refine ⟨fun U hU ↦ ?_⟩
  rw [← (isQuotientMap_cyl X f).isOpen_preimage, isOpen_sigma_iff]
  exact fun k ↦ (hU _ (mem_range_self (k + 1))).preimage
    ((cyl X f k).continuous.subtype_mk fun p ↦ cyl_mem_initialPart X f k.lt_succ_self p)

private theorem exists_subset_initialPart [∀ n, T1Space (X n).carrier]
    {K : Set (reducedTelescope X f).carrier} (hK : IsCompact K) : ∃ N, K ⊆ initialPart X f N :=
  (isCoherentWith_initialPart X f).exists_subset_of_isCompact (monotone_initialPart X f)
    (eq_univ_of_forall fun z ↦
      have ⟨k, _, hp⟩ := exists_cyl_eq X f z
      mem_iUnion.2 ⟨k + 1, hp ▸ cyl_mem_initialPart X f k.lt_succ_self _⟩) hK

/-- **Compact subsets lie in finitely many cylinders**, if the spaces of the sequence are `T₁`. -/
theorem exists_subset_iUnion_range_cyl [∀ n, T1Space (X n).carrier]
    {K : Set (reducedTelescope X f).carrier} (hK : IsCompact K) :
    ∃ N, K ⊆ ⋃ k < N, range (cyl X f k) := by
  obtain ⟨N, hN⟩ := exists_subset_initialPart X f hK
  refine ⟨N + 1, hN.trans (union_subset ?_ ?_)⟩
  · rintro _ ⟨x, rfl⟩
    exact mem_iUnion₂.2 ⟨0, N.succ_pos, (x, 0), (ι_apply X f 0 x).symm⟩
  · exact iUnion₂_subset fun k hk ↦ subset_iUnion₂_of_subset k (hk.trans N.lt_succ_self) subset_rfl

/-! ### The telescope of the tail of the sequence -/

/-- The inclusion of the telescope of the sequence which starts at `X 1`. It is a pointed homotopy
equivalence, with homotopy inverse `TauCeti.BasedTopologicalSpace.reducedTelescope.tailProj`. -/
def tailIncl :
    Hom (reducedTelescope (fun n ↦ X (n + 1)) fun n ↦ f (n + 1)) (reducedTelescope X f) :=
  desc (fun n ↦ cyl X f (n + 1)) (fun n ↦ cyl_one X f (n + 1)) fun n ↦ cyl_basepoint X f (n + 1)

@[simp]
theorem tailIncl_cyl (n : ℕ) (p : (X (n + 1)).carrier × I) :
    tailIncl X f (cyl (fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) n p) = cyl X f (n + 1) p := by
  rw [tailIncl, desc_cyl]

/-- The inclusion of the telescope of the tail restricts to the inclusions of the stages. -/
theorem tailIncl_comp_ι (n : ℕ) :
    (tailIncl X f).comp (ι (fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) n) = ι X f (n + 1) :=
  DFunLike.ext _ _ fun x ↦ (Hom.comp_apply _ _ x).trans <| by
    rw [ι_apply, tailIncl_cyl, ι_apply]

/-- The cylinders of the map which pushes the first cylinder to its end. -/
private def tailProjCyl : ∀ n, C((X n).carrier × I,
    (reducedTelescope (fun n ↦ X (n + 1)) fun n ↦ f (n + 1)).carrier)
  | 0 => (ι (fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) 0).toContinuousMap.comp
      ((f 0).toContinuousMap.comp .fst)
  | n + 1 => cyl (fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) n

/-- The map to the telescope of the sequence which starts at `X 1` which pushes the first cylinder
to its end: it sends `(x, t)` in the first cylinder to `f 0 x`, and is the identity on the
others. -/
def tailProj :
    Hom (reducedTelescope X f) (reducedTelescope (fun n ↦ X (n + 1)) fun n ↦ f (n + 1)) :=
  desc (tailProjCyl X f)
    (fun
      -- On the first cylinder `tailProjCyl` is, by definition, `f 0` followed by the first stage.
      | 0, x => (ι_apply (fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) 0 (f 0 x))
      | n + 1, x => cyl_one (fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) n x)
    (fun
      | 0, _ => (congrArg _ (f 0).map_basepoint).trans
          (ι (fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) 0).map_basepoint
      | n + 1, t => cyl_basepoint (fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) n t)

/-- On the first cylinder `tailProj` is the projection to `X 0` followed by `f 0`. -/
@[simp]
theorem tailProj_cyl_zero (p : (X 0).carrier × I) :
    tailProj X f (cyl X f 0 p) =
      cyl (fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) 0 (f 0 p.1, 0) := by
  rw [tailProj, desc_cyl]
  -- The definition of `tailProjCyl` on the first cylinder.
  exact ι_apply (fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) 0 (f 0 p.1)

@[simp]
theorem tailProj_cyl_succ (k : ℕ) (p : (X (k + 1)).carrier × I) :
    tailProj X f (cyl X f (k + 1) p) = cyl (fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) k p := by
  rw [tailProj, desc_cyl, tailProjCyl]

/-- The telescope of the tail is a retract of the telescope. -/
@[simp]
theorem tailProj_comp_tailIncl :
    (tailProj X f).comp (tailIncl X f) =
      Hom.id (reducedTelescope (fun n ↦ X (n + 1)) fun n ↦ f (n + 1)) :=
  hom_ext fun n p ↦ by simp

private theorem tailProj_mem_initialPart {N : ℕ} {z : (reducedTelescope X f).carrier}
    (hz : z ∈ initialPart X f (N + 1)) :
    tailProj X f z ∈ initialPart (fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) N := by
  have h₀ (p) : tailProj X f (cyl X f 0 p) ∈
      initialPart (fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) N :=
    Or.inl ⟨f 0 p.1, (ι_apply _ _ 0 _).trans (tailProj_cyl_zero X f p).symm⟩
  rcases hz with ⟨x, rfl⟩ | hz
  · rw [ι_apply]
    exact h₀ (x, 0)
  · simp only [mem_iUnion] at hz
    obtain ⟨k, hk, p, rfl⟩ := hz
    cases k with
    | zero => exact h₀ p
    | succ k =>
      rw [tailProj_cyl_succ]
      exact cyl_mem_initialPart (fun n ↦ X (n + 1)) (fun n ↦ f (n + 1))
        (Nat.lt_of_succ_lt_succ hk) p

/-- The homotopy on the cylinders which pushes the first cylinder to its end. -/
private def pushCyl : ∀ n, C(((X n).carrier × I) × I, (reducedTelescope X f).carrier)
  | 0 => (cyl X f 0).comp ⟨fun p ↦ (p.1.1, max p.1.2 p.2), by fun_prop⟩
  | n + 1 => (cyl X f (n + 1)).comp .fst

private theorem pushCyl_one (n : ℕ) (x : (X n).carrier) (s : I) :
    pushCyl X f n ((x, 1), s) = pushCyl X f (n + 1) ((f n x, 0), s) := by
  cases n <;> simp [pushCyl, max_eq_left (unitInterval.le_one' (t := s))]

private theorem pushCyl_basepoint (n : ℕ) (t s : I) :
    pushCyl X f n (((X n).basepoint, t), s) = (reducedTelescope X f).basepoint := by
  cases n <;> simp [pushCyl]

/-- Pushing the first cylinder to its end is pointed homotopic to the identity. With
`TauCeti.BasedTopologicalSpace.reducedTelescope.tailProj_comp_tailIncl` this makes the inclusion of
the telescope of the tail a pointed homotopy equivalence. -/
theorem homotopicRel_id_tailIncl_comp_tailProj :
    (ContinuousMap.id (reducedTelescope X f).carrier).HomotopicRel
      ((tailIncl X f).toContinuousMap.comp (tailProj X f).toContinuousMap)
      {(reducedTelescope X f).basepoint} := by
  -- The homotopy is a based map to the track space, given on the cylinders by `pushCyl`.
  let G : Hom (reducedTelescope X f) (trackSpace (reducedTelescope X f)) :=
    desc (fun n ↦ (pushCyl X f n).curry)
      (fun n x ↦ ContinuousMap.ext fun s ↦ pushCyl_one X f n x s)
      fun n t ↦ ContinuousMap.ext fun s ↦ pushCyl_basepoint X f n t s
  have hG (n p s) : G (cyl X f n p) s = pushCyl X f n (p, s) :=
    DFunLike.congr_fun (desc_cyl (Z := trackSpace _) _ _ _ n p) s
  suffices h : (Hom.id _).toContinuousMap.HomotopicRel
      ((tailIncl X f).comp (tailProj X f)).toContinuousMap {(reducedTelescope X f).basepoint} by
    simpa using h
  refine ⟨trackSpace.homotopyRel G (fun z ↦ ?_) fun z ↦ ?_⟩
  · obtain ⟨n, p, rfl⟩ := exists_cyl_eq X f z
    rw [hG]
    cases n <;> simp [pushCyl]
  · obtain ⟨n, p, rfl⟩ := exists_cyl_eq X f z
    rw [hG]
    cases n <;>
      simp [pushCyl, max_eq_right unitInterval.le_one']

/-! ### Compact spaces map into a stage -/

private theorem exists_homotopicRel_ι_comp_of_forall_mem (N : ℕ) :
    ∀ (X : ℕ → BasedTopologicalSpace.{u}) (f : ∀ n, Hom (X n) (X (n + 1)))
      (_ : ∀ n, IsClosed ({(X n).basepoint} : Set (X n).carrier)) {K : BasedTopologicalSpace.{u}}
      (g : Hom K (reducedTelescope X f)) (_ : ∀ x, g x ∈ initialPart X f N),
      ∃ (n : ℕ) (g' : Hom K (X n)), g.toContinuousMap.HomotopicRel
        ((ι X f n).toContinuousMap.comp g'.toContinuousMap) {K.basepoint} := by
  induction N with
  | zero =>
    intro X f hX K g hg
    -- The first stage is a closed subspace, so `g` factors through it.
    choose g' hg' using fun x ↦ (by simpa [initialPart] using hg x : ∃ y, ι X f 0 y = g x)
    have hι := isClosedEmbedding_ι X f hX 0
    have hc : Continuous g' := hι.isInducing.continuous_iff.2 <| by
      simpa only [Function.comp_def, hg'] using map_continuous g
    refine ⟨0, ⟨⟨g', hc⟩, ι_injective X f 0 ?_⟩, ?_⟩
    · simp [hg']
    · convert ContinuousMap.HomotopicRel.refl _
      exact ContinuousMap.ext hg'
  | succ N ih =>
    intro X f hX K g hg
    obtain ⟨n, g', h⟩ := ih (fun n ↦ X (n + 1)) (fun n ↦ f (n + 1)) (fun n ↦ hX (n + 1))
      ((tailProj X f).comp g) fun x ↦ by simpa using tailProj_mem_initialPart X f (hg x)
    have h' := h.comp_continuousMap (tailIncl X f).toContinuousMap
    rw [← ContinuousMap.comp_assoc, ← Hom.toContinuousMap_comp (tailIncl X f) (ι _ _ n),
      tailIncl_comp_ι] at h'
    refine ⟨n + 1, g', .trans ?_ h'⟩
    simpa [ContinuousMap.comp_assoc] using
      ((homotopicRel_id_tailIncl_comp_tailProj X f).precomp g.toContinuousMap).mono
        (singleton_subset_iff.2 g.map_basepoint)

/-- **Maps with compact image factor through a stage.** If the spaces of the sequence are `T₁`,
every based map to the telescope whose image is compact is pointed homotopic to one which factors
through the inclusion of a stage. -/
theorem exists_homotopicRel_ι_comp_of_isCompact_range [∀ n, T1Space (X n).carrier]
    {K : BasedTopologicalSpace.{u}} (g : Hom K (reducedTelescope X f))
    (hg : IsCompact (range g)) :
    ∃ (n : ℕ) (g' : Hom K (X n)), g.toContinuousMap.HomotopicRel
      ((ι X f n).toContinuousMap.comp g'.toContinuousMap) {K.basepoint} :=
  have ⟨N, hN⟩ := exists_subset_initialPart X f hg
  exists_homotopicRel_ι_comp_of_forall_mem N X f (fun _ ↦ isClosed_singleton) g
    fun x ↦ hN (mem_range_self x)

/-- **Compact spaces map into a stage.** If the spaces of the sequence are `T₁`, every based map
from a compact space to the telescope is pointed homotopic to one which factors through the
inclusion of a stage. -/
theorem exists_homotopicRel_ι_comp [∀ n, T1Space (X n).carrier] {K : BasedTopologicalSpace.{u}}
    [CompactSpace K.carrier] (g : Hom K (reducedTelescope X f)) :
    ∃ (n : ℕ) (g' : Hom K (X n)), g.toContinuousMap.HomotopicRel
      ((ι X f n).toContinuousMap.comp g'.toContinuousMap) {K.basepoint} :=
  exists_homotopicRel_ι_comp_of_isCompact_range X f g (isCompact_range (map_continuous g))

end reducedTelescope

end TauCeti.BasedTopologicalSpace
