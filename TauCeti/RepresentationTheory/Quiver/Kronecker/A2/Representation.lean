/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Kronecker.AlmostSplit

/-!
# Finite-dimensional representations of `1 → 2`

The quiver `1 → 2` is the Kronecker quiver with one arrow, `Quiver.Kronecker Unit`. This file
names the full subcategory of its finite-dimensional representations over a field `k`, and in it
the simple representations `S₁` and `S₂` at the source and the target and the indecomposable
projective representation `P₁` at the source, of dimension vectors `(1, 0)`, `(0, 1)` and
`(1, 1)`. The short exact sequence `0 → S₂ → P₁ → S₁ → 0` of `TauCeti.kroneckerARSequence`
restricts to this subcategory. A subrepresentation of `P₁` has dimension at the source at most its
dimension at the target, as the arrow of `P₁` is injective. So of two summands of `P₁`, one has
dimension vector `(0, 0)` and is zero, and `P₁` is indecomposable.

## Main definitions

* `TauCeti.Quiver.Kronecker.A2Rep k`: the finite-dimensional representations of `1 → 2` over `k`.
* `TauCeti.Quiver.Kronecker.simpleSrc`, `TauCeti.Quiver.Kronecker.simpleTgt`,
  `TauCeti.Quiver.Kronecker.projSrc`: the representations `S₁`, `S₂` and `P₁`.
* `TauCeti.Quiver.Kronecker.simpleTgtToProjSrc`, `TauCeti.Quiver.Kronecker.projSrcToSimpleSrc`:
  the inclusion `S₂ → P₁` and the projection `P₁ → S₁`.
* `TauCeti.Quiver.Kronecker.a2Sequence`: the short complex `0 → S₂ → P₁ → S₁ → 0`.

## Main results

* `TauCeti.Quiver.Kronecker.shortExact_a2Sequence`: the sequence `0 → S₂ → P₁ → S₁ → 0` is short
  exact.
* `S₁` and `S₂` are simple, and `P₁` is projective in `A2Rep k` (instances).
* `TauCeti.Quiver.Kronecker.dimVector_projSrc`: `P₁` has dimension vector `(1, 1)`. Those of `S₁`
  and `S₂` are given by `TauCeti.dimVector_simpleRep`.
* `TauCeti.Quiver.Kronecker.isZero_iff_dimVector_eq_zero`: a representation in `A2Rep k` is zero
  exactly when its dimension vector vanishes.
* `TauCeti.Quiver.Kronecker.dimVector_src_le_tgt_of_mono`: a subrepresentation of `P₁` has
  dimension at the source at most its dimension at the target.
* `TauCeti.Quiver.Kronecker.indecomposable_projSrc`: `P₁` is indecomposable.

## Implementation notes

`simpleSrc`, `simpleTgt`, `projSrc` and `a2Sequence` carry `@[expose]`, as
`TauCeti.kroneckerARSequence` does: the *statements* of `simpleTgtToProjSrc_hom`,
`projSrcToSimpleSrc_hom`, `a2Sequence_f` and `a2Sequence_g` compare morphisms whose hom-types
agree only once these bodies reduce. For the same reason `a2Sequence_f` and `a2Sequence_g` are not
`@[simp]`: rewriting a map of `a2Sequence k` keeps its objects `(a2Sequence k).X₁`, …, and `simp`
cannot close what is left, not even `(a2Sequence k).f ≫ (a2Sequence k).g = 0`.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace TauCeti.Quiver.Kronecker

universe u

variable (k : Type u) [Field k]

/-- The finite-dimensional representations of the quiver `1 → 2`, the Kronecker quiver with one
arrow. -/
abbrev A2Rep : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} k (Quiver.Kronecker Unit))

/-- The simple representation `S₁` at the source. -/
@[expose] def simpleSrc : A2Rep k where
  obj := simpleRep k (Quiver.Kronecker Unit) src
  property := isFinDim_iff.mpr (finiteDimensional_simpleRep_obj src)

/-- The simple representation `S₂` at the target. -/
@[expose] def simpleTgt : A2Rep k where
  obj := simpleRep k (Quiver.Kronecker Unit) tgt
  property := isFinDim_iff.mpr (finiteDimensional_simpleRep_obj tgt)

/-- The indecomposable projective representation `P₁` at the source. It is projective in `A2Rep k`
(an instance) and indecomposable (`TauCeti.Quiver.Kronecker.indecomposable_projSrc`). -/
@[expose] def projSrc : A2Rep k where
  obj := indecProjRep k (Quiver.Kronecker Unit) src
  property := isFinDim_iff.mpr fun v ↦ by cases v <;> infer_instance

variable {k}

/-- The representation underlying `S₁` is the simple representation at the source. -/
@[simp]
theorem simpleSrc_obj : (simpleSrc k).obj = simpleRep k (Quiver.Kronecker Unit) src := (rfl)

/-- The representation underlying `S₂` is the simple representation at the target. -/
@[simp]
theorem simpleTgt_obj : (simpleTgt k).obj = simpleRep k (Quiver.Kronecker Unit) tgt := (rfl)

/-- The representation underlying `P₁` is the projective representation at the source. -/
@[simp]
theorem projSrc_obj : (projSrc k).obj = indecProjRep k (Quiver.Kronecker Unit) src := (rfl)

variable (k) in
/-- The inclusion `S₂ → P₁`. -/
def simpleTgtToProjSrc : simpleTgt k ⟶ projSrc k where
  hom := kroneckerSimpleTgtToIndecProjRep k Unit

/-- The inclusion `S₂ → P₁` is `TauCeti.kroneckerSimpleTgtToIndecProjRep`. -/
@[simp]
theorem simpleTgtToProjSrc_hom :
    (simpleTgtToProjSrc k).hom = kroneckerSimpleTgtToIndecProjRep k Unit := (rfl)

variable (k) in
/-- The projection `P₁ → S₁`. -/
def projSrcToSimpleSrc : projSrc k ⟶ simpleSrc k where
  hom := (kroneckerARSequence k Unit).g

/-- The projection `P₁ → S₁` is the second map of `TauCeti.kroneckerARSequence`. -/
@[simp]
theorem projSrcToSimpleSrc_hom :
    (projSrcToSimpleSrc k).hom = (kroneckerARSequence k Unit).g := (rfl)

variable (k) in
/-- The short complex `0 → S₂ → P₁ → S₁ → 0`, by the inclusion `S₂ → P₁` and the projection
`P₁ → S₁`. -/
@[expose] def a2Sequence : ShortComplex (A2Rep k) where
  X₁ := simpleTgt k
  X₂ := projSrc k
  X₃ := simpleSrc k
  f := simpleTgtToProjSrc k
  g := projSrcToSimpleSrc k
  zero := by
    -- `(f ≫ g).hom` is `f.hom ≫ g.hom` and `(0 : M ⟶ N).hom` is `0` in `A2Rep k`, by `rfl`
    ext1
    exact (kroneckerARSequence k Unit).zero

/-- The first object of `0 → S₂ → P₁ → S₁ → 0` is `S₂`. -/
@[simp]
theorem a2Sequence_X₁ : (a2Sequence k).X₁ = simpleTgt k := (rfl)

/-- The middle object of `0 → S₂ → P₁ → S₁ → 0` is `P₁`. -/
@[simp]
theorem a2Sequence_X₂ : (a2Sequence k).X₂ = projSrc k := (rfl)

/-- The last object of `0 → S₂ → P₁ → S₁ → 0` is `S₁`. -/
@[simp]
theorem a2Sequence_X₃ : (a2Sequence k).X₃ = simpleSrc k := (rfl)

/-- The first map of `0 → S₂ → P₁ → S₁ → 0` is the inclusion `S₂ → P₁`. -/
theorem a2Sequence_f : (a2Sequence k).f = simpleTgtToProjSrc k := (rfl)

/-- The second map of `0 → S₂ → P₁ → S₁ → 0` is the projection `P₁ → S₁`. -/
theorem a2Sequence_g : (a2Sequence k).g = projSrcToSimpleSrc k := (rfl)

/-- The sequence `0 → S₂ → P₁ → S₁ → 0` is short exact. -/
theorem shortExact_a2Sequence : (a2Sequence k).ShortExact :=
  -- `(a2Sequence k).map ι` and `kroneckerARSequence k Unit` have the same objects and maps:
  -- `ObjectProperty.ι_map` and the field `hom` of `simpleTgtToProjSrc` and `projSrcToSimpleSrc`
  -- are `rfl`
  (ShortExact.shortExact_map_iff (ObjectProperty.ι _)).1 (shortExact_kroneckerARSequence k Unit)

instance : Mono (simpleTgtToProjSrc k) :=
  shortExact_a2Sequence.mono_f

instance : Epi (projSrcToSimpleSrc k) :=
  shortExact_a2Sequence.epi_g

/-- The inclusion `S₂ → P₁` followed by the projection `P₁ → S₁` is zero. -/
@[reassoc (attr := simp)]
theorem simpleTgtToProjSrc_comp_projSrcToSimpleSrc :
    simpleTgtToProjSrc k ≫ projSrcToSimpleSrc k = 0 :=
  (a2Sequence k).zero

instance : Simple (simpleSrc k) :=
  have : Simple ((ObjectProperty.ι _).obj (simpleSrc k)) := by
    rw [ObjectProperty.ι_obj, simpleSrc_obj]
    infer_instance
  Functor.simple_of_simple_obj (ObjectProperty.ι _) _

instance : Simple (simpleTgt k) :=
  have : Simple ((ObjectProperty.ι _).obj (simpleTgt k)) := by
    rw [ObjectProperty.ι_obj, simpleTgt_obj]
    infer_instance
  Functor.simple_of_simple_obj (ObjectProperty.ι _) _

/-- `P₁` is projective in `A2Rep k`: it is projective among all representations
(`TauCeti.projective_indecProjRep`), and the inclusion of `A2Rep k` is full, faithful and preserves
epimorphisms. -/
instance : Projective (projSrc k) :=
  (ObjectProperty.ι _).projective_of_map_projective (by
    rw [ObjectProperty.ι_obj, projSrc_obj]
    infer_instance)

/-- A representation in `A2Rep k` is a zero object exactly when its dimension vector vanishes. -/
theorem isZero_iff_dimVector_eq_zero {M : A2Rep k} : IsZero M ↔ dimVector M.obj = 0 :=
  ⟨fun h ↦ dimVector_eq_zero_of_isZero ((ObjectProperty.ι _).map_isZero h), fun h ↦
    IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) M
      (isZero_of_dimVector_eq_zero (fun _ ↦ isFinDim_iff.mp M.property _) h)⟩

/-- `P₁` has dimension vector `(1, 1)`. -/
theorem dimVector_projSrc (i : Quiver.Kronecker Unit) : dimVector (projSrc k).obj i = 1 := by
  rw [projSrc_obj, dimVector_indecProjRep]
  cases i
  · exact Nat.card_unique
  · rw [Nat.card_congr Quiver.Kronecker.pathEquivArrow, Nat.card_unique]

/-- `P₁` is nonzero. -/
theorem not_isZero_projSrc : ¬ IsZero (projSrc k) := fun h ↦
  Simple.not_isZero (simpleTgt k) (h.of_mono (simpleTgtToProjSrc k))

/-- A subrepresentation of `P₁` has dimension at the source at most its dimension at the target. -/
theorem dimVector_src_le_tgt_of_mono {Y : A2Rep k} (i : Y ⟶ projSrc k) [Mono i] :
    dimVector Y.obj src ≤ dimVector Y.obj tgt := by
  have : Mono i.hom := by simpa using (ObjectProperty.ι _).map_mono i
  have : Mono ((projSrc k).obj.map (arrowPath ())) :=
    (ModuleCat.mono_iff_injective _).2 (by
      rw [projSrc_obj]
      exact indecProjRep_map_arrowPath_injective ())
  -- the arrow of `Y` followed by `i` at the target is `i` at the source followed by the arrow of
  -- `P₁`, a monomorphism, so the arrow of `Y` is one too
  have hY := (ModuleCat.mono_iff_injective _).1
    (mono_of_mono_fac (i.hom.naturality (arrowPath ())))
  have : FiniteDimensional k (Y.obj.obj ((Paths.of _).obj tgt)) := isFinDim_iff.mp Y.property _
  rw [dimVector_apply, dimVector_apply]
  exact LinearMap.finrank_le_finrank_of_injective hY

/-- **`P₁` is indecomposable.** A summand of `P₁` is a subrepresentation, of dimension at the source
at most its dimension at the target (`dimVector_src_le_tgt_of_mono`), and the dimension vectors of
two summands add up to `(1, 1)`. So one summand has dimension vector `(0, 0)` and is zero. -/
theorem indecomposable_projSrc : Indecomposable (projSrc k) := by
  refine ⟨not_isZero_projSrc, fun Y Z e ↦ ?_⟩
  have : PreservesBinaryBiproduct Y Z (ObjectProperty.ι _) :=
    preservesBinaryBiproduct_of_preservesBiproduct _ Y Z
  have hd : dimVector (projSrc k).obj = dimVector Y.obj + dimVector Z.obj :=
    (dimVector_eq_of_iso ((ObjectProperty.ι _).mapIso e ≪≫
      (ObjectProperty.ι _).mapBiprod Y Z)).trans
      (dimVector_biprod _ _ (fun _ ↦ isFinDim_iff.mp Y.property _)
        (fun _ ↦ isFinDim_iff.mp Z.property _))
  have hY := dimVector_src_le_tgt_of_mono (biprod.inl ≫ e.inv)
  have hZ := dimVector_src_le_tgt_of_mono (biprod.inr ≫ e.inv)
  have hs := congrFun hd src
  have ht := congrFun hd tgt
  rw [dimVector_projSrc, Pi.add_apply] at hs ht
  have hzero (M : A2Rep k) (h₁ : dimVector M.obj src = 0) (h₂ : dimVector M.obj tgt = 0) :
      IsZero M :=
    isZero_iff_dimVector_eq_zero.2 (funext fun i ↦ by cases i; exacts [h₁, h₂])
  rcases Nat.eq_zero_or_pos (dimVector Y.obj src) with h | h
  · exact .inl (hzero Y h (by omega))
  · exact .inr (hzero Z (by omega) (by omega))

end TauCeti.Quiver.Kronecker
