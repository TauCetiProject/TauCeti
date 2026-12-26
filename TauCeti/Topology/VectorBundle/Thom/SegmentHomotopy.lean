/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Segment
public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Topology.VectorBundle.Section.Basic
public import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Analysis.Convex.Segment.Basic

/-!
# Straight-line homotopies of maps into a Thom pair

Let `E → B` be a real vector bundle with Thom pair `(E, E₀)`, `E₀` the complement of the zero
section, and let `φ ψ : P ⟶ (E, E₀)` be two maps of pairs out of a topological pair `P = (X, A)`
that lie over the same point of `B` at every point of `X`: `φ x = s x` and `ψ x = t x` in the fibre
over `b x`. The fibrewise segment `(1 - τ) • s x + τ • t x` between them is continuous in `(τ, x)`.
If for every `x ∈ A` the segment from `s x` to `t x` avoids `0`, it keeps `A` inside `E₀`, so it is
a homotopy of maps of pairs from `φ` to `ψ` (`TauCeti.thomPairSegmentHomotopy`). In particular `φ`
and `ψ` induce the same maps on relative singular homology and cohomology
(`TauCeti.thomPair_singularHomologyMap_eq_of_forall_zero_notMem_segment`,
`TauCeti.thomPair_singularCohomologyMap_eq_of_forall_zero_notMem_segment`).

The segment avoids `0` when `t x` is a positive multiple of the nonzero vector `s x`. So if `ψ`
rescales `φ` fibrewise by a positive factor at the points of `A`, the segment is a homotopy of maps
of pairs from `φ` to `ψ` (`TauCeti.thomPairSmulHomotopy`), and both maps induce the same maps on
relative singular homology and cohomology
(`TauCeti.thomPair_singularHomologyMap_eq_of_forall_pos_smul`,
`TauCeti.thomPair_singularCohomologyMap_eq_of_forall_pos_smul`). No continuity of the factor is
needed.
This is how a map of pairs into a Thom pair that is fibrewise a positive multiple of a fibrewise
linear map, such as a radial normalization onto a disc-sphere pair, is compared with that linear
map.

## References

* J. W. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton (1963), §3, Remark 3.3
  and Lemma 3.6.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Set

universe w v u

namespace TauCeti

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {P : TopPair.{w}} {φ ψ : P ⟶ thomPair F E} {b : P.fst → B} {s t : ∀ x, E (b x)}

/-- The fibrewise segment `(τ, x) ↦ (1 - τ) • s x + τ • t x` between two continuous maps into the
total space of a vector bundle lying over the same base map `b`. -/
private def segmentMap (hs : Continuous fun x ↦ TotalSpace.mk' F (b x) (s x))
    (ht : Continuous fun x ↦ TotalSpace.mk' F (b x) (t x)) :
    C(unitInterval × P.fst, TotalSpace F E) where
  toFun p := TotalSpace.mk' F (b p.2) ((1 - (p.1 : ℝ)) • s p.2 + (p.1 : ℝ) • t p.2)
  continuous_toFun := Continuous.add_totalSpace ℝ
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul_totalSpace
      (hs.comp continuous_snd))
    ((continuous_subtypeVal.comp continuous_fst).smul_totalSpace (ht.comp continuous_snd))

private theorem segmentMap_zero (hs : Continuous fun x ↦ TotalSpace.mk' F (b x) (s x))
    (ht : Continuous fun x ↦ TotalSpace.mk' F (b x) (t x)) (x : P.fst) :
    segmentMap hs ht (0, x) = TotalSpace.mk' F (b x) (s x) := by
  simp [segmentMap]

private theorem segmentMap_one (hs : Continuous fun x ↦ TotalSpace.mk' F (b x) (s x))
    (ht : Continuous fun x ↦ TotalSpace.mk' F (b x) (t x)) (x : P.fst) :
    segmentMap hs ht (1, x) = TotalSpace.mk' F (b x) (t x) := by
  simp [segmentMap]

/-- **The straight-line homotopy of maps into a Thom pair.** Let `φ ψ : P ⟶ (E, E₀)` be maps of
pairs into the Thom pair of a real vector bundle, given at every point `x` of the ambient space of
`P` by vectors `s x` and `t x` of the same fibre `E_{b x}`. If for every point `x` of the subspace
of `P` the segment from `s x` to `t x` avoids `0`, then `(τ, x) ↦ (1 - τ) • s x + τ • t x` is a
homotopy of maps of pairs from `φ` to `ψ`. -/
def thomPairSegmentHomotopy (hφ : ∀ x, TopPair.Hom.fst φ x = TotalSpace.mk' F (b x) (s x))
    (hψ : ∀ x, TopPair.Hom.fst ψ x = TotalSpace.mk' F (b x) (t x))
    (h : ∀ x : P.snd, (0 : E (b (P.map x))) ∉ segment ℝ (s (P.map x)) (t (P.map x))) :
    TopPair.Homotopy φ ψ :=
  let H := segmentMap (F := F) (E := E) (P := P) (b := b) (s := s) (t := t)
    ((TopPair.Hom.fst φ).hom.continuous.congr hφ) ((TopPair.Hom.fst ψ).hom.continuous.congr hψ)
  -- The segment stays in `E₀` over the subspace of `P`, since it avoids `0` there.
  have hH (τ : unitInterval) (x : P.snd) : H (τ, P.map x) ∈ zeroSectionCompl F E :=
    mem_zeroSectionCompl.2 fun h0 ↦
      h x ⟨1 - τ, τ, sub_nonneg.2 (unitInterval.le_one τ), unitInterval.nonneg τ,
        sub_add_cancel 1 _, h0⟩
  { fst :=
      { toContinuousMap := H
        map_zero_left x := (segmentMap_zero _ _ x).trans (hφ x).symm
        map_one_left x := (segmentMap_one _ _ x).trans (hψ x).symm }
    snd :=
      { toFun p := ⟨H (p.1, P.map p.2), hH p.1 p.2⟩
        continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
          (P.map.hom.continuous.comp continuous_snd))).subtype_mk _
        -- The subspace of the Thom pair is embedded by `Subtype.val`, so `TopPair.Hom.w_apply`
        -- identifies the value of `Hom.snd φ` with that of `Hom.fst φ`.
        map_zero_left x := Subtype.ext <|
          ((segmentMap_zero _ _ _).trans (hφ _).symm).trans (TopPair.Hom.w_apply φ x).symm
        map_one_left x := Subtype.ext <|
          ((segmentMap_one _ _ _).trans (hψ _).symm).trans (TopPair.Hom.w_apply ψ x).symm } }

@[simp]
theorem thomPairSegmentHomotopy_fst_apply
    (hφ : ∀ x, TopPair.Hom.fst φ x = TotalSpace.mk' F (b x) (s x))
    (hψ : ∀ x, TopPair.Hom.fst ψ x = TotalSpace.mk' F (b x) (t x))
    (h : ∀ x : P.snd, (0 : E (b (P.map x))) ∉ segment ℝ (s (P.map x)) (t (P.map x)))
    (τ : unitInterval) (x : P.fst) :
    (thomPairSegmentHomotopy hφ hψ h).fst (τ, x) =
      TotalSpace.mk' F (b x) ((1 - (τ : ℝ)) • s x + (τ : ℝ) • t x) :=
  (rfl)

/-- **Maps into a Thom pair joined by fibrewise segments avoiding `0` agree on homology.** Let
`φ ψ : P ⟶ (E, E₀)` be maps of pairs into the Thom pair of a real vector bundle, given at every
point `x` of the ambient space of `P` by vectors `s x` and `t x` of the same fibre. If for every
point of the subspace of `P` the segment from `s x` to `t x` avoids `0`, then `φ` and `ψ` induce
the same maps on relative singular homology. -/
theorem thomPair_singularHomologyMap_eq_of_forall_zero_notMem_segment
    (hφ : ∀ x, TopPair.Hom.fst φ x = TotalSpace.mk' F (b x) (s x))
    (hψ : ∀ x, TopPair.Hom.fst ψ x = TotalSpace.mk' F (b x) (t x))
    (h : ∀ x : P.snd, (0 : E (b (P.map x))) ∉ segment ℝ (s (P.map x)) (t (P.map x)))
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    P.singularHomologyMap φ R n = P.singularHomologyMap ψ R n :=
  (thomPairSegmentHomotopy hφ hψ h).congr_singularHomologyMap R n

/-- **Maps into a Thom pair joined by fibrewise segments avoiding `0` agree on cohomology.** Under
the hypotheses of `TauCeti.thomPair_singularHomologyMap_eq_of_forall_zero_notMem_segment`, `φ`
and `ψ` induce the same maps on relative singular cohomology. -/
theorem thomPair_singularCohomologyMap_eq_of_forall_zero_notMem_segment
    (hφ : ∀ x, TopPair.Hom.fst φ x = TotalSpace.mk' F (b x) (s x))
    (hψ : ∀ x, TopPair.Hom.fst ψ x = TotalSpace.mk' F (b x) (t x))
    (h : ∀ x : P.snd, (0 : E (b (P.map x))) ∉ segment ℝ (s (P.map x)) (t (P.map x)))
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (k : Type*) [Ring k]
    [Linear k C] (M : C) (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) φ n =
      TopPair.singularCohomologyMap ψ n :=
  (thomPairSegmentHomotopy hφ hψ h).congr_singularCohomologyMap R k M n

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- A map of pairs into a Thom pair takes nonzero values on the subspace of its source. -/
private theorem ne_zero_of_hom_fst_eq
    (hφ : ∀ x, TopPair.Hom.fst φ x = TotalSpace.mk' F (b x) (s x)) (x : P.snd) :
    s (P.map x) ≠ 0 := by
  have h := mem_zeroSectionCompl.1 (TopPair.Hom.snd φ x).property
  have e : (TopPair.Hom.snd φ x).val = TotalSpace.mk' F (b (P.map x)) (s (P.map x)) :=
    (TopPair.Hom.w_apply φ x).trans (hφ _)
  rwa [e] at h

/-- **The straight-line homotopy from a map into a Thom pair to a positive fibrewise rescaling.**
Let `φ ψ : P ⟶ (E, E₀)` be maps of pairs into the Thom pair of a real vector bundle, given at every
point `x` of the ambient space of `P` by vectors `s x` and `c x • s x` of the same fibre. If `c` is
positive on the subspace of `P`, then `TauCeti.thomPairSegmentHomotopy` is a homotopy of maps of
pairs from `φ` to `ψ`. No continuity of `c` is assumed. -/
def thomPairSmulHomotopy {c : P.fst → ℝ}
    (hφ : ∀ x, TopPair.Hom.fst φ x = TotalSpace.mk' F (b x) (s x))
    (hψ : ∀ x, TopPair.Hom.fst ψ x = TotalSpace.mk' F (b x) (c x • s x))
    (hc : ∀ x : P.snd, 0 < c (P.map x)) : TopPair.Homotopy φ ψ :=
  thomPairSegmentHomotopy hφ hψ fun x ↦ zero_notMem_segment_smul (ne_zero_of_hom_fst_eq hφ x) (hc x)

@[simp]
theorem thomPairSmulHomotopy_fst_apply {c : P.fst → ℝ}
    (hφ : ∀ x, TopPair.Hom.fst φ x = TotalSpace.mk' F (b x) (s x))
    (hψ : ∀ x, TopPair.Hom.fst ψ x = TotalSpace.mk' F (b x) (c x • s x))
    (hc : ∀ x : P.snd, 0 < c (P.map x)) (τ : unitInterval) (x : P.fst) :
    (thomPairSmulHomotopy hφ hψ hc).fst (τ, x) =
      TotalSpace.mk' F (b x) ((1 - (τ : ℝ)) • s x + (τ : ℝ) • (c x • s x)) :=
  (rfl)

/-- **A positive fibrewise rescaling of a map into a Thom pair does not change it on homology.**
Let `φ ψ : P ⟶ (E, E₀)` be maps of pairs into the Thom pair of a real vector bundle, given at every
point `x` of the ambient space of `P` by vectors `s x` and `c x • s x` of the same fibre. If `c` is
positive on the subspace of `P`, then `φ` and `ψ` induce the same maps on relative singular
homology. No continuity of `c` is assumed. -/
theorem thomPair_singularHomologyMap_eq_of_forall_pos_smul {c : P.fst → ℝ}
    (hφ : ∀ x, TopPair.Hom.fst φ x = TotalSpace.mk' F (b x) (s x))
    (hψ : ∀ x, TopPair.Hom.fst ψ x = TotalSpace.mk' F (b x) (c x • s x))
    (hc : ∀ x : P.snd, 0 < c (P.map x))
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    P.singularHomologyMap φ R n = P.singularHomologyMap ψ R n :=
  (thomPairSmulHomotopy hφ hψ hc).congr_singularHomologyMap R n

/-- **A positive fibrewise rescaling of a map into a Thom pair does not change it on cohomology.**
Under the hypotheses of `TauCeti.thomPair_singularHomologyMap_eq_of_forall_pos_smul`, `φ` and `ψ`
induce the same maps on relative singular cohomology. -/
theorem thomPair_singularCohomologyMap_eq_of_forall_pos_smul {c : P.fst → ℝ}
    (hφ : ∀ x, TopPair.Hom.fst φ x = TotalSpace.mk' F (b x) (s x))
    (hψ : ∀ x, TopPair.Hom.fst ψ x = TotalSpace.mk' F (b x) (c x • s x))
    (hc : ∀ x : P.snd, 0 < c (P.map x))
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (k : Type*) [Ring k]
    [Linear k C] (M : C) (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) φ n =
      TopPair.singularCohomologyMap ψ n :=
  (thomPairSmulHomotopy hφ hψ hc).congr_singularCohomologyMap R k M n

end TauCeti
