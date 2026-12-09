/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.BasedTopologicalSpace.PairQuotient
public import TauCeti.Topology.Homotopy.Extension.Basic
public import TauCeti.Topology.Homotopy.ReducedMappingCone.Extension

/-!
# The reduced mapping cone of a based subspace inclusion

For a based subspace `A ⊆ X`, the canonical map `C(A ↪ X) → X/A` collapses each cone line
and restricts on `X` to the quotient projection. It is natural for based maps of pairs. If `A`
has the homotopy extension property in `X`, this comparison is a pointed homotopy equivalence.

The inverse is obtained by extending the homotopy that pushes the points of `A` along their cone
lines, starting with the inclusion of `X`. At time one the extension is constant on `A`, so it
descends to the quotient. After collapse the entire homotopy descends to the quotient, and before
collapse it extends over the cone by decreasing the remaining distance to the apex.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 0.17.
-/

public section

noncomputable section

open CategoryTheory
open scoped unitInterval

universe u

namespace TauCeti.BasedTopologicalSpace.reducedMappingCone

variable (X : BasedTopologicalSpace.{u}) {A : Set X.carrier} (hA : X.basepoint ∈ A)

local notation "ι" => ofSubsetι X hA
local notation "π" =>
  DFunLike.coe (F := Hom X (pairQuotient X A)) (pairQuotientπ X hA)

/-- Collapse the cone lines of the reduced mapping cone of `A ↪ X`, giving the canonical map
to the pointed quotient `X/A`. -/
def toPairQuotient : Hom (reducedMappingCone ι) (pairQuotient X A) :=
  let c := ContinuousMap.const (ofSubset X A hA).carrier (pairQuotient X A).basepoint
  have hc : (pairQuotientπ X hA).toContinuousMap.comp (ofSubsetι X hA).toContinuousMap = c := by
    simpa only [comp_eq_hom_comp, Hom.toContinuousMap_comp] using
      congrArg (fun f : Hom (ofSubset X A hA) (pairQuotient X A) ↦ f.toContinuousMap)
        (ofSubsetι_comp_pairQuotientπ X hA)
  desc ι (pairQuotientπ X hA) ((ContinuousMap.HomotopyRel.refl c {_}).cast hc.symm rfl)

/-- On the target the comparison is the quotient projection. -/
@[simp]
lemma toPairQuotient_incl (x : X.carrier) :
    toPairQuotient X hA (incl ι x) = π x :=
  desc_incl _ _ _ x

/-- The comparison sends each cone line to the quotient basepoint. -/
@[simp]
lemma toPairQuotient_line (p : I × A) :
    toPairQuotient X hA (line ι p) = (pairQuotient X A).basepoint := by
  rw [toPairQuotient, desc_line]
  rfl

/-- The cone comparison is natural for a commuting square of based subspace inclusions. -/
lemma toPairQuotient_naturality {Y : BasedTopologicalSpace.{u}} {B : Set Y.carrier}
    (hB : Y.basepoint ∈ B)
    (s : Arrow.mk ι ⟶ Arrow.mk (ofSubsetι Y hB)) :
    (toPairQuotient Y hB).comp (map s) =
      (pairQuotientMap (s.right : Hom X Y) s.mapsTo_ofSubsetι_right).comp
        (toPairQuotient X hA) := by
  apply hom_ext ι
  · intro x
    have hx := map_incl s x
    simp only [Arrow.mk_hom] at hx
    rw [Hom.comp_apply, Hom.comp_apply, hx, toPairQuotient_incl,
      toPairQuotient_incl, pairQuotientπ_apply, pairQuotientπ_apply, pairQuotientMap_π]
  · intro p
    have hp := map_line s p
    simp only [Arrow.mk_hom] at hp
    rw [Hom.comp_apply, Hom.comp_apply, hp, toPairQuotient_line,
      toPairQuotient_line]
    exact (Hom.map_basepoint_apply
      (pairQuotientMap (s.right : Hom X Y) s.mapsTo_ofSubsetι_right)).symm

private abbrev Cone := reducedMappingCone ι

variable {X hA}

-- The extension is based because the basepoint belongs to the prescribed subspace.
private def targetTrack (G : C(I × X.carrier, (Cone X hA).carrier))
    (hG : ∀ (t : I) (a : A), G (t, a) = line ι (t, a)) :
    Hom X (trackSpace (Cone X hA)) :=
  ⟨(G.comp ⟨Prod.swap, continuous_swap⟩).curry,
    ContinuousMap.ext fun t ↦ (hG t ⟨X.basepoint, hA⟩).trans (line_basepoint ι t)⟩

private lemma targetTrack_apply (G : C(I × X.carrier, (Cone X hA).carrier))
    (hG : ∀ (t : I) (a : A), G (t, a) = line ι (t, a))
    (x : X.carrier) (t : I) : targetTrack G hG x t = G (t, x) :=
  (rfl)

private def quotientInverse (G : C(I × X.carrier, (Cone X hA).carrier))
    (hG : ∀ (t : I) (a : A), G (t, a) = line ι (t, a)) :
    Hom (pairQuotient X A) (Cone X hA) :=
  pairQuotientDesc ((trackSpace.eval 1).comp (targetTrack G hG)) fun a ↦ by
    rw [Hom.comp_apply, trackSpace.eval_apply, targetTrack_apply, hG, line_one]

private lemma quotientInverse_π (G : C(I × X.carrier, (Cone X hA).carrier))
    (hG : ∀ (t : I) (a : A), G (t, a) = line ι (t, a)) (x : X.carrier) :
    quotientInverse G hG (π x) = G (1, x) := by
  rw [quotientInverse, pairQuotientπ_apply, pairQuotientDesc_π, Hom.comp_apply,
    trackSpace.eval_apply, targetTrack_apply]

private lemma homotopicRel_inverse_comp (G : C(I × X.carrier, (Cone X hA).carrier))
    (h₀ : ∀ x, G (0, x) = incl ι x)
    (hG : ∀ (t : I) (a : A), G (t, a) = line ι (t, a)) :
    ContinuousMap.HomotopicRel
      ((quotientInverse G hG).toContinuousMap.comp (toPairQuotient X hA).toContinuousMap)
      (.id _) {(Cone X hA).basepoint} := by
  have he (a : A) (t : I) :
      targetTrack G hG (DFunLike.coe (F := Hom (ofSubset X A hA) X) ι a) t = line ι (t, a) := by
    rw [targetTrack_apply, ofSubsetι_apply, hG]
  let T := contractingTrack ι (targetTrack G hG) he
  have hT₀ (z : (Cone X hA).carrier) : T z 0 = z := by
    induction z using ind ι with
    | target x =>
      dsimp only [T]
      rw [contractingTrack_incl, targetTrack_apply, h₀]
    | cone p =>
      dsimp only [T]
      rw [contractingTrack_line]
      simp
  have hT₁ (z : (Cone X hA).carrier) :
      T z 1 = (quotientInverse G hG).comp (toPairQuotient X hA) z := by
    induction z using ind ι with
    | target x =>
      dsimp only [T]
      rw [contractingTrack_incl, targetTrack_apply, Hom.comp_apply, toPairQuotient_incl,
        quotientInverse_π]
    | cone p =>
      dsimp only [T]
      rw [contractingTrack_line, Hom.comp_apply, toPairQuotient_line, Hom.map_basepoint_apply]
      simp
  rw [← Hom.toContinuousMap_id, ← Hom.toContinuousMap_comp]
  exact ⟨(trackSpace.homotopyRel (k₀ := Hom.id _) T
    (fun z ↦ (hT₀ z).trans (Hom.id_apply z).symm) hT₁).symm⟩

private lemma homotopicRel_comp_inverse (G : C(I × X.carrier, (Cone X hA).carrier))
    (h₀ : ∀ x, G (0, x) = incl ι x)
    (hG : ∀ (t : I) (a : A), G (t, a) = line ι (t, a)) :
    ContinuousMap.HomotopicRel
      ((toPairQuotient X hA).toContinuousMap.comp (quotientInverse G hG).toContinuousMap)
      (.id _) {(pairQuotient X A).basepoint} := by
  let e : Hom (trackSpace (Cone X hA)) (trackSpace (pairQuotient X A)) :=
    ⟨⟨(toPairQuotient X hA).toContinuousMap.comp, ContinuousMap.continuous_postcomp _⟩,
      ContinuousMap.ext fun _ ↦ (toPairQuotient X hA).map_basepoint⟩
  have he (z : C(I, (Cone X hA).carrier)) (t : I) :
      e z t = toPairQuotient X hA (z t) := (rfl)
  let T : Hom (pairQuotient X A) (trackSpace (pairQuotient X A)) :=
    pairQuotientDesc (e.comp (targetTrack G hG)) fun a ↦
      ContinuousMap.ext fun t ↦ by
        rw [Hom.comp_apply, he, targetTrack_apply, hG, toPairQuotient_line]
        rfl
  have hT (x : X.carrier) (t : I) :
      T (π x) t = toPairQuotient X hA (G (t, x)) := by
    dsimp only [T]
    rw [pairQuotientπ_apply, pairQuotientDesc_π, Hom.comp_apply, he, targetTrack_apply]
  have surj := pairQuotientπ_surjective hA
  have hT₀ (z) : T z 0 = z := by
    obtain ⟨x, rfl⟩ := surj z
    rw [hT, h₀, toPairQuotient_incl]
  have hT₁ (z) : T z 1 = (toPairQuotient X hA).comp (quotientInverse G hG) z := by
    obtain ⟨x, rfl⟩ := surj z
    rw [hT, Hom.comp_apply, quotientInverse_π]
  rw [← Hom.toContinuousMap_id, ← Hom.toContinuousMap_comp]
  exact ⟨(trackSpace.homotopyRel (k₀ := Hom.id _) T
    (fun z ↦ (hT₀ z).trans (Hom.id_apply z).symm) hT₁).symm⟩

/-- If the based subspace has the homotopy extension property, collapsing its cone lines
has a based homotopy inverse. Both inverse homotopies fix the respective basepoint. -/
theorem exists_toPairQuotient_homotopyInverse (h : HasHomotopyExtensionProperty A) :
    ∃ g : Hom (pairQuotient X A) (reducedMappingCone ι),
      (g.toContinuousMap.comp (toPairQuotient X hA).toContinuousMap).HomotopicRel
        (.id _) {(reducedMappingCone ι).basepoint} ∧
      ((toPairQuotient X hA).toContinuousMap.comp g.toContinuousMap).HomotopicRel
        (.id _) {(pairQuotient X A).basepoint} := by
  obtain ⟨G, h₀, hG⟩ := h.exists_extension (incl ι).toContinuousMap (line ι) fun a ↦ by
    rw [line_zero, ofSubsetι_apply, Hom.coe_toContinuousMap]
  exact ⟨quotientInverse G hG, homotopicRel_inverse_comp G h₀ hG,
    homotopicRel_comp_inverse G h₀ hG⟩

end TauCeti.BasedTopologicalSpace.reducedMappingCone
