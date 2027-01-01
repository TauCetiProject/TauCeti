/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Continuous.Unitary.UnitarilyEquivalent
public import TauCeti.RepresentationTheory.Smooth.Admissible
import TauCeti.RepresentationTheory.Continuous.SmoothVectors
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import TauCeti.RepresentationTheory.Continuous.Unitary.HilbertSum
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic
import TauCeti.RepresentationTheory.Continuous.WithLpProd
import TauCeti.RepresentationTheory.Irreducible

/-!
# Unitary equivalence is detected on smooth vectors

Two topologically irreducible unitary representations of a locally profinite group on complex
Hilbert spaces, with admissible smooth vectors, are unitarily equivalent as soon as their smooth
vectors are equivalent as algebraic representations. No continuity of the equivalence is assumed.

The proof does not compare invariant inner products. It takes the closure of the graph of the
equivalence in the Hilbert direct sum, and applies Schur's lemma to its two projections. The same
argument works for any two nonzero intertwining maps out of one irreducible admissible
representation, as the graph is the joint image of its two projections.

## Main results

* `ContRepresentation.unitarilyEquivalent_of_intertwiningMap_ne_zero`: irreducible unitary
  representations that both receive a nonzero intertwining map from one irreducible admissible
  representation are unitarily equivalent.
* `ContRepresentation.unitarilyEquivalent_iff_nonempty_equiv_smoothVectors`: unitary equivalence is
  equivalence of the smooth vectors.

## References

* W. T. Gan and G. Savin, *The local Langlands conjecture for G_2*, Forum of Mathematics, Pi 11
  (2023), e28, §11, opening paragraph.
-/

public section

open scoped ContRepresentation

namespace ContRepresentation

variable {G V W : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {π : ContRepresentation ℂ G V} {ρ : ContRepresentation ℂ G W}

omit [TopologicalSpace G] in
/-- Two topologically irreducible unitary representations on Hilbert spaces with a nonzero bounded
intertwining map between them are unitarily equivalent. -/
private theorem unitarilyEquivalent_of_contIntertwiningMap_ne_zero
    (hirr : π.IsTopologicallyIrreducible) (hirr' : ρ.IsTopologicallyIrreducible)
    (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) {T : π →ⁱL ρ} (hT : T ≠ 0) :
    π.UnitarilyEquivalent ρ := by
  obtain ⟨e, he⟩ := unitarilyEquivalent_iff.1
    (hirr.isClosed_range_and_unitarilyEquivalent hπ hρ hT).2
  have htop : T.toIntertwiningMap.range.toSubmodule = ⊤ :=
    LinearMap.range_eq_top.2 (hirr'.surjective_of_ne_zero hπ hρ hT)
  exact unitarilyEquivalent_iff.2
    ⟨e.trans (LinearIsometryEquiv.ofTop _ _ htop), fun g v ↦ by simp [he]⟩

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]

/-- **Irreducible unitary representations with a common admissible representation are unitarily
equivalent.** Let `σ` be an irreducible admissible representation of a locally profinite group, and
let `π` and `ρ` be topologically irreducible unitary representations on Hilbert spaces. If `σ` has
nonzero intertwining maps to both, then `π` and `ρ` are unitarily equivalent.

In the Hilbert direct sum of `π` and `ρ`, the closure of the image of `σ` under the two maps is a
unitary representation with a dense copy of `σ`. So it is irreducible, and its two projections, to
`π` and to `ρ`, are multiples of unitary equivalences. -/
theorem unitarilyEquivalent_of_intertwiningMap_ne_zero {U : Type*} [AddCommGroup U] [Module ℂ U]
    {σ : Representation ℂ G U} [Representation.IsAdmissible σ] (hσ : σ.IsIrreducible)
    (hirr : π.IsTopologicallyIrreducible) (hirr' : ρ.IsTopologicallyIrreducible)
    (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) {a : σ.IntertwiningMap π.toRepresentation}
    {b : σ.IntertwiningMap ρ.toRepresentation} (ha : a ≠ 0) (hb : b ≠ 0) :
    π.UnitarilyEquivalent ρ := by
  let η := π.withLpProd 2 ρ
  -- The joint image of `σ` in the direct sum, and its closure `Z`.
  let J : U →ₗ[ℂ] WithLp 2 (V × W) :=
    (WithLp.linearEquiv 2 ℂ (V × W)).symm.toLinearMap ∘ₗ a.toLinearMap.prod b.toLinearMap
  have hJ (u : U) : J u = WithLp.toLp 2 (a u, b u) := rfl
  have hJη (g : G) (u : U) : J (σ g u) = η g (J u) := by
    rw [withLpProd_apply, hJ, hJ, a.isIntertwining, b.isIntertwining]
    rfl
  let Z := J.range.topologicalClosure
  have hJZ (u : U) : J u ∈ Z := J.range.le_topologicalClosure ⟨u, rfl⟩
  have hZ (g : G) (z) (hz : z ∈ Z) : η g z ∈ Z := by
    refine map_mem_closure (η g).continuous hz ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨_, hJη g u⟩
  have : CompleteSpace Z := J.range.isClosed_topologicalClosure.completeSpace_coe
  let ζ := η.subrepresentation Z hZ
  have hζ : ζ.IsUnitary := (hπ.withLpProd hρ).subrepresentation _
  let f : σ.IntertwiningMap ζ.toRepresentation :=
    { toLinearMap := J.codRestrict Z hJZ
      isIntertwining' g := LinearMap.ext fun u ↦ Subtype.ext <|
        (hJη g u).trans (coe_subrepresentation_apply (hW := hZ) g (⟨J u, hJZ u⟩ : Z)).symm }
  have hfd : DenseRange f := by
    rw [DenseRange, Topology.IsInducing.subtypeVal.dense_iff]
    rintro ⟨z, hz⟩
    rw [← Set.range_comp]
    exact hz
  let p : ζ →ⁱL π :=
    { toContinuousLinearMap := (WithLp.fstL 2 ℂ V W).comp Z.subtypeL
      isIntertwining' g := ContinuousLinearMap.ext fun z ↦ by simp [ζ, η] }
  let q : ζ →ⁱL ρ :=
    { toContinuousLinearMap := (WithLp.sndL 2 ℂ V W).comp Z.subtypeL
      isIntertwining' g := ContinuousLinearMap.ext fun z ↦ by simp [ζ, η] }
  have hp : p ≠ 0 := fun h ↦ ha <| DFunLike.ext _ _ fun u ↦ DFunLike.congr_fun h (f u)
  have hq : q ≠ 0 := fun h ↦ hb <| DFunLike.ext _ _ fun u ↦ DFunLike.congr_fun h (f u)
  have hf : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right fun h ↦
      ha <| DFunLike.ext _ _ fun u ↦ congrArg p (DFunLike.congr_fun h u)
  have hζirr := (isTopologicallyIrreducible_iff_of_denseRange f hf hfd).2 hσ
  exact (unitarilyEquivalent_of_contIntertwiningMap_ne_zero hζirr hirr hζ hπ hp).symm.trans
    (unitarilyEquivalent_of_contIntertwiningMap_ne_zero hζirr hirr' hζ hρ hq)

/-- **Unitary representations with isomorphic smooth vectors are unitarily equivalent.** Let `π` and
`ρ` be topologically irreducible unitary representations of a locally profinite group, with `π`
strongly continuous. If the smooth vectors of `π` are admissible and equivalent to those of `ρ`,
then `π` and `ρ` are unitarily equivalent. -/
theorem unitarilyEquivalent_of_equiv_smoothVectors
    [Representation.IsAdmissible π.toRepresentation.smoothVectors.toRepresentation]
    (hirr : π.IsTopologicallyIrreducible) (hirr' : ρ.IsTopologicallyIrreducible)
    (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) (hπc : ∀ v, Continuous fun g ↦ π g v)
    (T : π.toRepresentation.smoothVectors.toRepresentation.Equiv
      ρ.toRepresentation.smoothVectors.toRepresentation) : π.UnitarilyEquivalent ρ := by
  have hS := (isTopologicallyIrreducible_iff_isIrreducible_smoothVectors hπc).1 hirr
  have := Representation.IsIrreducible.nontrivial hS
  obtain ⟨x, hx⟩ := exists_ne (0 : π.toRepresentation.smoothVectors.toSubmodule)
  refine unitarilyEquivalent_of_intertwiningMap_ne_zero hS hirr hirr' hπ hρ
    (a := π.toRepresentation.smoothVectors.subtype)
    (b := ρ.toRepresentation.smoothVectors.subtype.comp T.toIntertwiningMap)
    (fun h ↦ hx <| Subtype.ext <| by simpa using DFunLike.congr_fun h x)
    fun h ↦ hx <| T.toLinearEquiv.injective <| Subtype.ext ?_
  have hx' : ((T x : _) : W) = 0 := by simpa using DFunLike.congr_fun h x
  simpa using hx'

/-- **Irreducible unitary representations are classified by their smooth vectors.** Two
topologically irreducible unitary representations of a locally profinite group, the first strongly
continuous with admissible smooth vectors, are unitarily equivalent exactly when their smooth
vectors are equivalent representations. -/
theorem unitarilyEquivalent_iff_nonempty_equiv_smoothVectors
    [Representation.IsAdmissible π.toRepresentation.smoothVectors.toRepresentation]
    (hirr : π.IsTopologicallyIrreducible) (hirr' : ρ.IsTopologicallyIrreducible)
    (hπ : π.IsUnitary) (hρ : ρ.IsUnitary)
    (hπc : ∀ v, Continuous fun g ↦ π g v) :
    π.UnitarilyEquivalent ρ ↔
      Nonempty (π.toRepresentation.smoothVectors.toRepresentation.Equiv
        ρ.toRepresentation.smoothVectors.toRepresentation) := by
  refine ⟨fun h ↦ ?_, fun ⟨T⟩ ↦
    unitarilyEquivalent_of_equiv_smoothVectors hirr hirr' hπ hρ hπc T⟩
  obtain ⟨e⟩ := h.nonempty_equiv
  let F := e.toContIntertwiningMap.toIntertwiningMap
  refine ⟨F.restrictSmoothVectors.ofBijective ⟨fun x y hxy ↦ Subtype.ext (e.injective ?_),
    fun w ↦ ⟨⟨e.symm w, ?_⟩, Subtype.ext ?_⟩⟩⟩
  · simpa [F] using congrArg Subtype.val hxy
  · exact e.symm.toContIntertwiningMap.toIntertwiningMap.apply_mem_smoothVectors w.property
  · exact (F.coe_restrictSmoothVectors_apply _).trans (e.apply_symm_apply _)

end ContRepresentation
