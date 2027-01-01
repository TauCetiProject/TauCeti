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
import TauCeti.Analysis.Normed.Operator.RangeClosure
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.Continuous.SmoothVectors
import TauCeti.RepresentationTheory.Continuous.Unitary.HilbertSum
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic
import TauCeti.RepresentationTheory.Continuous.WithLpProd
import TauCeti.RepresentationTheory.Irreducible

/-!
# Unitary equivalence is detected on smooth vectors

Two topologically irreducible unitary representations of a locally profinite group on complex
Hilbert spaces, the first of them strongly continuous with admissible smooth vectors, are unitarily
equivalent as soon as their smooth vectors are equivalent as algebraic representations. No
continuity of the equivalence is assumed.

The proof does not compare invariant inner products. It takes the closure of the graph of the
equivalence in the Hilbert direct sum, and applies Schur's lemma to its two projections. The same
argument works for any two nonzero intertwining maps out of one irreducible admissible
representation `σ`, as the graph is the joint image of its two projections: the closure of the joint
image is a unitary representation with a dense copy of `σ`, so it is irreducible, and its two
projections are multiples of unitary equivalences.

## Main results

* `ContRepresentation.UnitarilyEquivalent.nonempty_equiv_smoothVectors`: unitarily equivalent
  representations have equivalent smooth vectors.
* `ContRepresentation.unitarilyEquivalent_of_intertwiningMap_ne_zero`: irreducible unitary
  representations that both receive a nonzero intertwining map from one irreducible admissible
  representation are unitarily equivalent.
* `ContRepresentation.unitarilyEquivalent_iff_nonempty_equiv_smoothVectors`: two irreducible
  unitary representations, the first strongly continuous with admissible smooth vectors, are
  unitarily equivalent exactly when their smooth vectors are equivalent.

## References

* W. T. Gan and G. Savin, *The local Langlands conjecture for G_2*, Forum of Mathematics, Pi 11
  (2023), e28, §11, opening paragraph.
-/

public section

open scoped ContRepresentation

namespace ContRepresentation

/-- Unitarily equivalent representations have equivalent smooth vectors. -/
theorem UnitarilyEquivalent.nonempty_equiv_smoothVectors {𝕜 G V W : Type*} [RCLike 𝕜] [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] {π : ContRepresentation 𝕜 G V}
    {ρ : ContRepresentation 𝕜 G W} (h : π.UnitarilyEquivalent ρ) :
    Nonempty (π.toRepresentation.smoothVectors.toRepresentation.Equiv
      ρ.toRepresentation.smoothVectors.toRepresentation) := by
  obtain ⟨e⟩ := h.nonempty_equiv
  let F := e.toContIntertwiningMap.toIntertwiningMap
  refine ⟨F.restrictSmoothVectors.ofBijective ⟨fun x y hxy ↦ Subtype.ext (e.injective ?_),
    fun w ↦ ⟨⟨e.symm w, ?_⟩, Subtype.ext ?_⟩⟩⟩
  · simpa [F] using congrArg Subtype.val hxy
  · exact e.symm.toContIntertwiningMap.toIntertwiningMap.apply_mem_smoothVectors w.property
  · exact (F.coe_restrictSmoothVectors_apply _).trans (e.apply_symm_apply _)

variable {G V W : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {π : ContRepresentation ℂ G V} {ρ : ContRepresentation ℂ G W}

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]

/-- **Irreducible unitary representations with a common admissible representation are unitarily
equivalent.** Let `σ` be an irreducible admissible representation of a locally profinite group, and
let `π` and `ρ` be topologically irreducible unitary representations on Hilbert spaces. If `σ` has
nonzero intertwining maps to both, then `π` and `ρ` are unitarily equivalent. -/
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
    simp [hJ, η, a.isIntertwining, b.isIntertwining, toRepresentation_apply]
  let Z := J.rangeClosure
  have hZ (g : G) (z) (hz : z ∈ Z) : η g z ∈ Z :=
    J.mem_of_mem_rangeClosure_of_forall (J.isClosed_rangeClosure.preimage (η g).continuous)
      (fun u ↦ by rw [Set.mem_preimage, ← hJη]; exact J.apply_mem_rangeClosure _) hz
  let ζ := η.subrepresentation Z hZ
  have hζ : ζ.IsUnitary := (hπ.withLpProd hρ).subrepresentation _
  let f : σ.IntertwiningMap ζ.toRepresentation :=
    { toLinearMap := J.toRangeClosure
      isIntertwining' g := LinearMap.ext fun u ↦ Subtype.ext <| by
        simp only [LinearMap.comp_apply, toRepresentation_apply]
        rw [coe_subrepresentation_apply, J.coe_toRangeClosure, J.coe_toRangeClosure, hJη] }
  have hf' (u : U) : (f u : WithLp 2 (V × W)) = J u := J.coe_toRangeClosure u
  have hfd : DenseRange f := J.denseRange_toRangeClosure
  let p : ζ →ⁱL π :=
    { toContinuousLinearMap := (WithLp.fstL 2 ℂ V W).comp Z.subtypeL
      isIntertwining' g := ContinuousLinearMap.ext fun z ↦ by simp [ζ, η] }
  let q : ζ →ⁱL ρ :=
    { toContinuousLinearMap := (WithLp.sndL 2 ℂ V W).comp Z.subtypeL
      isIntertwining' g := ContinuousLinearMap.ext fun z ↦ by simp [ζ, η] }
  have hpf (u : U) : p (f u) = a u := by
    simp [p, ← ContIntertwiningMap.toContinuousLinearMap_apply, hf', hJ]
  have hqf (u : U) : q (f u) = b u := by
    simp [q, ← ContIntertwiningMap.toContinuousLinearMap_apply, hf', hJ]
  have hp : p ≠ 0 := fun h ↦ ha <| DFunLike.ext _ _ fun u ↦ by simp [← hpf, h]
  have hq : q ≠ 0 := fun h ↦ hb <| DFunLike.ext _ _ fun u ↦ by simp [← hqf, h]
  have hf : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right fun h ↦
      ha <| DFunLike.ext _ _ fun u ↦ by simp [← hpf, h]
  have hζirr := (isTopologicallyIrreducible_iff_of_denseRange f hf hfd).2 hσ
  exact (hζirr.unitarilyEquivalent_of_ne_zero hζ hirr hπ hp).symm.trans
    (hζirr.unitarilyEquivalent_of_ne_zero hζ hirr' hρ hq)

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
        ρ.toRepresentation.smoothVectors.toRepresentation) :=
  ⟨fun h ↦ h.nonempty_equiv_smoothVectors, fun ⟨T⟩ ↦
    unitarilyEquivalent_of_equiv_smoothVectors hirr hirr' hπ hρ hπc T⟩

end ContRepresentation
