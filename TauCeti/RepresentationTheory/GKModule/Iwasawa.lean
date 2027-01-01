/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Subalgebra
public import TauCeti.Geometry.Lie.Adjoint.Representation.Complexification
public import TauCeti.Geometry.Lie.RealReductive.Iwasawa.Basic
public import TauCeti.Geometry.Lie.Tangent.LieEquiv
public import TauCeti.RepresentationTheory.GKModule.Compatible
public import TauCeti.RepresentationTheory.GKModule.InfinitesimalCharacter
import TauCeti.Algebra.Lie.LowerCentralSeries
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.FiniteGeneration
import TauCeti.Geometry.Lie.RealReductive.Iwasawa.HilbertIdeal
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.RepresentationTheory.GKModule.CenterFinite

/-!
# Harish-Chandra modules are finitely generated over `𝔫`

Let `G` be a real reductive group with Iwasawa decomposition `𝔤 = 𝔨 ⊕ 𝔞 ⊕ 𝔫`, and let `V` be a
compatible `(𝔤, K)`-module, finitely generated over `𝔤`, on which the centre `Z(𝔤)` acts through a
finite-dimensional quotient. By the theorem of Casselman and Osborne, `V` is finitely generated over
the complexified Lie algebra of `𝔫`. This applies to every Harish-Chandra module on which `K`
commutes with `Z(𝔤)`.

Consequently the quotients `V ⧸ 𝔫ᵏ V` are finite-dimensional; the first of them is the space of
`𝔫`-coinvariants, the Jacquet quotient of `V` along the minimal parabolic subgroup.

The generators of `V` lie in a finite-dimensional `K`-stable subspace `W`, which compatibility makes
stable under `𝔨`, so the theorem reduces to
`TauCeti.UniversalEnvelopingAlgebra.exists_finset_lieSpan_eq_top_of_forall_ι_mem_radical`.

## Main definitions

* `TauCeti.Lie.IwasawaData.𝔫ℂ`: the complexification of `𝔫`, in `ℂ ⊗ Lie G`.

## Main results

* `TauCeti.GKModule.IsCompatible.exists_finset_lieSpan_𝔫ℂ_eq_top`: the module is finitely generated
  over `𝔫`.
* `TauCeti.GKModule.IsCompatible.finiteDimensional_quotient_lowerCentralSeries_𝔫ℂ`: the quotients
  `V ⧸ 𝔫ᵏ V` are finite-dimensional.
* `TauCeti.GKModule.IsHarishChandraModule.exists_finset_lieSpan_𝔫ℂ_eq_top` and
  `TauCeti.GKModule.IsHarishChandraModule.finiteDimensional_quotient_lowerCentralSeries_𝔫ℂ`: the
  same for Harish-Chandra modules.

## References

* W. Casselman, M. S. Osborne, *The `𝔫`-cohomology of representations with an infinitesimal
  character*, Compositio Math. **31** (1975), 219–227.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), Chapters 3 and 4.
-/

public section

open TauCeti.Lie TauCeti.SymmetricAlgebra TauCeti.UniversalEnvelopingAlgebra
open scoped ContDiff Manifold TensorProduct

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

local notation "𝔤ℂ" => ℂ ⊗[ℝ] GroupLieAlgebra I G
local notation "Z" => Subalgebra.center ℂ (_root_.UniversalEnvelopingAlgebra ℂ 𝔤ℂ)

/-- The complexification of the Lie algebra `𝔫` of Iwasawa data, as a Lie subalgebra of
`ℂ ⊗ Lie G`, where `Lie G` is the tangent space at the identity. -/
noncomputable abbrev TauCeti.Lie.IwasawaData.𝔫ℂ (D : IwasawaData I G) : LieSubalgebra ℂ 𝔤ℂ :=
  (D.𝔫.map (leftInvariantDerivationLieEquivGroupLieAlgebra
    BoundarylessManifold.isInteriorPoint).toLieHom).baseChange ℂ

namespace TauCeti.GKModule

variable {D : IwasawaData I G} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [ChartedSpace H' D.K] [LieGroup J ∞ D.K]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) V] [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  {M : GKModule ((complexAd I G).comp D.K.subtype) V}

/-- **The theorem of Casselman and Osborne.** Let `V` be a compatible `(𝔤, K)`-module of a real
reductive group, finitely generated over `𝔤`, whose annihilator in the centre `Z(𝔤)` has finite
codimension. Then `V` is finitely generated over `𝔫`. -/
theorem IsCompatible.exists_finset_lieSpan_𝔫ℂ_eq_top
    (hM : M.IsCompatible ((LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ).toLinearMap ∘ₗ
      (D.K.subtype.groupLieAlgebraMap J I).toLinearMap))
    (hfg : ∃ s : Finset V, LieSubmodule.lieSpan ℂ 𝔤ℂ (s : Set V) = ⊤)
    [FiniteDimensional ℂ (Z ⧸ RingHom.ker (centralAction ℂ 𝔤ℂ V : Z →+* Module.End ℂ V))] :
    ∃ s : Finset V, LieSubmodule.lieSpan ℂ D.𝔫ℂ (s : Set V) = ⊤ := by
  obtain ⟨s, hs⟩ := hfg
  obtain ⟨W, hW, hsW⟩ := Representation.exists_finiteDimensional_subrepresentation_of_finset s
    fun v _ ↦ M.isGFinite v
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  -- As `K` is compact, its model is finite-dimensional.
  have : FiniteDimensional ℝ E' := .of_locallyCompact_manifold D.K J
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  refine exists_finset_lieSpan_eq_top_of_forall_ι_mem_radical D.𝔫ℂ
    (𝔥 := (fun Y ↦ 1 ⊗ₜ e Y) '' (lieSubalgebraOfSubgroup (I := I) D.K))
    (fun z ↦ Ideal.radical_mono (sup_le_sup_left (Ideal.span_mono (Set.image_mono ?_)) _)
      (D.ι_mem_radical_symmetricAlgebraHilbertIdeal_sup ℂ z))
    (V := W.toSubmodule) (Module.Finite.iff_fg.1 hW) ?_
    (top_le_iff.1 (hs ▸ LieSubmodule.lieSpan_mono hsW))
  · rintro _ ⟨Y, hY | hY, rfl⟩
    · exact .inl (LieSubalgebra.tmul_mem_baseChange 1
        ((LieSubalgebra.mem_map _ _ _).2 ⟨Y, hY, rfl⟩))
    · exact .inr ⟨Y, hY, rfl⟩
  · -- `W` is stable under the Lie algebra of `K`, whose action is the derivative of that of `K`.
    rintro _ ⟨Y, hY, rfl⟩ v hv
    obtain ⟨X, hX⟩ : e Y ∈ (D.K.subtype.groupLieAlgebraMap J I).range := by
      rw [range_groupLieAlgebraMap_subtype]
      exact (LieSubalgebra.mem_map _ _ _).2 ⟨Y, hY, rfl⟩
    by_contra hmem
    obtain ⟨f, hf, hWf⟩ := Submodule.exists_le_ker_of_notMem hmem
    refine hf ?_
    have h := hM.mvfderiv_apply f v X
    have h0 : (fun g ↦ f (M.ρ g v)) = fun _ ↦ 0 :=
      funext fun g ↦ hWf (W.apply_mem_toSubmodule g hv)
    rw [h0, mvfderiv_const] at h
    have h1 := congrArg (LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ) hX
    rw [LieAlgebra.includeRight_apply ℝ _ ℂ (e Y)] at h1
    exact (congrArg (fun ξ ↦ f ⁅ξ, v⁆) h1).symm.trans h.symm

-- Stated apart from the next theorem, whose finiteness hypothesis on the centre slows down the
-- search for the instance `Module.Finite ℂ D.𝔫ℂ`.
private theorem finiteDimensional_quotient_of_exists_finset_lieSpan_eq_top
    (h : ∃ s : Finset V, LieSubmodule.lieSpan ℂ D.𝔫ℂ (s : Set V) = ⊤) (k : ℕ) :
    FiniteDimensional ℂ (V ⧸ LieModule.lowerCentralSeries ℂ D.𝔫ℂ V k) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Module.Finite ℂ D.𝔫ℂ := inferInstanceAs (Module.Finite ℂ D.𝔫ℂ.toSubmodule)
  exact LieModule.finite_quotient_lowerCentralSeries h k

/-- **Finiteness of the `𝔫`-adic quotients.** Let `V` be a compatible `(𝔤, K)`-module of a real
reductive group, finitely generated over `𝔤`, whose annihilator in the centre `Z(𝔤)` has finite
codimension. Then `V ⧸ 𝔫ᵏ V` is finite-dimensional for every `k`. For `k = 1` it is the space of
`𝔫`-coinvariants of `V`. -/
theorem IsCompatible.finiteDimensional_quotient_lowerCentralSeries_𝔫ℂ
    (hM : M.IsCompatible ((LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ).toLinearMap ∘ₗ
      (D.K.subtype.groupLieAlgebraMap J I).toLinearMap))
    (hfg : ∃ s : Finset V, LieSubmodule.lieSpan ℂ 𝔤ℂ (s : Set V) = ⊤)
    [FiniteDimensional ℂ (Z ⧸ RingHom.ker (centralAction ℂ 𝔤ℂ V : Z →+* Module.End ℂ V))] (k : ℕ) :
    FiniteDimensional ℂ (V ⧸ LieModule.lowerCentralSeries ℂ D.𝔫ℂ V k) :=
  finiteDimensional_quotient_of_exists_finset_lieSpan_eq_top
    (hM.exists_finset_lieSpan_𝔫ℂ_eq_top hfg) k

/-- **Harish-Chandra modules are finitely generated over `𝔫`**, for compatible modules on which `K`
commutes with the centre of `U(𝔤)`. The hypothesis `hZ` holds when `Ad(K)` fixes the centre
(`TauCeti.GKModule.map_centralAction_of_map_eq`). -/
theorem IsHarishChandraModule.exists_finset_lieSpan_𝔫ℂ_eq_top (hM : M.IsHarishChandraModule)
    (hMc : M.IsCompatible ((LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ).toLinearMap ∘ₗ
      (D.K.subtype.groupLieAlgebraMap J I).toLinearMap))
    (hZ : ∀ (g : D.K) (z : Z) (v : V),
      M.ρ g (centralAction ℂ 𝔤ℂ V z v) = centralAction ℂ 𝔤ℂ V z (M.ρ g v)) :
    ∃ s : Finset V, LieSubmodule.lieSpan ℂ D.𝔫ℂ (s : Set V) = ⊤ :=
  have : FiniteDimensional ℂ (Z ⧸ RingHom.ker (centralAction ℂ 𝔤ℂ V : Z →+* Module.End ℂ V)) :=
    hM.finiteDimensional_quotient_ker_centralAction hZ
  hMc.exists_finset_lieSpan_𝔫ℂ_eq_top hM.exists_lieSpan_eq_top

/-- **The `𝔫`-adic quotients of a Harish-Chandra module are finite-dimensional**, for compatible
modules on which `K` commutes with the centre of `U(𝔤)`. -/
theorem IsHarishChandraModule.finiteDimensional_quotient_lowerCentralSeries_𝔫ℂ
    (hM : M.IsHarishChandraModule)
    (hMc : M.IsCompatible ((LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ).toLinearMap ∘ₗ
      (D.K.subtype.groupLieAlgebraMap J I).toLinearMap))
    (hZ : ∀ (g : D.K) (z : Z) (v : V),
      M.ρ g (centralAction ℂ 𝔤ℂ V z v) = centralAction ℂ 𝔤ℂ V z (M.ρ g v)) (k : ℕ) :
    FiniteDimensional ℂ (V ⧸ LieModule.lowerCentralSeries ℂ D.𝔫ℂ V k) :=
  finiteDimensional_quotient_of_exists_finset_lieSpan_eq_top
    (hM.exists_finset_lieSpan_𝔫ℂ_eq_top hMc hZ) k

end TauCeti.GKModule
