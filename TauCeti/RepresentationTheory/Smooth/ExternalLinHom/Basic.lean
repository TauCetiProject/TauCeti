/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LinHom.External
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.Contraction.Free
import TauCeti.RepresentationTheory.Smooth.Averaging

/-!
# Smooth vectors of an external Hom representation

Let `ρ` be a representation of a topological group `G` on `V` and `σ` a representation of a
topological group `H` on `W`. The group `G × H` acts on `Hom(V, W)` by
`(g, h) • T = σ(h) ∘ T ∘ ρ(g⁻¹)` (`Representation.externalLinHom ρ σ`, domain group first), and
`Hom(V, W)^∞` denotes the smooth vectors of this representation. They are the operators `T` with
`T ∘ ρ(g) = T` and `σ(h) ∘ T = T` for `g` and `h` near the identity
(`Representation.mem_smoothVectors_externalLinHom_iff`).

A smooth linear form `l` on `V` and a vector `w` of a smooth `σ` give the rank-one operator
`v ↦ l(v) • w`, which is smooth. This defines a `G × H`-equivariant map `V^∨ ⊗ W → Hom(V, W)^∞` on
the smooth dual `V^∨` (`Representation.smoothDualTensorHom`). Over a field it is injective, and
it is an isomorphism when `ρ` is admissible (`Representation.smoothDualTensorHomEquiv`). Thus
`End(V)^∞ ≅ V^∨ ⊗ V` as a representation of `G × G` for `V` admissible.

## Main definitions

* `Representation.smoothDualTensorHom ρ σ`: the intertwining map `V^∨ ⊗ W → Hom(V, W)^∞`.
* `Representation.smoothDualTensorHomEquiv σ hG`: for `ρ` admissible over a field, the isomorphism
  `V^∨ ⊗ W ≅ Hom(V, W)^∞`.

## Main results

* `Representation.instIsSmoothExternalTensor`: an external tensor product of smooth representations
  is smooth.
* `Representation.mem_smoothVectors_externalLinHom_iff`: the smooth vectors of `Hom(V, W)`.
* `Representation.smoothDualTensorHom_injective`, `Representation.smoothDualTensorHom_surjective`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §4.2, p. 19, and §5.2, pp. 23–25.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §2.8 and §10.
-/

public section

open Module TauCeti
open scoped TensorProduct

namespace Representation

section Semiring

variable {k G H V W : Type*} [CommSemiring k] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k H W}

/-- The external tensor product of two smooth representations is smooth. -/
instance instIsSmoothExternalTensor [SeparatelyContinuousMul G] [SeparatelyContinuousMul H]
    [ρ.IsSmooth] [σ.IsSmooth] : (ρ.externalTensor σ).IsSmooth := by
  have h₁ : IsSmooth (ρ.comp (MonoidHom.fst G H)) := .comp continuous_fst
  have h₂ : IsSmooth (σ.comp (MonoidHom.snd G H)) := .comp continuous_snd
  have h : ρ.externalTensor σ =
      tprod (ρ.comp (MonoidHom.fst G H)) (σ.comp (MonoidHom.snd G H)) :=
    MonoidHom.ext fun p ↦ by simp [tprod_apply]
  rw [h]
  infer_instance

omit [TopologicalSpace G] [TopologicalSpace H] in
/-- A pair `(g, h)` fixes the operator `T` exactly when `σ(h) ∘ T = T ∘ ρ(g)`. -/
theorem mem_stabilizer_externalLinHom_iff {T : V →ₗ[k] W} {p : G × H} :
    p ∈ (externalLinHom ρ σ).stabilizer T ↔ σ p.2 ∘ₗ T = T ∘ₗ ρ p.1 := by
  simp only [mem_stabilizer, externalLinHom_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ LinearMap.ext fun v ↦ ?_⟩
  · nth_rw 2 [← h]
    ext
    simp
  · simpa using LinearMap.congr_fun h (ρ p.1⁻¹ v)

variable [SeparatelyContinuousMul G] [SeparatelyContinuousMul H]

/-- **The smooth vectors of `Hom(V, W)`** are the operators unchanged by composition with `ρ(g)` for
`g` in an open subgroup of `G` and with `σ(h)` for `h` in an open subgroup of `H`. -/
theorem mem_smoothVectors_externalLinHom_iff {T : V →ₗ[k] W} :
    T ∈ (externalLinHom ρ σ).smoothVectors ↔
      (∃ K : OpenSubgroup G, ∀ g ∈ K, T ∘ₗ ρ g = T) ∧
        ∃ L : OpenSubgroup H, ∀ h ∈ L, σ h ∘ₗ T = T := by
  rw [mem_smoothVectors_iff_exists_openSubgroup]
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨⟨U.comap (MonoidHom.inl G H) (Continuous.prodMk_left (1 : H)), fun g hg ↦ ?_⟩,
      ⟨U.comap (MonoidHom.inr G H) (Continuous.prodMk_right (1 : G)), fun h hh ↦ ?_⟩⟩
    · simpa [Module.End.one_eq_id] using (mem_stabilizer_externalLinHom_iff.1 (hU hg)).symm
    · simpa [Module.End.one_eq_id] using mem_stabilizer_externalLinHom_iff.1 (hU hh)
  · rintro ⟨⟨K, hK⟩, L, hL⟩
    refine ⟨K.prod L, fun p hp ↦ mem_stabilizer_externalLinHom_iff.2 ?_⟩
    rw [hK _ hp.1, hL _ hp.2]

/-- Every operator between trivial representations is smooth. -/
theorem smoothVectors_externalLinHom_eq_top_of_isTrivial [ρ.IsTrivial] [σ.IsTrivial] :
    (externalLinHom ρ σ).smoothVectors = ⊤ :=
  eq_top_iff.2 fun T _ ↦ mem_smoothVectors_externalLinHom_iff.2
    ⟨⟨⊤, fun g _ ↦ by rw [IsTrivial.out (ρ := ρ) g, LinearMap.comp_id]⟩,
      ⊤, fun h _ ↦ by rw [IsTrivial.out (ρ := σ) h, LinearMap.id_comp]⟩

variable (ρ σ) in
/-- The `G × H`-equivariant map `V^∨ ⊗ W → Hom(V, W)^∞` sending `l ⊗ w` to the rank-one operator
`v ↦ l(v) • w`, for `V^∨` the smooth dual of `ρ` and `σ` smooth. It is the restriction of
`dualTensorHom`. -/
noncomputable def smoothDualTensorHom [σ.IsSmooth] :
    IntertwiningMap (ρ.smoothDual.externalTensor σ)
      (externalLinHom ρ σ).smoothVectors.toRepresentation :=
  IntertwiningMap.liftSmoothVectors (σ := externalLinHom ρ σ)
    { toLinearMap := dualTensorHom k V W ∘ₗ
        ρ.dual.smoothVectors.toSubmodule.subtype.rTensor W
      isIntertwining' p := TensorProduct.ext' fun l w ↦ by
        ext v
        simp [dual_apply, Dual.transpose_apply] }

@[simp]
theorem coe_smoothDualTensorHom_tmul_apply [σ.IsSmooth] (l : ρ.dual.smoothVectors.toSubmodule)
    (w : W) (v : V) :
    (smoothDualTensorHom ρ σ (l ⊗ₜ w) : V →ₗ[k] W) v = (l : Dual k V) v • w := by
  simp [smoothDualTensorHom]

end Semiring

section Field

variable {k G H V W : Type*} [Field k] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [SeparatelyContinuousMul G] [SeparatelyContinuousMul H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : Representation k G V) (σ : Representation k H W) [σ.IsSmooth]

/-- Over a field, a tensor in `V^∨ ⊗ W` is determined by the operator `V → W` it defines. -/
theorem smoothDualTensorHom_injective : Function.Injective (smoothDualTensorHom ρ σ) := by
  have h : Function.Injective (dualTensorHom k V W ∘ₗ
      ρ.dual.smoothVectors.toSubmodule.subtype.rTensor W) :=
    (dualTensorHom_injective k V W).comp
      (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _))
  exact fun s t hst ↦ h (by simpa [smoothDualTensorHom] using congrArg Subtype.val hst)

variable {ρ σ}

/-- **Smooth operators out of an admissible representation have finite rank.** If `ρ` is admissible
and the compact open subgroups of `G` of invertible pro-order form a neighbourhood basis of `1`,
every smooth operator `V → W` is a finite sum of rank-one operators `v ↦ l(v) • w` with `l` smooth:
it factors through the averaging projector onto some finite-dimensional `V^K`. -/
theorem smoothDualTensorHom_surjective [ρ.IsAdmissible] (hG : HasCofinalUnitProOrder k G) :
    Function.Surjective (smoothDualTensorHom ρ σ) := by
  rintro ⟨T, hT⟩
  obtain ⟨⟨K₀, hK₀⟩, -⟩ := mem_smoothVectors_externalLinHom_iff.1 hT
  obtain ⟨K, hKc, hKu, hK⟩ := hG.exists_le K₀
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have : IsSmooth (ρ.comp (K : Subgroup G).subtype) := .comp continuous_subtypeVal
  let e := smoothAverage (ρ.comp (K : Subgroup G).subtype) hKu
  have hTe (v : V) : T (e v) = T v := map_smoothAverage_of_forall_apply_eq _ hKu T fun g ↦
    LinearMap.congr_fun (hK₀ g (hK g.property)) v
  have := IsAdmissible.finite_invariants (ρ := ρ) K hKc
  let b := finBasis k (invariants (ρ.comp (K : Subgroup G).subtype))
  let e' : V →ₗ[k] invariants (ρ.comp (K : Subgroup G).subtype) :=
    e.codRestrict _ (smoothAverage_apply_mem_invariants _ hKu)
  have hl (i) : b.coord i ∘ₗ e' ∈ ρ.dual.smoothVectors := by
    refine mem_smoothVectors_iff_exists_openSubgroup.2 ⟨K, fun g hg ↦ ?_⟩
    refine (mem_stabilizer_dual_iff).2 fun v ↦ congrArg (b.coord i) (Subtype.ext ?_)
    exact smoothAverage_apply_apply _ hKu ⟨g, hg⟩ v
  refine ⟨∑ i, (⟨b.coord i ∘ₗ e', hl i⟩ : ρ.dual.smoothVectors.toSubmodule) ⊗ₜ[k] T (b i),
    Subtype.ext (LinearMap.ext fun v ↦ ?_)⟩
  have hv : ∑ i, b.repr (e' v) i • (b i : V) = e v := by
    have h := congrArg (Submodule.subtype _) (b.sum_repr (e' v))
    rw [map_sum] at h
    exact h
  simp [LinearMap.sum_apply, ← hTe v, ← hv]

variable (σ) in
/-- **`V^∨ ⊗ W ≅ Hom(V, W)^∞`** for an admissible representation `ρ` of `G` on `V` and a smooth
representation `σ` of `H` on `W`, equivariantly for `G × H`. -/
noncomputable def smoothDualTensorHomEquiv [ρ.IsAdmissible] (hG : HasCofinalUnitProOrder k G) :
    Equiv (ρ.smoothDual.externalTensor σ)
      (externalLinHom ρ σ).smoothVectors.toRepresentation :=
  IntertwiningMap.ofBijective (smoothDualTensorHom ρ σ)
    ⟨smoothDualTensorHom_injective ρ σ, smoothDualTensorHom_surjective hG⟩

@[simp]
theorem smoothDualTensorHomEquiv_apply [ρ.IsAdmissible] (hG : HasCofinalUnitProOrder k G)
    (t : ρ.dual.smoothVectors.toSubmodule ⊗[k] W) :
    smoothDualTensorHomEquiv σ hG t = smoothDualTensorHom ρ σ t :=
  (rfl)

end Field

end Representation
