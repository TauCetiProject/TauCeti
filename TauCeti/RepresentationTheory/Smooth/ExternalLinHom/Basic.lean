/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LinHom.External
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
public import TauCeti.RepresentationTheory.Smooth.ExternalTensor
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.Contraction.Projective
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants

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
the smooth dual `V^∨` (`Representation.smoothDualTensorHom`). It is injective when `W` is
projective. It is an isomorphism when moreover `ρ` is admissible and `G` has a compact open subgroup
whose pro-order is invertible in the coefficients (`Representation.smoothDualTensorHomEquiv`). Under
these hypotheses, with `V` projective, `End(V)^∞ ≅ V^∨ ⊗ V` as a representation of `G × G`. Over a
field all modules are projective.

## Main definitions

* `Representation.smoothDualTensorHom ρ σ`: the intertwining map `V^∨ ⊗ W → Hom(V, W)^∞`.
* `Representation.smoothDualTensorHomEquiv ρ σ hG`: for `ρ` admissible, `W` projective and `G` with
  a compact open subgroup of invertible pro-order, the isomorphism `V^∨ ⊗ W ≅ Hom(V, W)^∞`.

## Main results

* `Representation.mem_smoothVectors_externalLinHom_iff`: the smooth vectors of `Hom(V, W)`.
* `Representation.smoothVectors_externalLinHom_eq_top_of_le_stabilizer`: if open subgroups of `G`
  and `H` act trivially on `V` and `W`, every operator `V → W` is smooth.
* `Representation.smoothDualTensorHom_injective`, `Representation.smoothDualTensorHom_surjective`,
  `Representation.smoothDualTensorHom_bijective`.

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

/-- If an open subgroup of `G` fixes every vector of `V` and an open subgroup of `H` fixes every
vector of `W`, then every operator `V → W` is smooth. -/
theorem smoothVectors_externalLinHom_eq_top_of_le_stabilizer {K : OpenSubgroup G}
    {L : OpenSubgroup H} (hK : ∀ v, (K : Subgroup G) ≤ ρ.stabilizer v)
    (hL : ∀ w, (L : Subgroup H) ≤ σ.stabilizer w) : (externalLinHom ρ σ).smoothVectors = ⊤ :=
  eq_top_iff.2 fun T _ ↦ mem_smoothVectors_externalLinHom_iff.2
    ⟨⟨K, fun _ hg ↦ LinearMap.ext fun v ↦ congrArg T (mem_stabilizer.1 (hK v hg))⟩,
      L, fun _ hh ↦ LinearMap.ext fun v ↦ mem_stabilizer.1 (hL (T v) hh)⟩

/-- Every operator between trivial representations is smooth. -/
theorem smoothVectors_externalLinHom_eq_top_of_isTrivial [ρ.IsTrivial] [σ.IsTrivial] :
    (externalLinHom ρ σ).smoothVectors = ⊤ :=
  smoothVectors_externalLinHom_eq_top_of_le_stabilizer (K := ⊤) (L := ⊤)
    (fun v g _ ↦ mem_stabilizer.2 (isTrivial_apply ρ g v))
    fun w h _ ↦ mem_stabilizer.2 (isTrivial_apply σ h w)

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

/-- The operator attached to a tensor in `V^∨ ⊗ W` is its image under `dualTensorHom`. -/
theorem coe_smoothDualTensorHom [σ.IsSmooth] (t : ρ.dual.smoothVectors.toSubmodule ⊗[k] W) :
    (smoothDualTensorHom ρ σ t : V →ₗ[k] W) =
      dualTensorHom k V W (ρ.dual.smoothVectors.toSubmodule.subtype.rTensor W t) := by
  simp [smoothDualTensorHom]

@[simp]
theorem coe_smoothDualTensorHom_tmul_apply [σ.IsSmooth] (l : ρ.dual.smoothVectors.toSubmodule)
    (w : W) (v : V) :
    (smoothDualTensorHom ρ σ (l ⊗ₜ w) : V →ₗ[k] W) v = (l : Dual k V) v • w := by
  simp [coe_smoothDualTensorHom]

variable (ρ σ) in
/-- A tensor in `V^∨ ⊗ W`, for `W` projective, is determined by the operator `V → W` it defines. -/
theorem smoothDualTensorHom_injective [σ.IsSmooth] [Module.Projective k W] :
    Function.Injective (smoothDualTensorHom ρ σ) := by
  have h : Function.Injective (dualTensorHom k V W ∘ₗ
      ρ.dual.smoothVectors.toSubmodule.subtype.rTensor W) :=
    (dualTensorHom_injective k V W).comp
      (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _))
  exact fun s t hst ↦ h (by simpa [coe_smoothDualTensorHom] using congrArg Subtype.val hst)

end Semiring

section Ring

variable {k G H V W : Type*} [CommRing k] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [SeparatelyContinuousMul G] [SeparatelyContinuousMul H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k H W} [σ.IsSmooth] {U₀ : OpenSubgroup G}

/-- A smooth operator `V → W` factors through the averaging projector onto some `V^K`. So the map
`V^∨ ⊗ W → Hom(V, W)^∞` is surjective if `(V^K)^* ⊗ W → Hom(V^K, W)` is surjective for all small
`K`. -/
private theorem smoothDualTensorHom_surjective_of_forall [ρ.IsSmooth]
    (hU₀ : IsCompact (U₀ : Set G)) (hA : HasUnitProOrder k U₀)
    (h : ∀ K ≤ U₀, Function.Surjective
      (dualTensorHom k (invariants (ρ.comp (K : Subgroup G).subtype)) W)) :
    Function.Surjective (smoothDualTensorHom ρ σ) := by
  rintro ⟨T, hT⟩
  obtain ⟨⟨K₀, hK₀⟩, -⟩ := mem_smoothVectors_externalLinHom_iff.1 hT
  let K := U₀ ⊓ K₀
  have hKu : HasUnitProOrder k K := hA.mono_openSubgroup hU₀ inf_le_left
  have : CompactSpace K := isCompact_iff_compactSpace.1 (hU₀.inter_right K₀.isClosed)
  have : IsSmooth (ρ.comp (K : Subgroup G).subtype) := .comp continuous_subtypeVal
  have hp := isProj_smoothAverage (ρ.comp (K : Subgroup G).subtype) hKu
  -- A tensor in `(V^K)^* ⊗ W` gives one in `V^∨ ⊗ W`, whose operator first averages over `K`.
  let i : Dual k (invariants (ρ.comp (K : Subgroup G).subtype)) →ₗ[k]
      ρ.dual.smoothVectors.toSubmodule :=
    Submodule.subtype _ ∘ₗ (ρ.smoothDualInvariantsEquiv K hKu).symm.toLinearMap
  have hi (t v) : (smoothDualTensorHom ρ σ (i.rTensor W t) : V →ₗ[k] W) v =
      dualTensorHom k _ W t (hp.codRestrict v) := by
    induction t using TensorProduct.inductionOn with
    | tmul l w => simp [i]
    | add s t hs ht => simp [hs, ht]
  obtain ⟨t, ht⟩ := h K inf_le_left (T ∘ₗ Submodule.subtype _)
  refine ⟨i.rTensor W t, Subtype.ext (LinearMap.ext fun v ↦ ?_)⟩
  rw [hi, ht, LinearMap.comp_apply, Submodule.subtype_apply, hp.codRestrict_apply]
  exact map_smoothAverage_of_forall_apply_eq _ hKu T fun g ↦
    LinearMap.congr_fun (hK₀ g g.property.2) v

/-- **Smooth operators out of an admissible representation have finite rank.** If `ρ` is admissible
on a projective module, for instance over a field, and `G` has a compact open subgroup of invertible
pro-order, every smooth operator `V → W` is a finite sum of rank-one operators `v ↦ l(v) • w` with
`l` smooth. If `W` is projective instead of `V`, see
`Representation.smoothDualTensorHom_bijective`. -/
theorem smoothDualTensorHom_surjective [Module.Projective k V] [ρ.IsAdmissible]
    (hU₀ : IsCompact (U₀ : Set G)) (hA : HasUnitProOrder k U₀) :
    Function.Surjective (smoothDualTensorHom ρ σ) :=
  smoothDualTensorHom_surjective_of_forall hU₀ hA fun K hK ↦ by
    -- `V^K` is finite, and it is projective as a direct summand of `V`.
    have hKc : IsCompact (K : Set G) := hU₀.of_isClosed_subset K.isClosed hK
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    have := IsAdmissible.finite_invariants (ρ := ρ) K hKc
    have : IsSmooth (ρ.comp (K : Subgroup G).subtype) := .comp continuous_subtypeVal
    have hp := isProj_smoothAverage (ρ.comp (K : Subgroup G).subtype) (hA.mono_openSubgroup hU₀ hK)
    have : Module.Projective k (invariants (ρ.comp (K : Subgroup G).subtype)) :=
      .of_split (Submodule.subtype _) hp.codRestrict (LinearMap.ext hp.codRestrict_apply_cod)
    exact dualTensorHom_bijective.2

variable [Module.Projective k W]

/-- For `ρ` admissible, `σ` smooth on a projective module `W`, and a compact open subgroup of `G` of
invertible pro-order, the map `V^∨ ⊗ W → Hom(V, W)^∞` is bijective. -/
theorem smoothDualTensorHom_bijective [ρ.IsAdmissible] (hU₀ : IsCompact (U₀ : Set G))
    (hA : HasUnitProOrder k U₀) : Function.Bijective (smoothDualTensorHom ρ σ) :=
  ⟨smoothDualTensorHom_injective ρ σ, smoothDualTensorHom_surjective_of_forall hU₀ hA fun K hK ↦
    have := IsAdmissible.finite_invariants (ρ := ρ) K (hU₀.of_isClosed_subset K.isClosed hK)
    dualTensorHom_bijective_of_finite_left_projective_right.2⟩

variable (ρ σ) in
/-- **`V^∨ ⊗ W ≅ Hom(V, W)^∞`** for an admissible representation `ρ` of `G` on `V` and a smooth
representation `σ` of `H` on a projective module `W` (for instance over a field), equivariantly
for `G × H`, when `G` has a compact open subgroup of invertible pro-order. -/
noncomputable def smoothDualTensorHomEquiv [ρ.IsAdmissible]
    (hG : ∃ U₀ : OpenSubgroup G, IsCompact (U₀ : Set G) ∧ HasUnitProOrder k U₀) :
    Equiv (ρ.smoothDual.externalTensor σ)
      (externalLinHom ρ σ).smoothVectors.toRepresentation :=
  (smoothDualTensorHom ρ σ).ofBijective <|
    have ⟨_, hU₀, hA⟩ := hG
    smoothDualTensorHom_bijective hU₀ hA

variable [ρ.IsAdmissible]
  (hG : ∃ U₀ : OpenSubgroup G, IsCompact (U₀ : Set G) ∧ HasUnitProOrder k U₀)

@[simp]
theorem smoothDualTensorHomEquiv_apply (t : ρ.dual.smoothVectors.toSubmodule ⊗[k] W) :
    smoothDualTensorHomEquiv ρ σ hG t = smoothDualTensorHom ρ σ t := by
  rw [smoothDualTensorHomEquiv, IntertwiningMap.coe_ofBijective]

/-- The inverse equivalence recovers a tensor from its operator. -/
@[simp]
theorem smoothDualTensorHomEquiv_symm_smoothDualTensorHom
    (t : ρ.dual.smoothVectors.toSubmodule ⊗[k] W) :
    (smoothDualTensorHomEquiv ρ σ hG).symm (smoothDualTensorHom ρ σ t) = t := by
  rw [← smoothDualTensorHomEquiv_apply hG, Equiv.symm_apply_apply]

/-- The operator of the tensor attached to `T` is `T`. -/
@[simp]
theorem smoothDualTensorHom_smoothDualTensorHomEquiv_symm
    (T : (externalLinHom ρ σ).smoothVectors.toSubmodule) :
    smoothDualTensorHom ρ σ ((smoothDualTensorHomEquiv ρ σ hG).symm T) = T := by
  rw [← smoothDualTensorHomEquiv_apply hG, Equiv.apply_symm_apply]

end Ring

end Representation
