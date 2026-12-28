/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Homomorphisms with open kernel from a dense domain

A homomorphism `φ : D →* J`, defined on a group `D` with a dense homomorphism `ι : D →* G` into a
topological group, factors through a homomorphism `G →* J` with open kernel as soon as `φ` is
trivial on the preimage of a neighbourhood of `1`. No topology on `J` is used.

## Main results

* `DenseRange.exists_isOpen_ker_comp_eq`: the extension of `φ` along `ι`.
* `DenseRange.monoidHom_eq_of_comp_eq`: it is unique among homomorphisms with open kernel.
-/

public section

open Topology

namespace DenseRange

variable {D G J : Type*} [TopologicalSpace G] [Group G] [MulOneClass J]

/-- Two homomorphisms with open kernels that agree on a dense image are equal. -/
theorem monoidHom_eq_of_comp_eq [MulOneClass D] [SeparatelyContinuousMul G] {ι : D →* G}
    (hι : DenseRange ι) {Φ Ψ : G →* J} (hΦ : IsOpen (Φ.ker : Set G))
    (hΨ : IsOpen (Ψ.ker : Set G)) (h : Φ.comp ι = Ψ.comp ι) : Φ = Ψ := by
  let _ : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  exact DFunLike.coe_injective <| hι.equalizer (Φ.isLocallyConstant_of_isOpen_ker hΦ).continuous
    (Ψ.isLocallyConstant_of_isOpen_ker hΨ).continuous (funext fun d ↦ DFunLike.congr_fun h d)

/-- **Extension from a dense domain.** Let `ι : D →* G` have dense image and let `φ : D →* J` be
trivial on the preimage of a neighbourhood `U` of `1`. Then `φ = Φ ∘ ι` for a homomorphism
`Φ : G →* J` with open kernel. -/
theorem exists_isOpen_ker_comp_eq [Group D] [IsTopologicalGroup G] {ι : D →* G}
    (hι : DenseRange ι) (φ : D →* J) {U : Set G} (hU : U ∈ 𝓝 (1 : G))
    (h : ∀ d, ι d ∈ U → φ d = 1) :
    ∃ Φ : G →* J, IsOpen (Φ.ker : Set G) ∧ Φ.comp ι = φ := by
  have hcont : Continuous fun p : G × G ↦ p.1⁻¹ * p.2 := continuous_fst.inv.mul continuous_snd
  have hU' : (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' U ∈ 𝓝 ((1 : G), (1 : G)) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨V₁, hV₁, V₂, hV₂, hV⟩ := mem_nhds_prod_iff.1 hU'
  obtain ⟨V, hVsub, hVopen, h1V⟩ := mem_nhds_iff.1 (Filter.inter_mem hV₁ hV₂)
  -- Two elements of `D` close to the same point of `G` have the same value.
  have key (g : G) (d d' : D) (hd : g⁻¹ * ι d ∈ V) (hd' : g⁻¹ * ι d' ∈ V) : φ d = φ d' := by
    have hmem : (g⁻¹ * ι d)⁻¹ * (g⁻¹ * ι d') ∈ U :=
      hV (Set.mk_mem_prod (hVsub hd).1 (hVsub hd').2)
    have h1 := h (d⁻¹ * d') (by simpa [mul_assoc] using hmem)
    rw [← mul_inv_cancel_left d d', map_mul, h1, mul_one]
  have hex (g : G) : ∃ d, g⁻¹ * ι d ∈ V :=
    hι.exists_mem_open (hVopen.preimage (continuous_const_mul g⁻¹)) ⟨g, by simpa using h1V⟩
  choose s hs using hex
  have hmul (g g' : G) : φ (s (g * g')) = φ (s g) * φ (s g') := by
    let W : Set (G × G) := {p | (g * g')⁻¹ * (p.1 * p.2) ∈ V ∧ g⁻¹ * p.1 ∈ V ∧ g'⁻¹ * p.2 ∈ V}
    have hW : IsOpen W :=
      (hVopen.preimage (continuous_const.mul (continuous_fst.mul continuous_snd))).inter
        ((hVopen.preimage (continuous_const.mul continuous_fst)).inter
          (hVopen.preimage (continuous_const.mul continuous_snd)))
    obtain ⟨⟨d, d'⟩, h12, h1, h2⟩ := (hι.prodMap hι).exists_mem_open hW
      ⟨(g, g'), by simp [W, h1V]⟩
    rw [key (g * g') (s (g * g')) (d * d') (hs _) (by simpa using h12), map_mul,
      key g d (s g) h1 (hs g), key g' d' (s g') h2 (hs g')]
  let Φ : G →* J :=
    { toFun := fun g ↦ φ (s g)
      map_one' := (key 1 (s 1) 1 (hs 1) (by simpa using h1V)).trans (map_one φ)
      map_mul' := hmul }
  refine ⟨Φ, ?_, MonoidHom.ext fun d ↦ key (ι d) (s (ι d)) d (hs _) (by simpa using h1V)⟩
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hinv : (fun g : G ↦ g⁻¹) ⁻¹' V ∈ 𝓝 (1 : G) :=
    continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hVopen.mem_nhds h1V)
  refine Filter.mem_of_superset hinv fun g hg ↦ ?_
  have : φ (s g) = φ 1 := key g (s g) 1 (hs g) (by simpa using hg)
  exact MonoidHom.mem_ker.2 (this.trans (map_one φ))

end DenseRange
