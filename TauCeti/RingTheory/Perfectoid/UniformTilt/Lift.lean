/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PreTilt.Lift
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Theta
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic

import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

/-!
# Continuous ring homomorphisms from Witt vectors into an untilt

Let `B` be a nonzero complete Hausdorff uniform Tate ring in which `p` is topologically nilpotent,
`B⁺ ⊆ B°` a ring of integral elements, `B♭ = uniformTilt p B` its tilt with integral tilt
`B♭⁺ = plusSubring p h`, and `θ_B : W(B♭⁺) → B⁺` Fontaine's map. For a perfect ring `k` of
characteristic `p`, the map `f ↦ θ_B ∘ W(f)` is a bijection from ring homomorphisms `k → B♭⁺` to
ring homomorphisms `W(k) → B⁺` (`wittVectorHomEquiv`). It is `PreTilt.wittVectorHomEquiv`
transported along `B♭⁺ ≃+* PreTilt B⁺ p`. It sends Teichmüller representatives to sharps,
`θ_B (W(f) [x]) = f(x)♯`, and it is natural in `k` and in `B`.

Fix `ϖ ∈ k`, give `k` its `ϖ`-adic topology and `W(k)` its `(p, [ϖ])`-adic topology. Then the
bijection restricts to a bijection between the continuous `f : k → B♭⁺` for which `f ϖ` is a unit
of `B♭` and the continuous `g : W(k) → B⁺` for which `g [ϖ]` is a unit of `B`
(`continuousWittVectorHomEquiv`). Both conditions say that the image of `ϖ` is a pseudouniformiser,
of `B♭` on one side and, through `g [ϖ] = (f ϖ)♯`, of `B` on the other, and units and topological
nilpotence in the tilt are detected on zeroth coordinates. The unit conditions are tested in the
Tate rings `B♭` and `B`, not in their integral subrings.

For `k = O_F`, the valuation ring of a perfectoid field `F` of characteristic `p` with
pseudouniformiser `ϖ`, these are the two descriptions of a point of `D([ϖ])` in
`Spa(W(O_F), W(O_F))` with values in an untilt: by its tilted map `O_F → B♭⁺`, or by the map
`θ_B ∘ W(f)` on Witt vectors. When moreover `p` is invertible in `B`, the point lies in the period
domain `D(p) ∩ D([ϖ])`.

## Main definitions

* `TauCeti.Perfectoid.uniformTilt.wittVectorHomEquiv p h k`: the bijection
  `(k →+* B♭⁺) ≃ (W(k) →+* B⁺)`, `f ↦ θ_B ∘ W(f)`.
* `TauCeti.Perfectoid.uniformTilt.continuousWittVectorHomEquiv`: its restriction to continuous
  maps sending `ϖ`, respectively `[ϖ]`, to a unit of `B♭`, respectively `B`.

## Main results

* `TauCeti.Perfectoid.uniformTilt.wittVectorHomEquiv_apply_teichmuller`,
  `TauCeti.Perfectoid.uniformTilt.plusSharp_wittVectorHomEquiv_symm_apply`: `[x] ↦ f(x)♯`, and the
  inverse sends `g` to the map whose values have sharp `g [x]`.
* `TauCeti.Perfectoid.uniformTilt.wittVectorHomEquiv_comp_map`,
  `TauCeti.Perfectoid.uniformTilt.wittVectorHomEquiv_map_comp`: naturality in `k` and in `B`.
* `TauCeti.Perfectoid.uniformTilt.continuous_iff_isTopologicallyNilpotent_teichmuller`: a ring
  homomorphism `W(k) → B⁺` is continuous exactly when it sends `[ϖ]` to a topologically nilpotent
  element.
* `TauCeti.Perfectoid.uniformTilt.continuous_iff_isTopologicallyNilpotent`: a ring homomorphism
  `f : k → B♭⁺` with `f ϖ` a unit of `B♭` is continuous exactly when `f ϖ` is topologically
  nilpotent.
* `TauCeti.Perfectoid.uniformTilt.continuous_wittVectorHomEquiv_and_isUnit_iff`: the two
  continuity and unit conditions correspond under `wittVectorHomEquiv`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Proposition
  II.1.2 and its proof.
* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Lemma 3.2.
* K. S. Kedlaya, *Nonarchimedean geometry of Witt vectors and the tilting equivalence*, in
  *Perfectoid Spaces: Lectures from the 2017 Arizona Winter School*, Lemma 2.7.1.
-/

public section

open TauCeti.Huber
open WittVector (teichmuller)

namespace TauCeti.Perfectoid.uniformTilt

variable {p : ℕ} {B : Type*} [CommRing B] [Fact p.Prime] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [hpn : Fact (IsTopologicallyNilpotent (p : B))] [Nontrivial B]
  {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)
  {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

local notation "𝕎" => WittVector p

/-- `θ_B ∘ W(f)` is the image of `f`, composed with `B♭⁺ ≃+* PreTilt B⁺ p`, under the universal
property of Mathlib's tilt. -/
private theorem theta_comp_map [Fact (¬IsUnit (p : Bplus))]
    [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus] (f : k →+* plusSubring p h) :
    PreTilt.wittVectorHomEquiv p k Bplus ((plusEquivPreTilt p h).toRingHom.comp f) =
      (theta p h).comp (WittVector.map f) :=
  WittVector.ringHom_ext_teichmuller fun x ↦ by
    simp [WittVector.map_teichmuller, WittVector.fontaineTheta_teichmuller]

variable (p k) in
/-- **Ring homomorphisms from `W(k)` into an untilt.** For a perfect ring `k` of characteristic `p`,
ring homomorphisms `f : k →+* B♭⁺` into the integral tilt correspond to ring homomorphisms
`W(k) →+* B⁺` by `f ↦ θ_B ∘ W(f)` (`wittVectorHomEquiv_apply`). The inverse sends `g` to the map
whose values have sharp `g [x]` (`plusSharp_wittVectorHomEquiv_symm_apply`). -/
noncomputable def wittVectorHomEquiv : (k →+* plusSubring p h) ≃ (𝕎 k →+* Bplus) :=
  have : Fact (¬IsUnit (p : Bplus)) :=
    ⟨h.not_isUnit_natCast_of_isTopologicallyNilpotent p hpn.out⟩
  have := h.isAdicComplete_span_natCast p hpn.out
  ({ toFun f := (plusEquivPreTilt p h).toRingHom.comp f
     invFun f := (plusEquivPreTilt p h).symm.toRingHom.comp f
     left_inv f := RingHom.ext fun _ ↦ by simp
     right_inv f := RingHom.ext fun _ ↦ by simp } :
      (k →+* plusSubring p h) ≃ (k →+* PreTilt Bplus p)).trans
    (PreTilt.wittVectorHomEquiv p k Bplus)

/-- `wittVectorHomEquiv` is `f ↦ θ_B ∘ W(f)`. -/
@[simp]
theorem wittVectorHomEquiv_apply (f : k →+* plusSubring p h) :
    wittVectorHomEquiv p h k f = (theta p h).comp (WittVector.map f) :=
  have : Fact (¬IsUnit (p : Bplus)) :=
    ⟨h.not_isUnit_natCast_of_isTopologicallyNilpotent p hpn.out⟩
  have := h.isAdicComplete_span_natCast p hpn.out
  theta_comp_map h f

/-- **`θ_B (W(f) [x]) = f(x)♯`**: the ring homomorphism attached to `f` sends the Teichmüller
representative of `x` to the sharp of `f x`. -/
theorem wittVectorHomEquiv_apply_teichmuller (f : k →+* plusSubring p h) (x : k) :
    wittVectorHomEquiv p h k f (teichmuller p x) = plusSharp p h (f x) := by
  simp [WittVector.map_teichmuller]

/-- The inverse of `wittVectorHomEquiv` sends `g : W(k) →+* B⁺` to the map `k →+* B♭⁺` whose value
at `x` has sharp `g [x]`. -/
@[simp]
theorem plusSharp_wittVectorHomEquiv_symm_apply (g : 𝕎 k →+* Bplus) (x : k) :
    plusSharp p h ((wittVectorHomEquiv p h k).symm g x) = g (teichmuller p x) := by
  have : Fact (¬IsUnit (p : Bplus)) :=
    ⟨h.not_isUnit_natCast_of_isTopologicallyNilpotent p hpn.out⟩
  have := h.isAdicComplete_span_natCast p hpn.out
  simp [wittVectorHomEquiv]

/-- **Naturality in `k`**: precomposing with a ring homomorphism `φ : k' →+* k` of perfect rings
corresponds to precomposing with `W(φ)`. -/
theorem wittVectorHomEquiv_comp_map {k' : Type*} [CommRing k'] [CharP k' p] [PerfectRing k' p]
    (f : k →+* plusSubring p h) (φ : k' →+* k) :
    wittVectorHomEquiv p h k' (f.comp φ) =
      (wittVectorHomEquiv p h k f).comp (WittVector.map φ) :=
  have := h.isAdicComplete_span_natCast p hpn.out
  WittVector.ringHom_ext_teichmuller fun x ↦ by simp [WittVector.map_teichmuller]

/-- **Naturality in `B`**: for a continuous ring homomorphism `g : B → C` carrying `B⁺` into `C⁺`,
composing with the tilt `g♭ : B♭⁺ → C♭⁺` corresponds to composing with `g : B⁺ → C⁺`. -/
theorem wittVectorHomEquiv_map_comp {C : Type*} [CommRing C] [UniformSpace C]
    [IsUniformAddGroup C] [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    [IsUniform C] [Fact (IsTopologicallyNilpotent (p : C))] [Nontrivial C]
    {Cplus : Subring C} (hC : IsRingOfIntegralElements Cplus)
    (g : B →+* C) (hg : Continuous g) (hgplus : ∀ x ∈ Bplus, g x ∈ Cplus)
    (f : k →+* plusSubring p h) :
    wittVectorHomEquiv p hC k (((map (p := p) g hg).restrict _ _
        fun _ hy ↦ map_mem_plusSubring g hg hgplus hy).comp f) =
      (g.restrict Bplus Cplus hgplus).comp (wittVectorHomEquiv p h k f) :=
  have := hC.isAdicComplete_span_natCast p Fact.out
  WittVector.ringHom_ext_teichmuller fun x ↦ Subtype.ext <| by
    simp [coe_plusSharp, coeff_map]

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] [Nontrivial B] [CharP k p]
  [PerfectRing k p] in
include h in
/-- **Continuity on Witt vectors.** If `W(k)` carries its `(p, [ϖ])`-adic topology, a ring
homomorphism `g : W(k) →+* B⁺` is continuous exactly when `g [ϖ]` is topologically nilpotent in
`B`. The condition on `p` is automatic, as `p` is topologically nilpotent in `B`. -/
theorem continuous_iff_isTopologicallyNilpotent_teichmuller [TopologicalSpace (𝕎 k)] {ϖ : k}
    (hW : IsAdic (Ideal.span {(p : 𝕎 k), teichmuller p ϖ})) (g : 𝕎 k →+* Bplus) :
    Continuous g ↔ IsTopologicallyNilpotent (g (teichmuller p ϖ) : B) := by
  -- the topology of `B⁺` is the `π`-adic one for a pseudouniformiser `π ∈ B⁺`
  obtain ⟨π, hπ⟩ := h.exists_isPseudoUniformizer
  have hJ := Subring.isAdic_span_singleton_of_isOpen_of_isBounded Bplus h.isOpen h.isBounded hπ
    π.property
  -- topological nilpotence in `B⁺` is topological nilpotence in `B`
  have hnil (y : Bplus) : y ∈ (Ideal.span {π}).radical ↔ IsTopologicallyNilpotent (y : B) :=
    hJ.isTopologicallyNilpotent_iff_mem_radical.symm.trans
      ⟨fun hy ↦ hy.map (φ := Bplus.subtype) continuous_subtypeVal,
        fun hy ↦ isTopologicallyNilpotent_mk y.property hy⟩
  rw [hW.continuous_iff_map_le_radical hJ hW (Submodule.fg_span (Set.toFinite _)),
    Ideal.map_span, Ideal.span_le]
  simp [Set.insert_subset_iff, hnil, hpn.out]

omit [Nontrivial B] [CharP k p] [PerfectRing k p] in
/-- **Continuity on the perfect ring.** If `k` carries its `ϖ`-adic topology, a ring homomorphism
`f : k →+* B♭⁺` such that `f ϖ` is a unit of `B♭` is continuous exactly when `f ϖ` is
topologically nilpotent. -/
theorem continuous_iff_isTopologicallyNilpotent [TopologicalSpace k] {ϖ : k}
    (hk : IsAdic (Ideal.span {ϖ})) (f : k →+* plusSubring p h)
    (hu : IsUnit (f ϖ : uniformTilt p B)) :
    Continuous f ↔ IsTopologicallyNilpotent (f ϖ : uniformTilt p B) := by
  refine ⟨fun hf ↦ ((hk.isTopologicallyNilpotent_of_mem (Ideal.mem_span_singleton_self ϖ)).map
    hf).map (φ := (plusSubring p h).subtype) continuous_subtypeVal, fun hnil ↦ ?_⟩
  -- `f ϖ` is a pseudouniformiser of `B♭`, so the topology of `B♭⁺` is the `f ϖ`-adic one
  have hJ := Subring.isAdic_span_singleton_of_isOpen_of_isBounded (plusSubring p h)
    (isOpen_plusSubring h) (isBounded_plusSubring h)
    (isPseudoUniformizer_iff.mpr ⟨hu, hnil⟩) (f ϖ).property
  refine hk.continuous_of_map_le_radical hJ (Submodule.fg_span_singleton ϖ) ?_
  rw [Ideal.map_span, Set.image_singleton]
  exact Ideal.le_radical

variable [TopologicalSpace k] [TopologicalSpace (WittVector p k)] {ϖ : k}

/-- **The continuity and unit conditions correspond.** With the `ϖ`-adic topology on `k` and the
`(p, [ϖ])`-adic topology on `W(k)`, a ring homomorphism `f : k →+* B♭⁺` is continuous with `f ϖ` a
unit of `B♭` exactly when `θ_B ∘ W(f)` is continuous with value at `[ϖ]` a unit of `B`. -/
theorem continuous_wittVectorHomEquiv_and_isUnit_iff (hk : IsAdic (Ideal.span {ϖ}))
    (hW : IsAdic (Ideal.span {(p : 𝕎 k), teichmuller p ϖ})) (f : k →+* plusSubring p h) :
    (Continuous (wittVectorHomEquiv p h k f) ∧
        IsUnit (wittVectorHomEquiv p h k f (teichmuller p ϖ) : B)) ↔
      Continuous f ∧ IsUnit (f ϖ : uniformTilt p B) := by
  rw [continuous_iff_isTopologicallyNilpotent_teichmuller h hW,
    wittVectorHomEquiv_apply_teichmuller, coe_plusSharp, ← isTopologicallyNilpotent_iff_coeff_zero,
    ← isUnit_iff_coeff_zero]
  exact ⟨fun ⟨hnil, hu⟩ ↦ ⟨(continuous_iff_isTopologicallyNilpotent h hk f hu).mpr hnil, hu⟩,
    fun ⟨hf, hu⟩ ↦ ⟨(continuous_iff_isTopologicallyNilpotent h hk f hu).mp hf, hu⟩⟩

/-- **The bounded Witt–`θ` correspondence.** With the `ϖ`-adic topology on `k` and the
`(p, [ϖ])`-adic topology on `W(k)`, `f ↦ θ_B ∘ W(f)` is a bijection from continuous ring
homomorphisms `f : k →+* B♭⁺` with `f ϖ` a unit of `B♭` to continuous ring homomorphisms
`g : W(k) →+* B⁺` with `g [ϖ]` a unit of `B`. -/
noncomputable def continuousWittVectorHomEquiv (hk : IsAdic (Ideal.span {ϖ}))
    (hW : IsAdic (Ideal.span {(p : 𝕎 k), teichmuller p ϖ})) :
    {f : k →+* plusSubring p h // Continuous f ∧ IsUnit (f ϖ : uniformTilt p B)} ≃
      {g : 𝕎 k →+* Bplus // Continuous g ∧ IsUnit (g (teichmuller p ϖ) : B)} :=
  (wittVectorHomEquiv p h k).subtypeEquiv fun f ↦
    (continuous_wittVectorHomEquiv_and_isUnit_iff h hk hW f).symm

/-- `continuousWittVectorHomEquiv` is `wittVectorHomEquiv` on underlying maps. -/
@[simp]
theorem coe_continuousWittVectorHomEquiv_apply (hk : IsAdic (Ideal.span {ϖ}))
    (hW : IsAdic (Ideal.span {(p : 𝕎 k), teichmuller p ϖ}))
    (f : {f : k →+* plusSubring p h // Continuous f ∧ IsUnit (f ϖ : uniformTilt p B)}) :
    (continuousWittVectorHomEquiv h hk hW f : 𝕎 k →+* Bplus) = wittVectorHomEquiv p h k f :=
  (rfl)

/-- The inverse of `continuousWittVectorHomEquiv` is the inverse of `wittVectorHomEquiv` on
underlying maps. -/
@[simp]
theorem coe_continuousWittVectorHomEquiv_symm_apply (hk : IsAdic (Ideal.span {ϖ}))
    (hW : IsAdic (Ideal.span {(p : 𝕎 k), teichmuller p ϖ}))
    (g : {g : 𝕎 k →+* Bplus // Continuous g ∧ IsUnit (g (teichmuller p ϖ) : B)}) :
    ((continuousWittVectorHomEquiv h hk hW).symm g : k →+* plusSubring p h) =
      (wittVectorHomEquiv p h k).symm g :=
  (rfl)

end TauCeti.Perfectoid.uniformTilt
