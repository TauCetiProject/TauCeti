/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Basic
public import TauCeti.Algebra.Module.ProjectiveLattice.AwayNatCast
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Minuscule
import Mathlib.RingTheory.WittVector.Teichmuller
import TauCeti.RingTheory.Grassmannian.BaseChange
import TauCeti.RingTheory.Grassmannian.WittVector

/-!
# Minuscule lattices over the Witt vectors

Let `p` be a prime and `S` a perfect ring with `p = 0`. Reduction modulo `p` identifies
`W(S) ⧸ (p)` with `S`, so the Białynicki–Birula isomorphism for `ξ = p`
(`TauCeti.ProjectiveLattice.bialynickiBirulaEquiv`) becomes a bijection between the lattices
`p W(S)^ι ⊆ Λ ⊆ W(S)^ι` for which `W(S)^ι ⧸ Λ` is finite projective of rank `k` over `S`, and the
points over `S` of the Grassmannian of quotients of rank `k` of `S^ι`
(`TauCeti.ProjectiveLattice.wittBialynickiBirulaEquiv`). A lattice `Λ` goes to its image in `S^ι`.

## Main results

* `TauCeti.ProjectiveLattice.coeff_zero_mem_wittBialynickiBirulaEquiv_iff`: a vector of `W(S)^ι`
  lies in `Λ` exactly when its reduction lies in the point attached to `Λ`.
* `TauCeti.ProjectiveLattice.toSubmodule_wittBialynickiBirulaEquiv_of_awayNatCastBaseChange_eq`:
  compatibility with base change along any map of perfect rings.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open Module WittVector
open scoped Module.Grassmannian

namespace TauCeti.ProjectiveLattice

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {ι : Type*} [Finite ι]

local notation "𝕎" => WittVector p

variable {S : Type*} [CommRing S] [PerfectRing S p]
  [FaithfulSMul (WittVector p S) (Localization.Away (p : WittVector p S))]

variable (k ι) in
/-- **The Białynicki–Birula isomorphism for minuscule lattices over the Witt vectors.** For a
perfect ring `S` with `p = 0`, the lattices `Λ` with `p W(S)^ι ⊆ Λ ⊆ W(S)^ι` for which
`W(S)^ι ⧸ Λ` is finite projective of rank `k` over `W(S) ⧸ (p)` are the points over `S` of the
Grassmannian of quotients of rank `k` of `S^ι`. The lattice `Λ` goes to its image in `S^ι`. -/
noncomputable def wittBialynickiBirulaEquiv (hS : (p : S) = 0) :
    {Λ : ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S)) (ι → Localization.Away (p : 𝕎 S)) //
      IsMinusculeModification (p : 𝕎 S) k (standard (𝕎 S) (Localization.Away (p : 𝕎 S)) ι) Λ} ≃
      G(k, ι → S; S) :=
  (bialynickiBirulaEquiv k (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S))).trans
    (Grassmannian.wittReductionPiEquiv hS)

variable {hS : (p : S) = 0}

/-- A vector of `W(S)^ι` lies in `Λ` exactly when its vector of zeroth coordinates lies in the point
attached to `Λ`. -/
@[simp]
theorem coeff_zero_mem_wittBialynickiBirulaEquiv_iff
    {Λ : {Λ : ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
        (ι → Localization.Away (p : 𝕎 S)) //
      IsMinusculeModification (p : 𝕎 S) k (standard (𝕎 S) (Localization.Away (p : 𝕎 S)) ι) Λ}}
    {w : ι → 𝕎 S} :
    (fun i ↦ (w i).coeff 0) ∈ (wittBialynickiBirulaEquiv k ι hS Λ).toSubmodule ↔
      (fun i ↦ algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) (w i)) ∈ Λ.val := by
  rw [wittBialynickiBirulaEquiv, Equiv.trans_apply, Grassmannian.mem_wittReductionPiEquiv_iff,
    mk_mem_bialynickiBirulaEquiv_iff]

/-- A vector of `W(S)^ι` lies in the lattice attached to a point `N` of the Grassmannian exactly
when its vector of zeroth coordinates lies in `N`. -/
@[simp]
theorem algebraMap_mem_wittBialynickiBirulaEquiv_symm_iff {N : G(k, ι → S; S)} {w : ι → 𝕎 S} :
    (fun i ↦ algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) (w i)) ∈
      ((wittBialynickiBirulaEquiv k ι hS).symm N).val ↔
        (fun i ↦ (w i).coeff 0) ∈ N.toSubmodule := by
  rw [← coeff_zero_mem_wittBialynickiBirulaEquiv_iff (hS := hS), Equiv.apply_symm_apply]

/-- **Base change.** Let `f : S → T` be a map of perfect rings with `p = 0`. If `Λ'` is the base
change of `Λ` along `W(S) → W(T)`, the point attached to `Λ'` is the `T`-span of the image of the
point attached to `Λ`. -/
theorem toSubmodule_wittBialynickiBirulaEquiv_of_awayNatCastBaseChange_eq {T : Type*} [CommRing T]
    [PerfectRing T p] [FaithfulSMul (𝕎 T) (Localization.Away (p : 𝕎 T))] {hT : (p : T) = 0}
    (f : S →+* T)
    {Λ : {Λ : ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
        (ι → Localization.Away (p : 𝕎 S)) //
      IsMinusculeModification (p : 𝕎 S) k (standard (𝕎 S) (Localization.Away (p : 𝕎 S)) ι) Λ}}
    {Λ' : {Λ : ProjectiveLattice (𝕎 T) (Localization.Away (p : 𝕎 T))
        (ι → Localization.Away (p : 𝕎 T)) //
      IsMinusculeModification (p : 𝕎 T) k (standard (𝕎 T) (Localization.Away (p : 𝕎 T)) ι) Λ}}
    (h : Λ.val.awayNatCastBaseChange (WittVector.map f) = Λ'.val) :
    (wittBialynickiBirulaEquiv k ι hT Λ').toSubmodule =
      Submodule.span T ((f ∘ ·) '' (wittBialynickiBirulaEquiv k ι hS Λ).toSubmodule) := by
  let := f.toAlgebra
  have hφ : ⇑((Algebra.linearMap S T).compLeft ι) = (f ∘ ·) := by
    ext
    simp [RingHom.algebraMap_toAlgebra]
  rw [← hφ]
  -- Both points have quotients of rank `k`, so it suffices to compare the generators.
  refine Grassmannian.toSubmodule_eq_span_of_span_le
    (IsBaseChange.finitePow ι (.linearMap S T)).liftBaseChange_bijective.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨w, rfl : constantCoeff ∘ w = u⟩ := (constantCoeff_surjective p).comp_left u
  have hw := compLeft_mem_awayNatCastBaseChange (WittVector.map f)
    (coeff_zero_mem_wittBialynickiBirulaEquiv_iff.1 hu)
  rw [h] at hw
  have hwf : f ∘ constantCoeff ∘ w = fun i ↦ (WittVector.map f (w i)).coeff 0 := by
    ext i
    rw [map_coeff, Function.comp_apply, Function.comp_apply, constantCoeff_apply]
  simp only [hφ, SetLike.mem_coe]
  rw [hwf, coeff_zero_mem_wittBialynickiBirulaEquiv_iff]
  convert hw using 1
  ext i
  simp

end TauCeti.ProjectiveLattice
