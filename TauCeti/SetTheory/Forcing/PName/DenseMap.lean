/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.PName.Completion
public import TauCeti.SetTheory.Forcing.PName.Map
public import TauCeti.SetTheory.Forcing.RegularCompletion.Equivalence

/-!
# Forcing along dense maps of conditions

Let `f : P →o Q` be a *dense map* of preorders of forcing conditions: a monotone map that reflects
compatibility (if `f p` and `f p'` have a common strengthening, so do `p` and `p'`) and whose range
is dense (every condition of `Q` lies above some `f p`). It acts on poset names by mapping their
conditions (`TauCeti.Forcing.PName.map`). This file proves that forcing is invariant under this
action: a condition `p` forces a formula of set theory, with its quantifiers ranging over a family
`N` of `P`-names, exactly when `f p` forces it with the quantifiers ranging over the mapped family
and the variables assigned the mapped names. Every order isomorphism is a dense map, so in
particular forcing is equivariant under automorphisms of the forcing notion, the symmetry behind
weak homogeneity (`TauCeti.Forcing.IsWeaklyHomogeneous`).

## Implementation notes

A dense map followed by a completion map of `Q` is a completion map of `P`
(`TauCeti.Forcing.CompletionMap.comp`), and mapping conditions and then relabelling is relabelling
along the composite (`TauCeti.Forcing.PName.relabel_map`). So, by
`TauCeti.Forcing.CompletionMap.forces_iff_le_truth`, forcing at `f p` and forcing at `p` both
compare with the same Boolean value in the regular completion of `Q`, taken over the same family
of relabelled names; no separate induction on formulas is needed.

The quantifier domains are related as in `TauCeti.Forcing.BName.truth_map`: a surjection `g` from
`N` onto the family `M` of `Q`-names sends each name to its image, which covers both the image of
`N` and, for an automorphism `π`, a family `N` closed under `π` and its inverse (equivalently, one
that `π` maps onto itself, as a family closed under all automorphisms is).

## Main declarations

* `TauCeti.Forcing.PName.forcesEq_map_iff`, `TauCeti.Forcing.PName.forcesMem_map_iff`: atomic
  forcing along a dense map.
* `TauCeti.Forcing.PName.forces_map_iff`: forcing of formulas along a dense map.
* `TauCeti.Forcing.PName.forces_map_orderIso_iff`: equivariance of forcing under order
  isomorphisms.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §7 (dense embeddings, and forcing transferred along them).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (automorphisms
  of forcing notions acting on names).
-/

public section

universe u u' w

namespace TauCeti.Forcing.PName

open FirstOrder Language BoundedFormula

variable {P : Type u} {Q : Type u'} [Preorder P] [Preorder Q] {σ τ : PName.{u, w} P} {p : P}
  {α : Type*} {n : ℕ}

section DenseMap

variable (f : P →o Q) (hf : ∀ p p', (∃ s, s ≤ f p ∧ s ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p')
  (hd : ∀ q, ∃ p, f p ≤ q)

include hf hd

/-- Atomic forcing of equality along a dense map: `f p` forces the mapped names equal exactly when
`p` forces the names equal. -/
theorem forcesEq_map_iff : (σ.map f).ForcesEq (τ.map f) (f p) ↔ σ.ForcesEq τ p := by
  -- Both sides compare with the same Boolean value in the regular completion of `Q`.
  rw [regularCompletionMap.forcesEq_iff_le_eqVal_relabel,
    (regularCompletionMap.comp f hf hd).forcesEq_iff_le_eqVal_relabel, relabel_map, relabel_map,
    CompletionMap.coe_comp, Function.comp_apply]

/-- Atomic forcing of membership along a dense map: `f p` forces membership between the mapped
names exactly when `p` forces membership between the names. -/
theorem forcesMem_map_iff : (σ.map f).ForcesMem (τ.map f) (f p) ↔ σ.ForcesMem τ p := by
  rw [regularCompletionMap.forcesMem_iff_le_memVal_relabel,
    (regularCompletionMap.comp f hf hd).forcesMem_iff_le_memVal_relabel, relabel_map, relabel_map,
    CompletionMap.coe_comp, Function.comp_apply]

/-- **Forcing along a dense map.** Let `g` map a family `N` of `P`-names onto a family `M` of
`Q`-names, sending each name to its image under `f`. Then `f p` forces a formula of set theory,
with its quantifiers ranging over `M` and its variables assigned the images of the names assigned
by `v` and `xs`, exactly when `p` forces it with the quantifiers ranging over `N`. -/
theorem forces_map_iff {N : Set (PName.{u, w} P)} {M : Set (PName.{u', w} Q)} {g : N → M}
    (hg : Function.Surjective g) (hgf : ∀ τ, (g τ).val = τ.val.map f)
    (φ : Language.set.BoundedFormula α n) (v : α → N) (xs : Fin n → N) :
    Forces M φ (g ∘ v) (g ∘ xs) (f p) ↔ Forces N φ v xs p := by
  -- Both sides compare with the Boolean value of `φ` in the regular completion of `Q`, over the
  -- same family of relabelled names.
  set e := regularCompletionMap.comp f hf hd
  have he (τ : N) : τ.val.relabel e = (g τ).val.relabel regularCompletionMap := by
    rw [hgf, relabel_map, CompletionMap.coe_comp]
  have hNM : relabel e '' N = relabel regularCompletionMap '' M := by
    ext x
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨_, (g ⟨τ, hτ⟩).property, (he ⟨τ, hτ⟩).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨τ, hτ⟩ := hg ⟨y, hy⟩
      exact ⟨τ, τ.property, by rw [he, hτ]⟩
  have hc (τ : N) : Set.inclusion hNM.le (Set.imageFactorization (relabel e) N τ) =
      Set.imageFactorization (relabel regularCompletionMap) M (g τ) :=
    Subtype.ext (he τ)
  have ht := BName.truth_map (OrderIso.refl _) (g := Set.inclusion hNM.le)
    (fun y ↦ ⟨⟨y, hNM.ge y.property⟩, rfl⟩) (fun _ ↦ (BName.map_id _).symm) φ
    (Set.imageFactorization (relabel e) N ∘ v)
    (Set.imageFactorization (relabel e) N ∘ xs)
  rw [OrderIso.refl_apply] at ht
  rw [regularCompletionMap.forces_iff_le_truth, e.forces_iff_le_truth, ← ht]
  simp only [Function.comp_def, hc]
  rw [CompletionMap.coe_comp, Function.comp_apply]

end DenseMap

/-- **Equivariance of forcing.** Let `g` map a family `N` of `P`-names onto a family `M` of
`Q`-names, sending each name to its image under the order isomorphism `π`. Then `π p` forces a
formula over `M` with the mapped names assigned to its variables exactly when `p` forces it over
`N`. -/
theorem forces_map_orderIso_iff (π : P ≃o Q) {N : Set (PName.{u, w} P)}
    {M : Set (PName.{u', w} Q)} {g : N → M} (hg : Function.Surjective g)
    (hgπ : ∀ τ, (g τ).val = τ.val.map π) (φ : Language.set.BoundedFormula α n) (v : α → N)
    (xs : Fin n → N) : Forces M φ (g ∘ v) (g ∘ xs) (π p) ↔ Forces N φ v xs p :=
  forces_map_iff (OrderHom.ofClass π)
    (fun _ _ ⟨s, hsp, hsp'⟩ ↦ ⟨π.symm s, π.symm_apply_le.2 hsp, π.symm_apply_le.2 hsp'⟩)
    (fun q ↦ ⟨π.symm q, (π.apply_symm_apply q).le⟩) hg hgπ φ v xs

end TauCeti.Forcing.PName
