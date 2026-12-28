/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.ClosedFamily.Basic
import TauCeti.RepresentationTheory.Crystal.Kashiwara.ClosedFamily.Scaling

/-!
# Joseph's uniqueness theorem for closed families of crystals

Let `D` be a Cartan datum with finite index set. Joseph's theorem
(`TauCeti.KashiwaraCrystal.IsClosedFamily.existsUnique_strictIso`) says that there is at most one
closed family of crystals over `D` (`TauCeti.KashiwaraCrystal.IsClosedFamily`): if `(B_λ, b_λ)` and
`(B'_λ, b'_λ)` are closed, then for each dominant `λ` there is exactly one strict isomorphism
`B_λ ≅ B'_λ` with `b_λ ↦ b'_λ`.

## The proof

Joseph passes to the limit crystal `B(∞)` of the family. We use the similarity maps of closed
families (`TauCeti.KashiwaraCrystal.IsClosedFamily.existsUnique_isScaling`), whose construction
generalizes the uniqueness argument, with factor `1`. They give a map `S : B_λ → B'_λ` such that
`f_w b'_λ = S x` for every lowering word `w` with `f_w b_λ = x`, and a map in the other direction.
So the same words are defined on `b_λ` and on `b'_λ`
(`TauCeti.KashiwaraCrystal.IsClosedFamily.isSome_fWord_iff`), and words that agree on `b_λ` agree on
`b'_λ`.

As the elements `b_λ` and `b'_λ` generate, the isomorphism `B_λ ≅ B'_λ` is then obtained from the
lowering words
(`TauCeti.KashiwaraCrystal.IsSeminormal.existsUnique_strictIso_of_forall_fWord_eq_iff`).

## Main definitions

* `TauCeti.KashiwaraCrystal.IsClosedFamily.strictIso`: the isomorphism `B_λ ≅ B'_λ`.

## Main results

* `TauCeti.KashiwaraCrystal.IsClosedFamily.fWord_eq_fWord_iff`: in two closed families the same
  lowering words carry the distinguished elements to equal elements.
* `TauCeti.KashiwaraCrystal.IsClosedFamily.existsUnique_strictIso`: Joseph's uniqueness theorem.

## References

* A. Joseph, *Quantum groups and their primitive ideals*, Ergebnisse der Mathematik (3) 29,
  Springer, 1995, §6.4.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}

namespace IsClosedFamily

variable {B B' : D.dominantWeights → Type*} {c : ∀ lam, KashiwaraCrystal D (B lam)}
  {b : ∀ lam, B lam} {c' : ∀ lam, KashiwaraCrystal D (B' lam)} {b' : ∀ lam, B' lam}

/-! ### Joseph's uniqueness theorem -/

section Unique

variable [Finite ι] (hc : IsClosedFamily c b) (hc' : IsClosedFamily c' b')
include hc hc'

/-- The similarity map of factor `1`: some map `S : B_λ → B'_λ` carries the value of every lowering
word defined on `b_λ` to its value on `b'_λ`. -/
private theorem exists_forall_fWord_eq_some (lam : D.dominantWeights) :
    ∃ S : B lam → B' lam, ∀ (w : List ι) (x : B lam), (c lam).fWord w (b lam) = some x →
      (c' lam).fWord w (b' lam) = some (S x) := by
  have h : ∃ S : B lam → B' (1 • lam), ∀ (w : List ι) (x : B lam),
      (c lam).fWord w (b lam) = some x →
        (c' (1 • lam)).fWord w (b' (1 • lam)) = some (S x) := by
    obtain ⟨S, ⟨hS, hb⟩, -⟩ := hc.existsUnique_isScaling hc' 1 lam
    refine ⟨S, fun w x hx => ?_⟩
    have hw : w.flatMap (List.replicate 1) = w := by
      rw [funext fun i : ι => List.replicate_one (a := i), List.flatMap_singleton']
    rw [← hb, ← hS.fWord_flatMap_replicate hx, hw]
  rwa [one_nsmul] at h

/-- In two closed families, a lowering word is defined on `b_λ` exactly when it is defined on
`b'_λ`. -/
theorem isSome_fWord_iff (lam : D.dominantWeights) (w : List ι) :
    ((c lam).fWord w (b lam)).isSome ↔ ((c' lam).fWord w (b' lam)).isSome := by
  simp only [Option.isSome_iff_exists]
  constructor <;> rintro ⟨x, hx⟩
  · exact (hc.exists_forall_fWord_eq_some hc' lam).elim fun S hS => ⟨S x, hS w x hx⟩
  · exact (hc'.exists_forall_fWord_eq_some hc lam).elim fun S hS => ⟨S x, hS w x hx⟩

/-- In two closed families, two lowering words that agree on `b_λ` agree on `b'_λ`. -/
private theorem fWord_eq_fWord {lam : D.dominantWeights} {v w : List ι}
    (h : (c lam).fWord v (b lam) = (c lam).fWord w (b lam)) :
    (c' lam).fWord v (b' lam) = (c' lam).fWord w (b' lam) := by
  cases hx : (c lam).fWord w (b lam) with
  | none =>
    have hv := hc.isSome_fWord_iff hc' lam v
    have hw := hc.isSome_fWord_iff hc' lam w
    simp_all
  | some x =>
    obtain ⟨S, hS⟩ := hc.exists_forall_fWord_eq_some hc' lam
    rw [hS w x hx, hS v x (h.trans hx)]

/-- In two closed families, two lowering words agree on `b_λ` exactly when they agree on `b'_λ`. -/
theorem fWord_eq_fWord_iff (lam : D.dominantWeights) (v w : List ι) :
    (c lam).fWord v (b lam) = (c lam).fWord w (b lam) ↔
      (c' lam).fWord v (b' lam) = (c' lam).fWord w (b' lam) :=
  ⟨hc.fWord_eq_fWord hc', hc'.fWord_eq_fWord hc⟩

/-- **Joseph's uniqueness theorem**: two closed families of crystals `(B_λ, b_λ)` and
`(B'_λ, b'_λ)` are isomorphic. For every dominant `λ` there is exactly one strict isomorphism
`B_λ ≅ B'_λ` carrying `b_λ` to `b'_λ`. -/
theorem existsUnique_strictIso (lam : D.dominantWeights) :
    ∃! ψ : StrictIso (c lam) (c' lam), ψ (b lam) = b' lam :=
  (hc.isSeminormal lam).existsUnique_strictIso_of_forall_fWord_eq_iff (hc'.isSeminormal lam)
    (hc.exists_fWord_eq_some lam) (hc'.exists_fWord_eq_some lam)
    (by rw [hc.wt_apply, hc'.wt_apply]) (hc.fWord_eq_fWord_iff hc' lam)

/-- The strict isomorphism of **Joseph's uniqueness theorem** between the members of weight `λ` of
two closed families. -/
noncomputable def strictIso (lam : D.dominantWeights) : StrictIso (c lam) (c' lam) :=
  (hc.existsUnique_strictIso hc' lam).choose

@[simp]
theorem strictIso_apply (lam : D.dominantWeights) : hc.strictIso hc' lam (b lam) = b' lam :=
  (hc.existsUnique_strictIso hc' lam).choose_spec.1

/-- The isomorphism between two closed families is determined by the distinguished elements. -/
theorem eq_strictIso {lam : D.dominantWeights} {ψ : StrictIso (c lam) (c' lam)}
    (hψ : ψ (b lam) = b' lam) : ψ = hc.strictIso hc' lam :=
  (hc.existsUnique_strictIso hc' lam).choose_spec.2 ψ hψ

end Unique

end IsClosedFamily

end KashiwaraCrystal

end TauCeti
