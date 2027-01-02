/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.Colimit
public import TauCeti.RingTheory.RingHom.VCover

import Mathlib.RingTheory.DualNumber
import TauCeti.RingTheory.RingHom.VCover.IsPRadical

/-!
# Perfection and v-covers

Let `p` be a prime and `g : A →+* B` a homomorphism of rings in which `p = 0`. The homomorphism
`ColimitPerfection.map hA hB g` of colimit perfections induced by `g` is a v-cover exactly when `g`
is one. So v-covers of rings in which `p = 0` can be studied on perfect rings.

The maps `ColimitPerfection.of` from `A` and `B` to their perfections are `p`-radical. In the square
`map g ∘ of = of ∘ g` they can therefore be cancelled on both sides, by
`RingHom.IsVCover.of_comp` and `RingHom.IsVCover.of_comp_of_isPRadical`.

The corresponding equivalence is false for flat homomorphisms: the quotient map `𝔽_p[ε] →+* 𝔽_p` of
the dual numbers is not flat, but it induces an isomorphism on perfections. The last example of this
file checks this.

## Main results

* `TauCeti.ColimitPerfection.of_isVCover`: the homomorphism from a ring to its colimit perfection is
  a v-cover.
* `TauCeti.ColimitPerfection.map_isVCover_iff`: the homomorphism of colimit perfections induced by
  `g` is a v-cover exactly when `g` is.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 2.1 for v-covers, Section 3 for perfections and Section 4 for the
  v-topology on perfect schemes.
-/

public section

universe u

namespace TauCeti.ColimitPerfection

variable {p : ℕ} [hp : Fact p.Prime]

/-- The homomorphism from a ring in which `p = 0` to its colimit perfection is a v-cover. -/
theorem of_isVCover (A : Type u) [CommRing A] (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) :
    (of A p hA).IsVCover :=
  .of_isPRadical (of A p hA) p

/-- **A homomorphism of rings in which `p = 0` is a v-cover if and only if the induced homomorphism
of colimit perfections is a v-cover.** -/
@[simp]
theorem map_isVCover_iff {A B : Type u} [CommRing A] [CommRing B] {hA : (p : A) = 0}
    (hB : (p : B) = 0) {g : A →+* B} : (map hA hB g).IsVCover ↔ g.IsVCover := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc : ((map hA hB g).comp (of A p hA)).IsVCover := (of_isVCover A p hA).comp h
    rw [map_comp_of] at hc
    exact hc.of_comp
  · have hc : ((of B p hB).comp g).IsVCover := h.comp (of_isVCover B p hB)
    rw [← map_comp_of] at hc
    exact hc.of_comp_of_isPRadical (of A p hA) p

/-! ### The dual numbers -/

open DualNumber in
/-- The quotient map `𝔽_p[ε] →+* 𝔽_p` is a v-cover which is not flat, and it induces a bijection on
colimit perfections. So flatness cannot be tested on perfections, and v-covers need not be flat. -/
example (h₁ : (p : (ZMod p)[ε]) = 0) (h₂ : (p : ZMod p) = 0) :
    let g : (ZMod p)[ε] →+* ZMod p := TrivSqZeroExt.fstHom (ZMod p) (ZMod p) (ZMod p)
    Function.Bijective (map h₁ h₂ g) ∧ g.IsVCover ∧ ¬ g.Flat := by
  intro g
  have hg : Function.Bijective (map h₁ h₂ g) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_,
      map_surjective h₁ h₂ TrivSqZeroExt.fst_surjective⟩
    obtain ⟨n, x, rfl⟩ := exists_eq_mk z
    rw [map_mk, mk_eq_zero_iff] at hz
    obtain ⟨k, hk⟩ := hz
    obtain ⟨m, hm⟩ := (TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst (x := x)).2 ⟨_, hk⟩
    exact mk_eq_zero_iff.2 ⟨m, pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le hm⟩
  have hv : g.IsVCover := (map_isVCover_iff h₂).1 (.of_bijective hg)
  refine ⟨hg, hv, fun hf ↦ ?_⟩
  -- a flat v-cover is faithfully flat, hence injective, but `g ε = 0`
  have hinj := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2
    ⟨hf, hv.comap_surjective⟩).injective
  have h : g ε = g 0 := by simp [g]
  exact one_ne_zero (congrArg TrivSqZeroExt.snd (hinj h))

end TauCeti.ColimitPerfection
