/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsPerfectClosure
public import TauCeti.RingTheory.RingHom.VCover

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import TauCeti.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.Perfect.IsPRadical.Basic
import TauCeti.RingTheory.Valuation.Amalgamation
import TauCeti.RingTheory.Valuation.Extension

/-!
# `p`-radical ring maps and v-covers

A `p`-radical ring map `i : A →+* A'` (Mathlib's `IsPRadical i p`), with `p ≠ 0`, is integral and
induces a homeomorphism on prime spectra, hence it is a v-cover. Moreover, v-covers of `A'` can be
detected on `A`: a ring map `g : A' →+* B` is a v-cover as soon as `g ∘ i` is one, for instance when
`A'` is the perfection of a ring `A` in which `p = 0`.

For the second statement, let `φ : A' →+* V` be a homomorphism to a valuation domain, and lift its
restriction to `A` along `g ∘ i`, to `ψ : B →+* W` with an extension `V → W`. If `p` is prime and
`p = 0` in `A'`, the two homomorphisms `A' →+* W` obtained from `φ` and from `ψ ∘ g` are equal,
because `x ↦ x ^ p` is injective on `W`. In general they agree only on `p ^ n`-th powers: the
inclusion `𝔽₂ →+* 𝔽₄` is `3`-radical, and the Frobenius of `𝔽₄` is the identity on `𝔽₂`. This is
enough for `V` and `W` to induce the same divisibility relation on `A'`, and so the two
homomorphisms become equal after a further extension of valuation domains
(`RingHom.exists_comp_eq_comp_of_forall_dvd_iff`). No assumption on the characteristic is needed.

## Main results

* `RingHom.IsVCover.of_isPRadical`: a `p`-radical ring map is a v-cover.
* `RingHom.IsVCover.of_comp_of_isPRadical`: if `i` is `p`-radical and `g ∘ i` is a v-cover, then `g`
  is a v-cover.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 2.1 for v-covers.
-/

public section

universe u

namespace RingHom.IsVCover

variable {A A' B : Type u} [CommRing A] [CommRing A'] [CommRing B]

/-- A `p`-radical ring map with `p ≠ 0` is a v-cover. It need not be flat: the quotient map
`k[ε] →+* k` of the dual numbers over a field `k` is `p`-radical for every prime `p`. -/
theorem of_isPRadical (i : A →+* A') (p : ℕ) [NeZero p] [IsPRadical i p] : i.IsVCover :=
  of_isIntegral_of_comap_surjective (IsPRadical.isIntegral i p)
    (IsPRadical.isHomeomorph_comap i p).surjective

/-- If `i : A →+* A'` is `p`-radical with `p ≠ 0` and `g ∘ i` is a v-cover, then `g` is a v-cover.
On spectra: if `Spec B → Spec A' → Spec A` is a v-cover and the second map is `p`-radical, then the
first map is a v-cover. The second map is then a v-cover too, for any `i`, by
`RingHom.IsVCover.of_comp`. -/
theorem of_comp_of_isPRadical (i : A →+* A') (p : ℕ) [NeZero p] [IsPRadical i p] {g : A' →+* B}
    (h : (g.comp i).IsVCover) : g.IsVCover := by
  rw [isVCover_iff] at h ⊢
  intro V _ _ _ φ
  obtain ⟨W, _, _, _, e, ψ, he, _, hψ⟩ := h V (φ.comp i)
  -- `e ∘ φ` and `ψ ∘ g` agree on `p ^ n`-th powers, so `φ` and `ψ ∘ g` define the same divisibility
  have hdvd (x y : A') : φ x ∣ φ y ↔ ψ.comp g x ∣ ψ.comp g y := by
    obtain ⟨n, z, hz⟩ := IsPRadical.pow_mem_of_finite i p ![x, y]
    have hn : p ^ n ≠ 0 := pow_ne_zero n (NeZero.ne p)
    have key (l) : e (φ (![x, y] l)) ^ p ^ n = ψ (g (![x, y] l)) ^ p ^ n := by
      simpa [← map_pow, ← hz l] using (RingHom.congr_fun hψ (z l)).symm
    have he' : φ x ∣ φ y ↔ e (φ x) ∣ e (φ y) := by
      algebraize [e]
      have : Module.FaithfullyFlat V W := FaithfullyFlat.of_injective_of_isLocalHom he
      exact TauCeti.algebraMap_dvd_algebraMap_iff_of_faithfullyFlat.symm
    rw [he', ← IsIntegrallyClosed.pow_dvd_pow_iff hn, comp_apply, comp_apply,
      ← IsIntegrallyClosed.pow_dvd_pow_iff hn (a := ψ (g x))]
    exact iff_of_eq (congrArg₂ (· ∣ ·) (key 0) (key 1))
  obtain ⟨U, _, _, _, j, k, hj, hj', -, -, hjk⟩ := exists_comp_eq_comp_of_forall_dvd_iff hdvd
  exact ⟨U, ‹_›, ‹_›, ‹_›, j, k.comp ψ, hj, hj', by rw [comp_assoc, hjk]⟩

end RingHom.IsVCover
