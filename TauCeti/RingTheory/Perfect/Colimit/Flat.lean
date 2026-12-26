/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.Perfect.Colimit
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.ZMod
import TauCeti.RingTheory.Flat.Colimit
import TauCeti.RingTheory.Flat.TrivSqZeroExt

/-!
# The colimit perfection of a flat ring map

Let `p` be a prime and `g : A →+* B` a flat homomorphism of rings in which `p = 0`. Then the map
of colimit perfections `TauCeti.ColimitPerfection.map hA hB g` is flat. It is the direct limit of
copies of `g` along the `p`-th power maps of `A` and `B`, and a direct limit of flat ring maps is
flat (`RingHom.Flat.directLimit_map`). Nothing is assumed about the `p`-th power maps, which are not
flat in general.

When `A` is perfect, the colimit perfection of `A` is `A` itself, and the statement says that the
perfection of a flat `A`-algebra is flat over `A`. In characteristic `p` that is
`RingHom.Flat.perfectClosureOf_comp`, stated with Mathlib's `PerfectClosure`. If `A` is not perfect,
the map from `A` to its perfection need not be flat; `RingHom.Flat.of_isPerfectClosure` shows that
it is when the Frobenius of `A` is flat. In the present theorem both rings are replaced by their
perfections, and there is no condition on `A`.

The converse fails: the projection `𝔽_p[ε]/(ε²) → 𝔽_p` is not flat, but it induces an isomorphism
of colimit perfections.

## Main results

* `TauCeti.ColimitPerfection.map_flat`: the map of colimit perfections induced by a flat ring map
  is flat.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 3.4 (xii).
-/

public section

namespace TauCeti.ColimitPerfection

variable {p : ℕ} [Fact p.Prime]

/-- **The colimit perfection of a flat ring map is flat** (Bhatt–Scholze 2017, Lemma 3.4 (xii)). -/
theorem map_flat {A B : Type*} [CommRing A] [CommRing B] (hA : (p : A) = 0) (hB : (p : B) = 0)
    {g : A →+* B} (hg : g.Flat) : (map hA hB g).Flat := by
  rw [map_eq_iterateColimit_map]
  exact RingHom.IterateColimit.map_flat _ hg

/-! ### Checks -/

/-- Flatness of the colimit perfection of `g` does not imply flatness of `g`: the projection
`𝔽_p[ε]/(ε²) → 𝔽_p` is not flat, and it induces an isomorphism of colimit perfections. -/
example :
    let g : DualNumber (ZMod p) →+* ZMod p := TrivSqZeroExt.fstHom (ZMod p) (ZMod p) (ZMod p)
    ¬ g.Flat ∧ Function.Bijective (map (show (p : DualNumber (ZMod p)) = 0 by
      rw [← map_natCast (algebraMap (ZMod p) _), CharP.cast_eq_zero, map_zero])
      (CharP.cast_eq_zero (ZMod p) p) g) := by
  refine ⟨not_flat_fstHom _ _, (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_,
    map_surjective _ _ TrivSqZeroExt.fst_surjective⟩
  obtain ⟨n, x, rfl⟩ := exists_eq_mk z
  rw [map_mk, mk_eq_zero_iff] at hz
  obtain ⟨k, hk⟩ := hz
  -- The element `x` lies in the kernel of the projection, so `x ^ 2 = 0`, hence `x ^ p = 0`.
  have hx : x = .inr x.snd := TrivSqZeroExt.ext (eq_zero_of_pow_eq_zero hk) rfl
  have hx2 : x ^ 2 = 0 := by rw [hx, sq, TrivSqZeroExt.inr_mul_inr]
  exact mk_eq_zero_iff.2 ⟨1, pow_eq_zero_of_le (by simpa using (Fact.out : p.Prime).two_le) hx2⟩

end TauCeti.ColimitPerfection
