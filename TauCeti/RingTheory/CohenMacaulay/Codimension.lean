/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CohenMacaulay.Ring
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.RingTheory.CohenMacaulay.Catenary
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# The codimension formula in Cohen–Macaulay rings

For an ideal `I` of a ring `R` and a prime `p ⊇ I`, the closed subset `V(I)` of `Spec R` has local
codimension `ht p - ht (p / I)` at `p`: the height of `p` in `Spec R` minus its height in
`Spec (R ⧸ I)`. In every ring this is at least the height of `I`
(`Ideal.height_add_height_map_quotientMk_le`), with equality at the minimal primes of `I` of least
height. In a Cohen–Macaulay ring equality also holds at some maximal ideal, so the infimum of the
local codimensions of `V(I)` over its closed points is the height of `I`. This is what computes
codimensions on a formal spectrum `Spf A`, whose points are the open primes of `A`: they include
all maximal ideals, but in general no minimal prime of `I`. Indeed, a prime `q ⊇ I` of height
`ht I` lies in a maximal ideal `m`, and in the Cohen–Macaulay local ring `R_m` heights add:
`ht q + ht (m / q) = ht m` (`Module.IsCohenMacaulay.height_add_height_map_quotientMk`). Since
`ht (m / q) ≤ ht (m / I)`, the local codimension of `V(I)` at `m` is at most `ht I`.

If moreover every maximal ideal of `R` has the same height `d`, then
`ht I + dim (R ⧸ I) = d` for every proper ideal `I`: the codimension of `V(I)` is `d - dim V(I)`.
For a Noetherian local ring that is Cohen–Macaulay over itself this says that
`ht I + dim (R ⧸ I) = dim R`, extending the dimension formula for primes
(`Module.IsCohenMacaulay.height_add_ringKrullDim_quotient`, Stacks, Lemma 10.103.10 (0AAF)) to all
proper ideals. These are the algebraic forms of the codimension formula for closed formal
subschemes of Cohen–Macaulay formal schemes, whose local rings are computed by localizations of the
coordinate rings of their affine charts.

The Cohen–Macaulay hypothesis is needed. In the local ring at the origin of the union of a plane and
a line meeting it transversally, `k[x, y, z]_{(x, y, z)} ⧸ (x z, y z)`, the ideal `(x, y)` of the
line is a minimal prime, of height `0`, while the line has dimension `1` and the ring has
dimension `2`.

## Main results

* `Ideal.height_comap_sub_height_le_of_surjective`: for a surjection from a Cohen–Macaulay
  ring, the height difference decreases weakly along inclusions of primes of the quotient.
* `Ideal.exists_isMaximal_height_add_height_map_quotientMk_eq`: in a Cohen–Macaulay ring, a proper
  ideal `I` lies in a maximal ideal `m` with `ht I + ht (m / I) = ht m`.
* `Ideal.iInf_isMaximal_height_sub_height_map_quotientMk`: in a Cohen–Macaulay ring, the infimum
  over the maximal ideals `m ⊇ I` of `ht m - ht (m / I)` is `ht I`.
* `Ideal.height_add_ringKrullDim_quotient_eq_of_forall_isMaximal`: in a Cohen–Macaulay ring whose
  maximal ideals all have height `d`, `ht I + dim (R ⧸ I) = d` for every proper ideal `I`.
* `Module.IsCohenMacaulay.height_add_ringKrullDim_quotient_of_ne_top`: in a Noetherian local ring
  that is Cohen–Macaulay over itself, `ht I + dim (R ⧸ I) = dim R` for every proper ideal `I`.

## References

* [Stacks Project, Lemma 10.103.10](https://stacks.math.columbia.edu/tag/0AAF)
* H. Matsumura, *Commutative Ring Theory*, Theorem 17.4 (i).
* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  Appendix B.1.
-/

public section

universe u

namespace Ideal

open TauCeti

variable {R : Type u} [CommRing R]

/-- For a surjection from a Cohen–Macaulay ring, the height difference between a prime's
preimage and the prime itself cannot increase under specialization. The quotient ring need
not be equidimensional. -/
theorem height_comap_sub_height_le_of_surjective [Ring.IsCohenMacaulay R]
    {S : Type*} [CommRing S] {f : R →+* S} (hf : Function.Surjective f)
    {p q : Ideal S} [p.IsPrime] [q.IsPrime] (hpq : p ≤ q) :
    (q.comap f).height - q.height ≤ (p.comap f).height - p.height := by
  -- The interval between the two primes has the same dimension in either spectrum.
  let e := RingEquiv.ofBijective (quotientMap p f le_rfl)
    ⟨quotientMap_injective, quotientMap_surjective hf⟩
  have he : (e : R ⧸ p.comap f →+* S ⧸ p).comp (Quotient.mk _) =
      (Quotient.mk p).comp f := quotientMap_comp_mk le_rfl
  have hinterval : ((q.comap f).map (Quotient.mk (p.comap f))).height =
      (q.map (Quotient.mk p)).height := by
    rw [← e.height_map, map_map, he, ← map_map, map_comap_of_surjective _ hf]
  -- Heights add upstairs, whereas downstairs concatenation gives an inequality.
  have h := (Ring.IsCohenMacaulay.isCohenMacaulay_localization (q.comap f))
    |>.height_add_height_map_quotientMk (comap_mono (f := f) hpq)
  rw [hinterval] at h
  refine tsub_le_iff_right.mpr ?_
  calc
    (q.comap f).height = _ := h.symm
    _ ≤ ((p.comap f).height - p.height + p.height) + (q.map (Quotient.mk p)).height :=
      add_le_add_left le_tsub_add _
    _ ≤ _ := by rw [add_assoc]; exact add_le_add_right (height_add_height_map_quotientMk_le hpq) _

/-- **The codimension of `V(I)` is attained at a closed point.** In a Cohen–Macaulay ring, a proper
ideal `I` lies in a maximal ideal `m` at which `ht I + ht (m / I) = ht m`, where `m / I` is the
image of `m` in `R ⧸ I`: the local codimension `ht m - ht (m / I)` of `V(I)` at `m` is `ht I`. -/
theorem exists_isMaximal_height_add_height_map_quotientMk_eq [Ring.IsCohenMacaulay R] {I : Ideal R}
    (hI : I ≠ ⊤) :
    ∃ m : Ideal R, m.IsMaximal ∧ I ≤ m ∧ I.height + (m.map (Quotient.mk I)).height = m.height := by
  -- A prime `q ⊇ I` of height `ht I`, and a maximal ideal `m ⊇ q`.
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (height_ne_top hI)
  obtain ⟨q, hq, hIq, hqn⟩ := exists_isPrime_height_eq hn.symm
  obtain ⟨m, hm, hqm⟩ := exists_le_maximal q hq.ne_top
  refine ⟨m, hm, hIq.trans hqm, (height_add_height_map_quotientMk_le (hIq.trans hqm)).antisymm ?_⟩
  calc m.height = q.height + (m.map (Quotient.mk q)).height :=
        ((Ring.IsCohenMacaulay.isCohenMacaulay_localization m).height_add_height_map_quotientMk
          hqm).symm
    _ ≤ I.height + (m.map (Quotient.mk I)).height := by
        rw [hqn, ← hn]
        gcongr
        exact height_map_quotientMk_le_height_map_quotientMk hIq hqm

/-- **The codimension of `V(I)` in a Cohen–Macaulay ring is computed at closed points.** The
infimum over the maximal ideals `m ⊇ I` of the local codimension `ht m - ht (m / I)` of `V(I)` at
`m` is `ht I`, where `m / I` is the image of `m` in `R ⧸ I`. Both sides are `⊤` when `I = ⊤`. -/
theorem iInf_isMaximal_height_sub_height_map_quotientMk [Ring.IsCohenMacaulay R] (I : Ideal R) :
    ⨅ (m : Ideal R) (_ : m.IsMaximal) (_ : I ≤ m), (m.height - (m.map (Quotient.mk I)).height) =
      I.height := by
  rcases eq_or_ne I ⊤ with rfl | hI
  · simp only [height_top, iInf_eq_top]
    exact fun m hm hle ↦ absurd (top_le_iff.mp hle) hm.ne_top
  -- The local codimensions are finite differences, since primes of `R ⧸ I` have finite height.
  have hfin (m : Ideal R) [m.IsPrime] (hIm : I ≤ m) : (m.map (Quotient.mk I)).height ≠ ⊤ :=
    have := isPrime_map_quotientMk_of_isPrime hIm
    height_ne_top_of_isPrime
  refine le_antisymm ?_ (le_iInf₂ fun m _ ↦ le_iInf fun hIm ↦
    ENat.le_sub_of_add_le_right (hfin m hIm) (height_add_height_map_quotientMk_le hIm))
  obtain ⟨m, hm, hIm, h⟩ := exists_isMaximal_height_add_height_map_quotientMk_eq hI
  refine (iInf₂_le m hm).trans ((iInf_le _ hIm).trans_eq ?_)
  rw [← h, (ENat.addLECancellable_of_ne_top (hfin m hIm)).add_tsub_cancel_right]

/-- **The codimension formula in an equidimensional Cohen–Macaulay ring.** If `R` is a
Cohen–Macaulay ring all of whose maximal ideals have height `d`, then `ht I + dim (R ⧸ I) = d` for
every proper ideal `I`: the codimension of `V(I)` in `Spec R` is `d - dim V(I)`. -/
theorem height_add_ringKrullDim_quotient_eq_of_forall_isMaximal [Ring.IsCohenMacaulay R] {d : ℕ∞}
    (hd : ∀ m : Ideal R, m.IsMaximal → m.height = d) {I : Ideal R} (hI : I ≠ ⊤) :
    I.height + ringKrullDim (R ⧸ I) = d := by
  refine le_antisymm ((height_add_ringKrullDim_quotient_le I).trans
    ((ringKrullDim_le_iff_isMaximal_height_le _).mpr fun m hm ↦ by exact_mod_cast (hd m hm).le)) ?_
  obtain ⟨m, hm, hIm, h⟩ := exists_isMaximal_height_add_height_map_quotientMk_eq hI
  have := isPrime_map_quotientMk_of_isPrime hIm
  rw [← hd m hm, ← h, WithBot.coe_add]
  gcongr
  exact height_le_ringKrullDim_of_isPrime

end Ideal

namespace Module.IsCohenMacaulay

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- **The dimension formula in a Cohen–Macaulay local ring, for proper ideals.** For a Noetherian
local ring `R` that is Cohen–Macaulay over itself and a proper ideal `I`,
`ht I + dim (R ⧸ I) = dim R`. The case of a prime `I` is
`Module.IsCohenMacaulay.height_add_ringKrullDim_quotient`. -/
theorem height_add_ringKrullDim_quotient_of_ne_top (h : IsCohenMacaulay R R) {I : Ideal R}
    (hI : I ≠ ⊤) : I.height + ringKrullDim (R ⧸ I) = ringKrullDim R := by
  have := TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr h
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)]
  exact I.height_add_ringKrullDim_quotient_eq_of_forall_isMaximal
    (fun m hm ↦ by rw [IsLocalRing.eq_maximalIdeal hm]) hI

end Module.IsCohenMacaulay
