/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.RingTheory.DeltaRing.Completion
public import TauCeti.RingTheory.Ideal.Quotient.Frobenius
import Mathlib.RingTheory.Flat.Localization
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.RingTheory.RingHom.Flat
import TauCeti.RingTheory.RingHom.Quotient

/-!
# Flatness of the Frobenius lift modulo an ideal

Let `A` be a `δ`-ring whose Frobenius lift `φ` is flat, such as a free `δ`-ring
(`TauCeti.FreeDeltaRing.faithfullyFlat_frobenius`) or a localization of one
(`TauCeti.DeltaRing.flat_frobenius_of_isLocalization`), and let `I` be an ideal containing `p`. Then
`φ` induces a faithfully flat map `A ⧸ I → A ⧸ φ(I) A`, which sends the class of `x` to that of
`x ^ p`. For `I = (p, d)` this is the map `A ⧸ (p, d) → A ⧸ (p, d ^ p)`, `x ↦ x ^ p`.

If `I` is finitely generated, the same holds for the `I`-adic completion `Â`, because `A ⧸ I` and
`A ⧸ φ(I) A` do not change under completion. This does not assert that the Frobenius lift of `Â`
itself is flat.

## Main results

* `TauCeti.DeltaRing.flat_frobenius_of_isLocalization`: flatness of `φ` passes to localizations.
* `TauCeti.DeltaRing.quotientMap_frobenius_eq_frobeniusQuot`: the map induced by `φ` is
  `Ideal.frobeniusQuot`.
* `TauCeti.DeltaRing.faithfullyFlat_quotientMap_frobenius`: `A ⧸ I → A ⧸ φ(I) A` is faithfully flat.
* `TauCeti.DeltaRing.faithfullyFlat_quotientMap_frobenius_adicCompletion`: the same for `Â`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 3.4.
-/

public section

universe u

namespace TauCeti.DeltaRing

variable {p : ℕ} [hp : Fact p.Prime]

section Localization

variable {A B : Type*} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B] [Algebra A B]

/-- If the Frobenius lift of a `δ`-ring `A` is flat, then so is the Frobenius lift of a localization
of `A`, for a compatible `δ`-structure. -/
theorem flat_frobenius_of_isLocalization (S : Submonoid A) [IsLocalization S B]
    (hi : IsDeltaMap p (algebraMap A B)) (h : (frobenius p A).Flat) : (frobenius p B).Flat := by
  rw [← RingHom.flat_comp_algebraMap_iff_of_isLocalization S, ← hi.comp_frobenius]
  exact h.comp (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B S))

end Localization

variable {A : Type u} [CommRing A] [DeltaRing p A] {I J : Ideal A}

/-- If `p ∈ J` and the Frobenius lift maps `I` into `J`, then so does `x ↦ x ^ p`. -/
theorem pow_mem_of_le_comap_frobenius (hp : (p : A) ∈ J) (h : I ≤ J.comap (frobenius p A)) {x : A}
    (hx : x ∈ I) : x ^ p ∈ J := by
  have h1 : frobenius p A x ∈ J := h hx
  rw [frobenius_apply] at h1
  exact (J.add_mem_iff_left (J.mul_mem_right _ hp)).mp h1

/-- Modulo an ideal containing `p`, the Frobenius lift is the Frobenius map `Ideal.frobeniusQuot`,
which is `x ↦ x ^ p`. -/
theorem quotientMap_frobenius_eq_frobeniusQuot (hp : (p : A) ∈ J)
    (h : I ≤ J.comap (frobenius p A)) :
    Ideal.quotientMap J (frobenius p A) h =
      Ideal.frobeniusQuot I J p hp fun _ ↦ pow_mem_of_le_comap_frobenius hp h :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.quotientMap_mk, Ideal.frobeniusQuot_mk,
      Ideal.Quotient.eq, frobenius_sub_pow]
    exact J.mul_mem_right _ hp

/-- For `I = (p, d)`, the ideal `φ(I) A` is `(p, d ^ p)`. -/
theorem map_frobenius_span_natCast_pair (d : A) :
    (Ideal.span {(p : A), d}).map (frobenius p A) = Ideal.span {(p : A), d ^ p} := by
  rw [Ideal.map_span, Set.image_pair, map_natCast, frobenius_apply, Ideal.span_pair_add_left_mul]

/-- The Frobenius lift maps `(p, d)` into `(p, d ^ p)`, so it induces a map
`A ⧸ (p, d) → A ⧸ (p, d ^ p)`, which is `x ↦ x ^ p` by
`quotientMap_frobenius_eq_frobeniusQuot`. -/
theorem span_natCast_pair_le_comap_frobenius (d : A) :
    Ideal.span {(p : A), d} ≤ (Ideal.span {(p : A), d ^ p}).comap (frobenius p A) :=
  Ideal.map_le_iff_le_comap.mp (map_frobenius_span_natCast_pair d).le

/-- **The Frobenius lift is faithfully flat modulo an ideal containing `p`.** Let `A` be a `δ`-ring
with flat Frobenius lift `φ`, let `I` be an ideal containing `p`, and let `J = φ(I) A`. The map
`A ⧸ I → A ⧸ J` induced by `φ` is faithfully flat. By `quotientMap_frobenius_eq_frobeniusQuot` it is
`Ideal.frobeniusQuot`, that is, `x ↦ x ^ p`. -/
theorem faithfullyFlat_quotientMap_frobenius (hφ : (frobenius p A).Flat) (hp : (p : A) ∈ I)
    (hJ : J = I.map (frobenius p A)) (h : I ≤ J.comap (frobenius p A)) :
    (Ideal.quotientMap J (frobenius p A) h).FaithfullyFlat := by
  refine RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
    ⟨RingHom.Flat.isStableUnderBaseChange.quotientMap_of_eq_map _ hJ h hφ, fun P ↦ ?_⟩
  -- A prime `Q ⊇ I` of `A` contains `J` and is its own preimage under `φ`, as `p ∈ Q`.
  let Q := P.asIdeal.comap (Ideal.Quotient.mk I)
  have hIQ : I ≤ Q := fun x hx ↦ by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact zero_mem _
  have hQ (x : A) : frobenius p A x ∈ Q ↔ x ∈ Q :=
    frobenius_mem_iff_of_natCast_mem (P.isPrime.comap _).isRadical (hIQ hp)
  have hJQ : J ≤ Q := hJ ▸ Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (hQ x).mpr (hIQ hx)
  have : (Q.map (Ideal.Quotient.mk J)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  refine ⟨⟨Q.map (Ideal.Quotient.mk J), this⟩, PrimeSpectrum.ext (Ideal.ext fun x ↦ ?_)⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Ideal.quotientMap_mk,
    Ideal.mem_quotient_iff_mem hJQ, hQ, Ideal.mem_comap]

/-- **The Frobenius lift of a completion is faithfully flat modulo the ideal of completion.** Let
`A` be a `δ`-ring with flat Frobenius lift `φ`, let `I` be a finitely generated ideal containing
`p`, and let `Â` be the `I`-adic completion with its `δ`-structure. The map `Â ⧸ I Â → Â ⧸ φ(I) Â`
induced by the Frobenius lift of `Â` is faithfully flat. -/
theorem faithfullyFlat_quotientMap_frobenius_adicCompletion (hφ : (frobenius p A).Flat) (hI : I.FG)
    (hp : (p : A) ∈ I) {K L : Ideal (AdicCompletion I A)}
    (hK : K = I.map (algebraMap A (AdicCompletion I A)))
    (hL : L = (I.map (frobenius p A)).map (algebraMap A (AdicCompletion I A))) :
    letI := adicCompletion hp
    ∀ h : K ≤ L.comap (frobenius p (AdicCompletion I A)),
      (Ideal.quotientMap L (frobenius p (AdicCompletion I A)) h).FaithfullyFlat := by
  let := adicCompletion hp
  intro h
  subst hK hL
  have hi : IsDeltaMap p (algebraMap A (AdicCompletion I A)) :=
    ⟨fun a ↦ (delta_adicCompletion_algebraMap hp a).symm⟩
  -- `φ(I) A` contains `p` and `x ^ p` for `x ∈ I`, hence a power of `I`.
  have hpJ : (p : A) ∈ I.map (frobenius p A) := by
    simpa using Ideal.mem_map_of_mem (frobenius p A) hp
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := I.map (frobenius p A))
    (fun x hx ↦ (frobenius_mem_iff_of_natCast_mem (Ideal.radical_isRadical _)
      (Ideal.le_radical hpJ)).mp (Ideal.le_radical (Ideal.mem_map_of_mem _ hx))) hI
  have hbI := AdicCompletion.quotientMap_algebraMap_bijective_one hI
  have hbJ := AdicCompletion.quotientMap_algebraMap_bijective_of_pow_le hI hn
  -- The two reductions of `A` and `Â` form a commutative square with bijective horizontal maps.
  have hsq : (Ideal.quotientMap _ (frobenius p (AdicCompletion I A)) h).comp
      (Ideal.quotientMap (I.map (algebraMap A (AdicCompletion I A))) (algebraMap A _)
        Ideal.le_comap_map) =
      (Ideal.quotientMap ((I.map (frobenius p A)).map (algebraMap A (AdicCompletion I A)))
        (algebraMap A _) Ideal.le_comap_map).comp
        (Ideal.quotientMap (I.map (frobenius p A)) (frobenius p A) Ideal.le_comap_map) :=
    Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ by
      simp only [RingHom.comp_apply, Ideal.quotientMap_mk, hi.map_frobenius]
  let e := RingEquiv.ofBijective _ hbI
  have hq : Ideal.quotientMap _ (frobenius p (AdicCompletion I A)) h =
      ((Ideal.quotientMap _ (algebraMap A _) Ideal.le_comap_map).comp
        (Ideal.quotientMap (I.map (frobenius p A)) (frobenius p A) Ideal.le_comap_map)).comp
        e.symm.toRingHom := by
    rw [← hsq]
    exact RingHom.ext fun x ↦ congrArg (Ideal.quotientMap _ _ h) (e.apply_symm_apply x).symm
  rw [hq]
  exact (RingHom.FaithfullyFlat.of_bijective (f := e.symm.toRingHom) e.symm.bijective).comp <|
    (faithfullyFlat_quotientMap_frobenius hφ hp rfl _).comp (.of_bijective hbJ)

end TauCeti.DeltaRing
