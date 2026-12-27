/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-!
# Spectra of `p`-radical ring maps and maps into perfect rings

A ring map `i : K →+* L` is `p`-radical (Mathlib's `IsPRadical i p`) if some `p ^ n`-th power of
every element of `L` lies in the image of `K` and the kernel of `i` consists of `p`-nilpotent
elements. The basic example is the colimit perfection `PerfectClosure K p` of a ring `K` of
characteristic `p`.

This file records the facts about `p`-radical maps that make `Spec L → Spec K` behave like a
perfection: `i` is integral, it induces a homeomorphism of prime spectra, and when `p = 0` in `K`
every ring map from `K` to a perfect ring extends uniquely along `i`. Unlike Mathlib's
`PerfectRing.liftEquiv`, the last statement assumes no `ExpChar` instances, so it applies to the
zero ring, which is perfect but has no exponential characteristic. This is the form needed for the
ring of global sections of a perfect scheme, which is the zero ring for the empty scheme.

The converse, that integral radicial maps bijective on spectra are `p`-radical, is in
`TauCeti.RingTheory.Perfect.IsPRadical.Spectrum`.

## Main results

* `IsPRadical.of_bijective`: a bijective ring map, for instance an automorphism, is `p`-radical.
* `IsPRadical.pow_mem_of_finite`: finitely many elements of the target of a `p`-radical ring map
  have `p ^ n`-th powers in the image for a common exponent `n`.
* `IsPRadical.injective`, `IsPRadical.isDomain`: a `p`-radical map out of a reduced ring is
  injective, and a reduced target of a `p`-radical map out of a domain is a domain.
* `IsPRadical.isIntegral`: a `p`-radical ring map is integral.
* `IsPRadical.isHomeomorph_comap`: a `p`-radical ring map induces a homeomorphism of prime spectra.
* `IsPRadical.bijective_comp`: if `p = 0` in `K` and `M` is a perfect ring, then precomposition
  with a `p`-radical map `i : K →+* L` is a bijection `(L →+* M) → (K →+* M)`.
* `IsPRadical.liftEquiv`: the inverse of this bijection, the extension along `i`, as an
  equivalence `(K →+* M) ≃ (L →+* M)`.
* `IsPRadical.bijective_of_perfectRing`: a `p`-radical map from a perfect ring in which `p = 0` to a
  reduced ring is bijective.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 3.
* The Stacks Project, [Tag 0BR8](https://stacks.math.columbia.edu/tag/0BR8), for the
  homeomorphism of spectra.
-/

public section

namespace IsPRadical

/-- **A bijective ring map is `p`-radical** for every `p`: every element of the target is the image
of an element, and the kernel is zero. In particular every ring or algebra automorphism is
`p`-radical. -/
theorem of_bijective {K L : Type*} [CommSemiring K] [CommSemiring L] {i : K →+* L} (p : ℕ)
    (h : Function.Bijective i) : IsPRadical i p where
  pow_mem' x := ⟨0, (h.2 x).choose, by simp [(h.2 x).choose_spec]⟩
  ker_le' x hx := by
    rw [RingHom.mem_ker, ← map_zero i] at hx
    rw [h.1 hx]
    exact zero_mem _

section CommSemiring

variable {K L : Type*} [CommSemiring K] [CommSemiring L] (i : K →+* L) (p : ℕ) [IsPRadical i p]

/-- In a `p`-radical extension `i : K →+* L`, every finite family of elements of `L` has
`p ^ n`-th powers in the image of `K` for a common exponent `n`. -/
theorem pow_mem_of_finite {ι : Type*} [Finite ι] (z : ι → L) :
    ∃ (n : ℕ) (y : ι → K), ∀ j, i (y j) = z j ^ p ^ n := by
  cases nonempty_fintype ι
  choose n y hy using fun j ↦ IsPRadical.pow_mem i p (z j)
  refine ⟨Finset.univ.sup n, fun j ↦ y j ^ p ^ (Finset.univ.sup n - n j), fun j ↦ ?_⟩
  rw [map_pow, hy, ← pow_mul, ← pow_add,
    Nat.add_sub_cancel' (Finset.le_sup (Finset.mem_univ j))]

end CommSemiring

variable {K L M : Type*} [CommRing K] [CommRing L] [CommRing M] (i : K →+* L) (p : ℕ)
  [IsPRadical i p]

include p in
/-- A `p`-radical ring map out of a reduced ring is injective. -/
theorem injective [IsReduced K] : Function.Injective i :=
  (RingHom.injective_iff_ker_eq_bot i).2 <| le_bot_iff.1 <|
    ((IsPRadical.ker_le i p).trans pNilradical_le_nilradical).trans (nilradical_eq_zero K).le

include i p in
/-- If `i : K →+* L` is `p`-radical with `p ≠ 0`, `K` is a domain and `L` is reduced, then `L` is a
domain. In particular the perfection of a domain is a domain. -/
theorem isDomain [NeZero p] [IsDomain K] [IsReduced L] : IsDomain L := by
  have hi := IsPRadical.injective i p
  have : Nontrivial L := hi.nontrivial
  have : NoZeroDivisors L := ⟨fun {a b} hab ↦ by
    obtain ⟨n, y, hy⟩ := pow_mem_of_finite i p ![a, b]
    have ha : i (y 0) = a ^ p ^ n := hy 0
    have hb : i (y 1) = b ^ p ^ n := hy 1
    have h : y 0 * y 1 = 0 := hi (by
      rw [map_mul, map_zero, ha, hb, ← mul_pow, hab, zero_pow (pow_ne_zero n (NeZero.ne p))])
    refine (mul_eq_zero.1 h).imp (fun h ↦ ?_) fun h ↦ ?_
    · exact eq_zero_of_pow_eq_zero (ha.symm.trans (by rw [h, map_zero]))
    · exact eq_zero_of_pow_eq_zero (hb.symm.trans (by rw [h, map_zero]))⟩
  exact NoZeroDivisors.to_isDomain L

/-- **A `p`-radical ring map is integral**: every element of the target has a `p ^ n`-th power in
the image of the source. -/
theorem isIntegral [NeZero p] : i.IsIntegral := fun x ↦ by
  obtain ⟨n, y, hy⟩ := IsPRadical.pow_mem i p x
  let _ := i.toAlgebra
  exact IsIntegral.of_pow (pow_pos (Nat.pos_of_neZero p) n) (hy ▸ i.isIntegralElem_map)

/-- **A `p`-radical ring map induces a homeomorphism of prime spectra.** -/
theorem isHomeomorph_comap [NeZero p] : IsHomeomorph (PrimeSpectrum.comap i) :=
  PrimeSpectrum.isHomeomorph_comap i
    (fun x ↦ let ⟨n, y, hy⟩ := IsPRadical.pow_mem i p x
      ⟨p ^ n, pow_pos (Nat.pos_of_neZero p) n, y, hy⟩)
    ((IsPRadical.ker_le i p).trans pNilradical_le_nilradical)

/-- **Ring maps into a perfect ring extend uniquely along a `p`-radical map.** If `p = 0` in `K`
and `M` is a perfect ring, then `f ↦ f.comp i` is a bijection from `L →+* M` to `K →+* M`. The
ring `M` may be the zero ring. -/
theorem bijective_comp [hp : Fact p.Prime] (hK : (p : K) = 0) [PerfectRing M p] :
    Function.Bijective fun f : L →+* M ↦ f.comp i := by
  rcases subsingleton_or_nontrivial M with hM' | hM'
  · -- Over the zero ring, both sets of ring maps are singletons.
    refine ⟨fun f g _ ↦ RingHom.ext fun _ ↦ Subsingleton.elim _ _, fun j ↦ ?_⟩
    refine ⟨
      { toFun _ := 0
        map_one' := Subsingleton.elim _ _
        map_mul' _ _ := Subsingleton.elim _ _
        map_zero' := rfl
        map_add' _ _ := Subsingleton.elim _ _ }, RingHom.ext fun _ ↦ Subsingleton.elim _ _⟩
  -- Any ring map `K →+* M` forces `p = 0` in `M`.
  have hM (j : K →+* M) : CharP M p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast j, hK, map_zero])
  refine ⟨fun f g hfg ↦ ?_, fun j ↦ ?_⟩
  · have := hM (f.comp i)
    exact IsPRadical.injective_comp_of_perfect M i p hfg
  have := hM j
  have : Nontrivial K := j.domain_nontrivial
  have : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).2 hK
  -- `L` is nonzero: otherwise `1` lies in the kernel of `i`, so `1` would be `p`-nilpotent.
  have : Nontrivial L := by
    refine (subsingleton_or_nontrivial L).resolve_left fun _ ↦ ?_
    obtain ⟨n, hn⟩ := mem_pNilradical.1
      (IsPRadical.ker_le i p ((RingHom.mem_ker (r := 1)).2 (Subsingleton.elim _ _)))
    simp at hn
  have : CharP L p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast i, hK, map_zero])
  exact ⟨PerfectRing.lift i j p, PerfectRing.lift_comp i j p⟩

/-- **Ring maps into a perfect ring extend uniquely along a `p`-radical map**, as an equivalence:
if `p = 0` in `K` and `M` is a perfect ring, a ring map `K →+* M` extends along `i` to `L →+* M`,
with inverse `f ↦ f.comp i`. Unlike Mathlib's `PerfectRing.liftEquiv`, no `ExpChar` instance is
assumed, so `M` may be the zero ring. -/
noncomputable def liftEquiv [Fact p.Prime] (hK : (p : K) = 0) [PerfectRing M p] :
    (K →+* M) ≃ (L →+* M) :=
  (Equiv.ofBijective _ (bijective_comp i p hK)).symm

@[simp]
theorem liftEquiv_symm_apply [Fact p.Prime] (hK : (p : K) = 0) [PerfectRing M p] (f : L →+* M) :
    (liftEquiv i p hK).symm f = f.comp i :=
  (rfl)

@[simp]
theorem liftEquiv_comp [Fact p.Prime] (hK : (p : K) = 0) [PerfectRing M p] (j : K →+* M) :
    (liftEquiv i p hK j).comp i = j := by
  simpa only [liftEquiv_symm_apply] using (liftEquiv i p hK).symm_apply_apply j

@[simp]
theorem liftEquiv_comp_self [Fact p.Prime] (hK : (p : K) = 0) [PerfectRing M p] (f : L →+* M) :
    liftEquiv i p hK (f.comp i) = f := by
  simpa only [liftEquiv_symm_apply] using (liftEquiv i p hK).apply_symm_apply f

/-- A `p`-radical map from a perfect ring in which `p = 0` to a reduced ring is bijective: a perfect
ring has no proper `p`-radical extension which is reduced. -/
theorem bijective_of_perfectRing [Fact p.Prime] (hK : (p : K) = 0) [PerfectRing K p] [IsReduced L] :
    Function.Bijective i := by
  -- `i` has a retraction `j`, and `i.comp j = id` because `L` is reduced.
  obtain ⟨j, hj⟩ := (bijective_comp (M := K) i p hK).2 (RingHom.id K)
  refine ⟨Function.LeftInverse.injective (RingHom.congr_fun hj), ?_⟩
  rcases subsingleton_or_nontrivial L with _ | _
  · exact Function.surjective_to_subsingleton _
  have : CharP L p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rw [← map_natCast i, hK, map_zero])
  have h : i.comp j = RingHom.id L := injective_comp L i p <| by
    simp only [RingHom.comp_assoc, hj, RingHom.comp_id, RingHom.id_comp]
  exact Function.RightInverse.surjective (RingHom.congr_fun h)

end IsPRadical
