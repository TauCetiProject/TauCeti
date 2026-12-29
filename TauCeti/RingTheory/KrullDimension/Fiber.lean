/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.RingTheory.Ideal.GoingDown
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Localization
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.LocalRing.Quotient
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Basic

/-!
# Krull dimension and the fibres of a ring homomorphism

Let `S` be an algebra over a ring `R`, which need not be Noetherian. For a prime `P` of `S` lying
over a prime `p` of `R` with `S_P` Noetherian, the height of `P` is at most the height of `p` plus
the Krull dimension of the fibre `p.Fiber S = κ(p) ⊗[R] S`. Consequently, when `S` is Noetherian,
the Krull dimension of `S` is at most the Krull dimension of `R` plus any common bound on the Krull
dimensions of the fibres.

This is the algebraic input for the fibrewise dimension inequality of morphisms of schemes: the
Krull dimension of a locally Noetherian scheme is at most the dimension of the target plus the
maximal dimension of a fibre, so relative dimension bounds add up under composition.

The key input is the bound `ht P ≤ ht p + ht (P ⧸ pS)`, Mathlib's
`Ideal.height_le_height_add_of_liesOver` when both `R` and `S` are Noetherian. Its proof there
spans a `p`-primary ideal of `R_p` by `ht p` elements, which needs `R` Noetherian. Here it is
proved for any `R` and any `P` with `S_P` Noetherian, by localizing at `P` and reducing to the case
of Noetherian `S`. That case starts from `P` minimal over `pS`, where the bound reads `ht P ≤ ht p`,
by induction on `ht P`: choose a minimal prime `Q ≤ P` with `ht (P ⧸ Q) = ht P` and some `a ∈ p`
outside `Q`, and pass to `R ⧸ (Q ∩ R + (a)) → (S ⧸ Q) ⧸ (a)`. Krull's principal ideal theorem in
the domain `S ⧸ Q` lowers `ht P` by exactly one, while `ht p` drops by at least one because
`Q ∩ R + (a)` lies in no minimal prime of `R`. In general, `P` is minimal over `pS` plus
`ht (P ⧸ pS)` further elements, following Mathlib's `Ideal.height_le_height_add_of_liesOver`.
Under going down the reverse inequality `ht p + ht (P ⧸ pS) ≤ ht P` holds without any Noetherian
assumption, combining `Ideal.height_under_le_height_of_hasGoingDown` with
`Ideal.height_add_height_map_quotientMk_le`.

For a prime `P` lying over `p`, localizing `S ⧸ pS` at `P ⧸ pS` gives `S_P ⧸ p S_P`, which
Mathlib's `Ideal.Fiber.localizationAlgEquivQuotient` identifies with a local ring of the fibre
`p.Fiber S`, bounding both `dim (S_P ⧸ p S_P)` and `ht (P ⧸ pS)` by `dim (p.Fiber S)`.

## Main results

* `Ideal.ringKrullDim_localization_quotient_map_le_ringKrullDim_fiber`: for a prime `q` over `p`,
  the closed fibre of `S_q` has Krull dimension at most that of the fibre over `p`.
* `Ideal.height_map_quotientMk_le_ringKrullDim_fiber`: the height of the image in `S ⧸ pS` of an
  ideal `P` lying over `p` is at most the Krull dimension of the fibre over `p`.
* `Ideal.ringKrullDim_fiber_tensorProduct`: the fibre of a base change `R' ⊗[R] S` over `P` has the
  Krull dimension of the fibre of `S` over `P ∩ R` whenever the latter is of finite type over the
  residue field of `P ∩ R`.
* `Ideal.ringKrullDim_fiber_le_ringKrullDim_fiber_under_of_ker_algebraMap_le_radical_map`: for a
  quotient `S` of an algebra `A` over an `R`-algebra `T` and a prime `p` of `T` such that the kernel
  of `A → S` lies in the radical of the extension of `p`, the fibre of `A` over `p` has dimension at
  most that of the fibre of `S` over `p ∩ R`.
* `Ideal.height_le_height_add_height_map_quotientMk`: when `S_P` is Noetherian, the height of a
  prime `P` lying over `p` is at most the height of `p` plus that of the image of `P` in `S ⧸ pS`.
* `Ideal.height_le_height_of_mem_minimalPrimes_map`: a prime `P` lying over `p`, minimal over `pS`,
  with `S_P` Noetherian has height at most that of `p`.
* `Ideal.height_eq_height_add_height_map_quotientMk_of_hasGoingDown`: equality holds under going
  down.
* `Ideal.height_le_height_add_ringKrullDim_fiber`: the height of an ideal `P` lying over `p` is
  at most the height of `p` plus the Krull dimension of the fibre over `p`.
* `Ideal.ringKrullDim_localization_atPrime_quotient_map_eq_zero`: for an algebra quasi-finite at a
  prime `P` over `p`, the fibre `S_P ⧸ p S_P` of the local ring `S_P` has Krull dimension zero.
* `TauCeti.ringKrullDim_le_ringKrullDim_add_of_ringKrullDim_fiber_le`: the Krull dimension of `S`
  is at most that of `R` plus a bound on the Krull dimensions of all fibres.
* `TauCeti.ringKrullDim_quotient_map_maximalIdeal_eq_zero`: the closed fibre `S ⧸ 𝔪S` of an
  integral nonzero algebra over a local ring `(R, 𝔪)` has Krull dimension zero.
* `TauCeti.ringKrullDim_le_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal`: for a local
  homomorphism of local rings with `S` Noetherian, `dim S ≤ dim R + dim S ⧸ 𝔪_R S`.
* `TauCeti.isLocalHom_of_ringKrullDim_le_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal`:
  a homomorphism from a local ring `R` to a nonzero ring `S` satisfying
  `dim S ≤ dim R + dim S ⧸ 𝔪_R S` is local.
* `TauCeti.ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal`: equality
  holds when the homomorphism satisfies going down, for instance when it is flat.
* `TauCeti.ringKrullDim_eq_of_hasGoingDown_of_radical_map_maximalIdeal_eq` and
  `TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq`: a local homomorphism with
  going down, for instance a flat one, whose closed fibre has dimension zero, in particular one
  whose closed fibre is a field, such as the completion of a Noetherian local ring, preserves the
  Krull dimension.
* `TauCeti.ringKrullDim_quotient_map_maximalIdeal_quotient`: dividing the base by an ideal `J`
  with `R ⧸ J` local does not change the closed fibre.
* `TauCeti.ringKrullDim_eq_ringKrullDim_quotient_map_add_of_hasGoingDown`: a local homomorphism
  satisfying going down with Noetherian local target preserves the drop in Krull dimension modulo
  an ideal.

## References

* [Stacks Project, Tag 00OM](https://stacks.math.columbia.edu/tag/00OM)
* [Stacks Project, Tag 00ON](https://stacks.math.columbia.edu/tag/00ON)
* H. Matsumura, *Commutative Algebra*, 13.B Theorem 19 (2), as cited by Mathlib's
  `Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown`.
-/

public section

open Order

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

namespace Ideal

/-- For a prime `q` over `p`, the closed fibre `S_q ⧸ p S_q` of the local ring `S_q` has dimension
at most the dimension of the fibre `κ(p) ⊗[R] S`. -/
theorem ringKrullDim_localization_quotient_map_le_ringKrullDim_fiber (p : Ideal R) [p.IsPrime]
    (q : Ideal S) [q.IsPrime] [q.LiesOver p] :
    ringKrullDim (Localization.AtPrime q ⧸ p.map (algebraMap R (Localization.AtPrime q))) ≤
      ringKrullDim (p.Fiber S) := by
  -- `q` corresponds to a prime `Q` of the fibre over `p`.
  obtain ⟨Q, _, rfl⟩ := p.exists_isPrime_comap_includeRight_eq q
  let := Localization.AtPrime.algebraOfLiesOver p
    (Q.comap ((Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) : S →+* p.Fiber S))
  refine (ringKrullDim_eq_of_ringEquiv
    (Fiber.localizationAlgEquivQuotient p Q).toRingEquiv).symm.trans_le ?_
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q)]
  exact height_le_ringKrullDim_of_isPrime

/-- The height of the image in `S ⧸ pS` of an ideal `P` of `S` lying over a prime `p` is at most
the Krull dimension of the fibre `κ(p) ⊗[R] S`. -/
theorem height_map_quotientMk_le_ringKrullDim_fiber (p : Ideal R) [p.IsPrime] (P : Ideal S)
    [P.LiesOver p] :
    ((P.map (Quotient.mk (p.map (algebraMap R S)))).height : WithBot ℕ∞) ≤
      ringKrullDim (p.Fiber S) := by
  obtain ⟨Q, hQ, hQp⟩ := exists_minimalPrimes_comap_eq (algebraMap R S) p
    (by rw [← under_def, ← over_def P p]; exact ⟨⟨‹_›, le_rfl⟩, fun _ hq _ ↦ hq.2⟩)
  have := hQ.1.1
  have : Q.LiesOver p := ⟨hQp.symm⟩
  have hIQ : p.map (algebraMap R S) ≤ Q := map_le_iff_le_comap.mpr (over_def Q p).le
  refine (WithBot.coe_le_coe.mpr (height_mono (map_mono hQ.1.2))).trans ?_
  rw [← TauCeti.ringKrullDim_quotient_map_eq_height_map_quotientMk (Localization.AtPrime Q) hIQ,
    map_map, ← IsScalarTower.algebraMap_eq]
  exact ringKrullDim_localization_quotient_map_le_ringKrullDim_fiber p Q

open TensorProduct in
/-- **The dimension of the fibres is invariant under base change.** For an `R`-algebra `S` and a
prime `P` of an `R`-algebra `R'` whose fibre over `P ∩ R` is of finite type over `κ(P ∩ R)`, the
fibre of `R' ⊗[R] S` over `P` has the dimension of the fibre of `S` over `P ∩ R`. -/
theorem ringKrullDim_fiber_tensorProduct {R' : Type*} [CommRing R'] [Algebra R R']
    (P : Ideal R') [P.IsPrime]
    [Algebra.FiniteType (P.under R).ResidueField ((P.under R).Fiber S)] :
    ringKrullDim (P.Fiber (R' ⊗[R] S)) = ringKrullDim ((P.under R).Fiber S) := by
  let p := P.under R
  let := Localization.AtPrime.algebraOfLiesOver p P
  exact (RingEquiv.ringKrullDim
    (Algebra.TensorProduct.cancelBaseChange R R' P.ResidueField P.ResidueField S).toRingEquiv).trans
    (p.ringKrullDim_tensorProduct_eq_ringKrullDim_fiber P.ResidueField S)

/-- **The fibres of a quotient.** Let `T` be an `R`-algebra, `A` a `T`-algebra and `S` a quotient
of `A`, with compatible `R`-algebra structures. Let `p` be a prime of `T` such that the kernel of
`A → S` is contained in the radical of the extension of `p` to `A`. Then the fibre of `A` over `p`
has dimension at most that of the fibre of `S` over the prime `p ∩ R` of `R`. -/
theorem ringKrullDim_fiber_le_ringKrullDim_fiber_under_of_ker_algebraMap_le_radical_map
    {T A : Type*} [CommRing T] [CommRing A] [Algebra R T] [Algebra T A] [Algebra R A]
    [IsScalarTower R T A] [Algebra A S] [IsScalarTower R A S]
    (hS : Function.Surjective (algebraMap A S)) (p : Ideal T) [p.IsPrime]
    (hp : RingHom.ker (algebraMap A S) ≤ (p.map (algebraMap T A)).radical) :
    ringKrullDim (p.Fiber A) ≤ ringKrullDim ((p.under R).Fiber S) := by
  -- The two fibres, as sets of primes of `A` and of `S`.
  let F' := PrimeSpectrum.comap (algebraMap T A) ⁻¹' {⟨p, inferInstance⟩}
  let F := PrimeSpectrum.comap (algebraMap R S) ⁻¹' {⟨p.under R, inferInstance⟩}
  have hx (x : F') : x.val.asIdeal.under T = p := by
    rw [under_def, ← PrimeSpectrum.comap_asIdeal,
      Set.mem_singleton_iff.mp (Set.mem_preimage.mp x.property)]
  -- A prime `x` of `A` over `p` contains the kernel, so it is the preimage of a prime `g x` of `S`.
  have hk (x : F') : x.val ∈ PrimeSpectrum.zeroLocus (RingHom.ker (algebraMap A S) : Set A) :=
    hp.trans (x.val.isPrime.radical_le_iff.mpr (map_le_iff_le_comap.mpr (hx x).ge))
  let e := primeSpectrumOrderIsoZeroLocusOfSurj (algebraMap A S) hS rfl
  let g (x : F') : PrimeSpectrum S := e.symm ⟨x.val, hk x⟩
  -- By definition, `e` is the contraction of primes along `A → S`.
  have hg (x : F') : PrimeSpectrum.comap (algebraMap A S) (g x) = x.val :=
    congrArg Subtype.val (e.apply_symm_apply ⟨x.val, hk x⟩)
  have hgF (x : F') : g x ∈ F := by
    have hgx : (g x).asIdeal.under A = x.val.asIdeal := by
      rw [under_def, ← PrimeSpectrum.comap_asIdeal, hg]
    refine Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (PrimeSpectrum.ext ?_))
    rw [PrimeSpectrum.comap_asIdeal, ← under_def, ← under_under (B := A), hgx,
      ← under_under (B := T), hx]
  rw [ringKrullDim, ringKrullDim,
    ← krullDim_eq_of_orderIso (PrimeSpectrum.preimageOrderIsoFiber T A ⟨p, inferInstance⟩),
    ← krullDim_eq_of_orderIso (PrimeSpectrum.preimageOrderIsoFiber R S ⟨p.under R, inferInstance⟩)]
  exact krullDim_le_of_strictMono (fun x ↦ (⟨g x, hgF x⟩ : F)) fun _ _ h ↦ e.symm.strictMono h

open scoped nonZeroDivisors in
/-- The global-Noetherian case of `Ideal.height_le_height_of_mem_minimalPrimes_map`, proved by
induction on `P.height`. -/
private theorem height_le_height_of_mem_minimalPrimes_map_of_isNoetherianRing [IsNoetherianRing S]
    (p : Ideal R) (P : Ideal S) [P.LiesOver p] (hP : P ∈ (p.map (algebraMap R S)).minimalPrimes) :
    P.height ≤ p.height := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (P.height_ne_top hP.1.1.ne_top)
  induction n generalizing R S with
  | zero => simp [← hn]
  | succ n ih =>
    have : P.IsPrime := hP.1.1
    -- Pick a minimal prime `Q ≤ P` with `ht (P ⧸ Q) = ht P`, and `a ∈ p` with `a ∉ Q`.
    obtain ⟨Q, hQ, hQP, hQh⟩ := P.exists_mem_minimalPrimes_height_map_quotientMk_eq
    have : Q.IsPrime := hQ.1.1
    obtain ⟨a, hap, haQ⟩ : ∃ a ∈ p, algebraMap R S a ∉ Q := by
      by_contra! h
      have hPQ : P = Q := le_antisymm (hP.2 ⟨‹_›, map_le_iff_le_comap.mpr h⟩ hQP) hQP
      simp [height_eq_zero_iff.mpr (hPQ ▸ hQ)] at hn
    -- Pass to `R ⧸ J → (S ⧸ Q) ⧸ J (S ⧸ Q)` for `J = (Q ∩ R) + (a)`, where `J (S ⧸ Q) = (a)`.
    let J : Ideal R := Q.under R ⊔ span {a}
    have hJp : J ≤ p := sup_le (by rw [over_def P p]; exact comap_mono hQP)
      ((span_singleton_le_iff_mem _).mpr hap)
    let P' := P.map (Quotient.mk Q)
    have : P'.IsPrime := isPrime_map_quotientMk_of_isPrime hQP
    have : P'.LiesOver p := liesOver_map_quotientMk hQP
    have hK : J.map (algebraMap R (S ⧸ Q)) = span {algebraMap R (S ⧸ Q) a} := by
      rw [map_sup, map_span, Set.image_singleton, sup_eq_right]
      refine map_le_iff_le_comap.mpr fun x hx ↦ ?_
      rw [mem_comap, ← Quotient.mk_algebraMap (x := x),
        Quotient.eq_zero_iff_mem.mpr (mem_comap.mp hx)]
      exact zero_mem _
    have haP' : algebraMap R (S ⧸ Q) a ∈ P' := (mem_of_liesOver P' p a).mp hap
    let P'' := P'.map (Quotient.mk (J.map (algebraMap R (S ⧸ Q))))
    have : P''.LiesOver (p.map (Quotient.mk J)) := liesOver_map_quotientMk_map hJp
    have hP'' : P'' ∈ ((p.map (Quotient.mk J)).map _).minimalPrimes :=
      map_quotientMk_map_mem_minimalPrimes_map <| by
        rw [sup_eq_left.mpr (map_mono hJp)]
        exact map_quotientMk_mem_minimalPrimes_map ⟨⟨‹_›, sup_le hP.1.2 hQP⟩,
          fun q hq hqP ↦ hP.2 ⟨hq.1, le_sup_left.trans hq.2⟩ hqP⟩
    -- Krull's principal ideal theorem in `S ⧸ Q` lowers `ht P` by one; `J` lowers `ht p`.
    have ha : algebraMap R (S ⧸ Q) a ∈ (S ⧸ Q)⁰ := mem_nonZeroDivisors_of_ne_zero <| by
      rwa [← Quotient.mk_algebraMap, Ne, Quotient.eq_zero_iff_mem]
    have hP''h : P''.height + 1 = P.height := by
      rw [← hQh, ← height_map_quotientMk_span_singleton_add_one ha P' haP', ← hK]
    have hpJ : (p.map (Quotient.mk J)).height + 1 ≤ p.height :=
      height_map_quotientMk_add_one_le hJp fun m hm hJm ↦
        haQ (hm.2 ⟨inferInstance, bot_le⟩ (le_sup_left.trans hJm)
          (hJm (mem_sup_right (mem_span_singleton_self a))))
    have hn'' : n = P''.height :=
      (WithTop.add_right_cancel ENat.one_ne_top
        (by rwa [← hn, Nat.cast_add, Nat.cast_one] at hP''h)).symm
    calc P.height = P''.height + 1 := hP''h.symm
      _ ≤ (p.map (Quotient.mk J)).height + 1 := by gcongr; exact ih _ _ hP'' hn''
      _ ≤ p.height := hpJ

/-- The global-Noetherian case of `Ideal.height_le_height_add_height_map_quotientMk`, adapted from
Mathlib's `Ideal.height_le_height_add_of_liesOver` using
`height_le_height_of_mem_minimalPrimes_map_of_isNoetherianRing` in place of Noetherianity of `R`. -/
private theorem height_le_height_add_height_map_quotientMk_of_isNoetherianRing [IsNoetherianRing S]
    (p : Ideal R) (P : Ideal S) [P.IsPrime] [P.LiesOver p] :
    P.height ≤ p.height + (P.map (Quotient.mk (p.map (algebraMap R S)))).height := by
  classical
  have : p.IsPrime := over_def P p ▸ inferInstance
  set I := p.map (algebraMap R S)
  have hIP : I ≤ P := map_le_iff_le_comap.mpr (over_def P p).le
  set P' := P.map (Quotient.mk I)
  have : P'.IsPrime := isPrime_map_quotientMk_of_isPrime hIP
  -- Lift to `P` a set `s'` of `ht P'` elements over which `P'` is minimal.
  obtain ⟨s', hP', heq'⟩ := P'.exists_finset_card_eq_height_of_isNoetherianRing
  have : Set.SurjOn (Quotient.mk I) P s' := by
    refine Set.SurjOn.mono subset_rfl (fun x hx ↦ hP'.1.2 (subset_span hx)) fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective x
    exact ⟨y, (mem_quotient_iff_mem hIP).mp hx, rfl⟩
  obtain ⟨o, ho, hinj, himgo⟩ := s'.exists_subset_injOn_image_eq_of_surjOn (P : Set S) this
  -- `P` is minimal over `p S + (o)`, so its image in `S ⧸ (o)` is minimal over `p (S ⧸ (o))`.
  set J := span (o : Set S)
  have hJP : J ≤ P := span_le.mpr ho
  have hmin : P ∈ (I ⊔ J).minimalPrimes := by
    refine map_sup_mem_minimalPrimes_of_map_quotientMk_mem_minimalPrimes (I := p)
      ⟨⟨inferInstance, le_rfl⟩, fun _ hq _ ↦ hq.2⟩ hJP ?_
    rw [map_span, ← Finset.coe_image, himgo]
    exact hP'
  have : (P.map (Quotient.mk J)).IsPrime := isPrime_map_quotientMk_of_isPrime hJP
  have : (P.map (Quotient.mk J)).LiesOver p := liesOver_map_quotientMk hJP
  calc P.height ≤ (P.map (Quotient.mk J)).height + (o : Set S).encard :=
        height_le_height_add_encard_of_subset _ ho
    _ ≤ p.height + P'.height := by
        rw [← heq', ← himgo, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj]
        gcongr ?_ + _
        exact height_le_height_of_mem_minimalPrimes_map_of_isNoetherianRing p _
          (map_quotientMk_mem_minimalPrimes_map hmin)

/-- Let `S` be an `R`-algebra and `P` a prime of `S` lying over `p` such that `S_P` is Noetherian.
The height of `P` is at most the height of `p` plus the height of the image of `P` in `S ⧸ p S`.
Unlike Mathlib's `Ideal.height_le_height_add_of_liesOver`, neither `R` nor `S` globally need be
Noetherian. -/
@[stacks 00OM]
theorem height_le_height_add_height_map_quotientMk (p : Ideal R) (P : Ideal S) [P.IsPrime]
    [P.LiesOver p] [IsNoetherianRing (Localization.AtPrime P)] :
    P.height ≤ p.height + (P.map (Quotient.mk (p.map (algebraMap R S)))).height := by
  let S_P := Localization.AtPrime P
  let m := IsLocalRing.maximalIdeal S_P
  have : m.LiesOver p := .trans m P p
  have hmP : m.height = P.height := by
    rw [← WithBot.coe_inj, IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height P S_P]
  have hIP : p.map (algebraMap R S) ≤ P := map_le_iff_le_comap.mpr (over_def P p).le
  have hmap : p.map (algebraMap R S_P) = (p.map (algebraMap R S)).map (algebraMap S S_P) := by
    rw [map_map, ← IsScalarTower.algebraMap_eq]
  have hm_fib : (m.map (Quotient.mk (p.map (algebraMap R S_P)))).height =
      (P.map (Quotient.mk (p.map (algebraMap R S)))).height := by
    have hmp : p.map (algebraMap R S_P) ≤ m := map_le_iff_le_comap.mpr (over_def m p).le
    have : IsLocalRing (S_P ⧸ p.map (algebraMap R S_P)) :=
      TauCeti.isLocalRing_quotient (ne_top_of_le_ne_top IsPrime.ne_top' hmp)
    rw [← WithBot.coe_inj, IsLocalRing.map_maximalIdeal_of_surjective _ Quotient.mk_surjective,
      IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hmap,
      TauCeti.ringKrullDim_quotient_map_eq_height_map_quotientMk S_P hIP]
  rw [← hmP, ← hm_fib]
  exact height_le_height_add_height_map_quotientMk_of_isNoetherianRing p m

/-- Let `S` be an `R`-algebra and `P` a minimal prime over `p S` lying over `p` with `S_P`
Noetherian. Then the height of `P` is at most the height of `p`. Neither `R` nor `S` globally need
be Noetherian. -/
theorem height_le_height_of_mem_minimalPrimes_map (p : Ideal R) (P : Ideal S) [P.IsPrime]
    [P.LiesOver p] [IsNoetherianRing (Localization.AtPrime P)]
    (hP : P ∈ (p.map (algebraMap R S)).minimalPrimes) : P.height ≤ p.height := by
  have hmin : P.map (Quotient.mk (p.map (algebraMap R S))) ∈
      minimalPrimes (S ⧸ p.map (algebraMap R S)) := by
    have : P.map (Quotient.mk (p.map (algebraMap R S))) ∈
        ((⊥ : Ideal S).map (Quotient.mk (p.map (algebraMap R S)))).minimalPrimes := by
      rw [minimalPrimes_map_of_surjective Quotient.mk_surjective, mk_ker, bot_sup_eq]
      exact ⟨P, hP, rfl⟩
    simpa [Ideal.minimalPrimes] using this
  simpa [height_eq_zero_iff.mpr hmin] using height_le_height_add_height_map_quotientMk p P

/-- Let `S` be an `R`-algebra satisfying going down and `P` a prime of `S` lying over `p` with `S_P`
Noetherian. The height of `P` is the height of `p` plus the height of the image of `P` in `S ⧸ p S`
(Matsumura, *Commutative Algebra*, 13.B Theorem 19 (2), for Noetherian `R` and `S`). Unlike
Mathlib's `Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown`, neither `R` nor `S` globally
need be Noetherian. -/
@[stacks 00ON]
theorem height_eq_height_add_height_map_quotientMk_of_hasGoingDown [Algebra.HasGoingDown R S]
    (p : Ideal R) (P : Ideal S) [P.IsPrime] [P.LiesOver p]
    [IsNoetherianRing (Localization.AtPrime P)] :
    P.height = p.height + (P.map (Quotient.mk (p.map (algebraMap R S)))).height :=
  le_antisymm (height_le_height_add_height_map_quotientMk p P) <|
    (add_le_add_left ((height_mono le_comap_map).trans
      (height_under_le_height_of_hasGoingDown _)) _).trans
      (height_add_height_map_quotientMk_le (map_le_iff_le_comap.mpr (over_def P p).le))

/-- Let `S` be a Noetherian `R`-algebra. The height of an ideal `P` of `S` lying over a prime `p` is
at most the height of `p` plus the Krull dimension of the fibre `κ(p) ⊗[R] S`. -/
@[stacks 00OM]
theorem height_le_height_add_ringKrullDim_fiber [IsNoetherianRing S] (p : Ideal R) [p.IsPrime]
    (P : Ideal S) [P.LiesOver p] :
    (P.height : WithBot ℕ∞) ≤ p.height + ringKrullDim (p.Fiber S) := by
  -- Some minimal prime `Q` of `P` lies over `p`, which is minimal over `P ∩ R = p`.
  obtain ⟨Q, hQ, hQp⟩ := exists_minimalPrimes_comap_eq (algebraMap R S) p
    (by rw [← under_def, ← over_def P p]; exact ⟨⟨‹_›, le_rfl⟩, fun _ hq _ ↦ hq.2⟩)
  have := hQ.1.1
  have : Q.LiesOver p := ⟨hQp.symm⟩
  refine (WithBot.coe_le_coe.mpr ((height_mono hQ.1.2).trans
    (height_le_height_add_height_map_quotientMk p Q))).trans ?_
  rw [WithBot.coe_add]
  gcongr
  exact height_map_quotientMk_le_ringKrullDim_fiber p Q

/-- Let `S` be an `R`-algebra quasi-finite at a prime `P` lying over `p`. The fibre
`S_P ⧸ p S_P` of the local ring `S_P` over `p` has Krull dimension zero. -/
theorem ringKrullDim_localization_atPrime_quotient_map_eq_zero (p : Ideal R) (P : Ideal S)
    [P.IsPrime] [P.LiesOver p] [Algebra.QuasiFiniteAt R P] :
    ringKrullDim (Localization.AtPrime P ⧸ p.map (algebraMap R (Localization.AtPrime P))) = 0 := by
  set I := p.map (algebraMap R S)
  have hIP : I ≤ P := map_le_iff_le_comap.mpr (over_def P p).le
  have hmap : p.map (algebraMap R (Localization.AtPrime P)) =
      I.map (algebraMap S (Localization.AtPrime P)) := by
    rw [map_map, ← IsScalarTower.algebraMap_eq]
  rw [hmap, TauCeti.ringKrullDim_quotient_map_eq_height_map_quotientMk _ hIP]
  have hmin : P.map (Quotient.mk I) ∈ minimalPrimes (S ⧸ I) := by
    refine ⟨⟨isPrime_map_quotientMk_of_isPrime hIP, bot_le⟩, fun Q hQ hQP ↦ ?_⟩
    have := hQ.1
    have hle : Q.comap (Quotient.mk I) ≤ P := comap_map_mk hIP ▸ comap_mono hQP
    have hQ' : Q.comap (Quotient.mk I) = P :=
      Algebra.QuasiFiniteAt.eq_of_le_of_under_eq (R := R) hle <|
        le_antisymm (comap_mono hle) <| by
          rw [← over_def P p, under_def, ← map_le_iff_le_comap]
          exact mk_ker.ge.trans (ker_le_comap _)
    rw [← hQ', map_comap_of_surjective _ Quotient.mk_surjective]
  simp [height_eq_zero_iff.mpr hmin]

end Ideal

namespace TauCeti

/-- The Krull dimension of a Noetherian `R`-algebra `S` is at most the Krull dimension of `R` plus
any common bound on the Krull dimensions of the fibres `κ(p) ⊗[R] S`. -/
theorem ringKrullDim_le_ringKrullDim_add_of_ringKrullDim_fiber_le [IsNoetherianRing S]
    {d : WithBot ℕ∞}
    (h : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ d) :
    ringKrullDim S ≤ ringKrullDim R + d := by
  refine (ringKrullDim_le_iff_height_le _).mpr fun P hP ↦ ?_
  have : (P.under R).IsPrime := Ideal.IsPrime.under R P
  refine (Ideal.height_le_height_add_ringKrullDim_fiber (P.under R) P).trans ?_
  gcongr
  · exact Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
  · exact h _

open _root_.IsLocalRing in
/-- The closed fibre `S ⧸ 𝔪S` of an integral nonzero algebra `S` over a local ring `(R, 𝔪)` has
Krull dimension zero: some prime of `S` lies over `𝔪`, so `S ⧸ 𝔪S` is a nonzero integral algebra
over the residue field `R ⧸ 𝔪`. -/
theorem ringKrullDim_quotient_map_maximalIdeal_eq_zero [IsLocalRing R] [Algebra.IsIntegral R S]
    [Nontrivial S] : ringKrullDim (S ⧸ (maximalIdeal R).map (algebraMap R S)) = 0 := by
  set I := (maximalIdeal R).map (algebraMap R S)
  obtain ⟨Q, -, hQ, hQover⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := S)
    (maximalIdeal R) ⊥ (le_maximalIdeal (RingHom.ker_ne_top (algebraMap R S)))
  have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top hQ.ne_top (Ideal.map_le_iff_le_comap.mpr hQover.ge))
  have : Algebra.IsIntegral R (S ⧸ I) := .trans S
  have : Algebra.IsIntegral (R ⧸ maximalIdeal R) (S ⧸ I) := .tower_top R
  refine le_antisymm ?_ ringKrullDim_nonneg_of_nontrivial
  exact ringKrullDim_le_of_isIntegral.trans_eq <| ringKrullDim_eq_zero_of_isField <|
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (maximalIdeal.isMaximal R)

open _root_.IsLocalRing in
/-- For a local homomorphism of local rings `R → S` with `S` Noetherian, the Krull dimension of
`S` is at most the Krull dimension of `R` plus that of the closed fibre `S ⧸ 𝔪_R S`. -/
@[stacks 00OM "for the maximal ideals"]
theorem ringKrullDim_le_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal [IsLocalRing R]
    [IsLocalRing S] [IsNoetherianRing S] [IsLocalHom (algebraMap R S)] :
    ringKrullDim S ≤ ringKrullDim R + ringKrullDim (S ⧸ (maximalIdeal R).map (algebraMap R S)) := by
  have h := WithBot.coe_le_coe.mpr
    (Ideal.height_le_height_add_height_map_quotientMk (maximalIdeal R) (maximalIdeal S))
  rw [maximalIdeal_height_eq_ringKrullDim, WithBot.coe_add,
    maximalIdeal_height_eq_ringKrullDim] at h
  refine h.trans (add_le_add_right (Ideal.height_le_ringKrullDim_of_ne_top ?_) _)
  have hle : (maximalIdeal R).map (algebraMap R S) ≤ maximalIdeal S :=
    Ideal.map_le_iff_le_comap.mpr (maximalIdeal_comap (algebraMap R S)).ge
  exact (Ideal.isPrime_map_quotientMk_of_isPrime hle).ne_top

open _root_.IsLocalRing in
/-- A homomorphism from a local ring `R` to a nonzero ring `S` satisfying
`dim S ≤ dim R + dim S ⧸ 𝔪_R S` is local: otherwise some nonunit of `R` maps to a unit of `S`,
so `𝔪_R S = S` and the closed fibre `S ⧸ 𝔪_R S` is the zero ring, of dimension `⊥`. -/
theorem isLocalHom_of_ringKrullDim_le_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal
    [IsLocalRing R] [Nontrivial S] (h : ringKrullDim S ≤
      ringKrullDim R + ringKrullDim (S ⧸ (maximalIdeal R).map (algebraMap R S))) :
    IsLocalHom (algebraMap R S) := by
  refine ⟨fun r hr ↦ by_contra fun hru ↦ ?_⟩
  have htop : (maximalIdeal R).map (algebraMap R S) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ((mem_maximalIdeal r).mpr hru)) hr
  have : Subsingleton (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  rw [ringKrullDim_eq_bot_of_subsingleton (R := S ⧸ _), WithBot.add_bot] at h
  exact absurd (ringKrullDim_nonneg_of_nontrivial.trans h) (by simp)

variable (R) in
open _root_.IsLocalRing in
/-- **The dimension formula for local homomorphisms with going down.** For a local homomorphism
`R → S` of local rings satisfying going down, for instance a flat one, with `S` Noetherian, the
Krull dimension of `S` is the Krull dimension of `R` plus that of the closed fibre `S ⧸ 𝔪_R S`. -/
@[stacks 00ON]
theorem ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal [IsLocalRing R]
    [IsLocalRing S] [IsNoetherianRing S] [IsLocalHom (algebraMap R S)]
    [Algebra.HasGoingDown R S] :
    ringKrullDim S = ringKrullDim R + ringKrullDim (S ⧸ (maximalIdeal R).map (algebraMap R S)) := by
  set I := (maximalIdeal R).map (algebraMap R S)
  have : Nontrivial (S ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top (algebraMap R S)).ne
  have : IsLocalRing (S ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  -- The image of `𝔪_S` in the closed fibre is its maximal ideal, whose height is its dimension.
  have h := Ideal.height_eq_height_add_height_map_quotientMk_of_hasGoingDown (maximalIdeal R)
    (maximalIdeal S)
  rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at h
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim,
    ← maximalIdeal_height_eq_ringKrullDim, h, WithBot.coe_add]

open _root_.IsLocalRing in
/-- Along a homomorphism of local rings satisfying going down, for instance a flat one, with `S`
Noetherian, under which the maximal ideal of `R` generates an `𝔪_S`-primary ideal, so that the
closed fibre has dimension zero, the Krull dimensions of `R` and `S` agree. -/
theorem ringKrullDim_eq_of_hasGoingDown_of_radical_map_maximalIdeal_eq [IsLocalRing R]
    [IsLocalRing S] [IsNoetherianRing S] [Algebra.HasGoingDown R S]
    (h : ((maximalIdeal R).map (algebraMap R S)).radical = maximalIdeal S) :
    ringKrullDim S = ringKrullDim R := by
  set I := (maximalIdeal R).map (algebraMap R S)
  have hI : I ≤ maximalIdeal S := h ▸ Ideal.le_radical
  have : IsLocalHom (algebraMap R S) := ((local_hom_tfae (algebraMap R S)).out 1 3).mpr hI
  have : Nontrivial (S ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hI)
  -- The closed fibre `S ⧸ I` has at most the dimension of the residue field `S ⧸ √I = S ⧸ 𝔪_S`.
  have hfib : ringKrullDim (S ⧸ I) = 0 := by
    refine le_antisymm ?_ ringKrullDim_nonneg_of_nontrivial
    refine (ringKrullDim_quotient_le_of_le_radical h.ge).trans_eq ?_
    exact ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (maximalIdeal.isMaximal S))
  rw [ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal R, hfib, add_zero]

open _root_.IsLocalRing in
/-- Along a homomorphism of local rings satisfying going down, for instance a flat one, with `S`
Noetherian, under which the maximal ideal of `R` generates the maximal ideal of `S`, so that the
closed fibre is a field, the Krull dimensions of `R` and `S` agree. -/
theorem ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq [IsLocalRing R] [IsLocalRing S]
    [IsNoetherianRing S] [Algebra.HasGoingDown R S]
    (h : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) :
    ringKrullDim S = ringKrullDim R :=
  ringKrullDim_eq_of_hasGoingDown_of_radical_map_maximalIdeal_eq
    (h ▸ (maximalIdeal.isMaximal S).isPrime.radical)

open _root_.IsLocalRing in
/-- Dividing the base of an `R`-algebra `S` over a local ring `R` by an ideal `J`, with `R ⧸ J`
local, does not change the closed fibre: the closed fibre of `R ⧸ J → S ⧸ J S` has the Krull
dimension of the closed fibre `S ⧸ 𝔪_R S` of `R → S`. -/
theorem ringKrullDim_quotient_map_maximalIdeal_quotient [IsLocalRing R] (J : Ideal R)
    [IsLocalRing (R ⧸ J)] :
    ringKrullDim ((S ⧸ J.map (algebraMap R S)) ⧸
        (maximalIdeal (R ⧸ J)).map (algebraMap (R ⧸ J) (S ⧸ J.map (algebraMap R S)))) =
      ringKrullDim (S ⧸ (maximalIdeal R).map (algebraMap R S)) := by
  have hJ : J ≤ maximalIdeal R := le_maximalIdeal fun h ↦ by
    subst h
    exact not_nontrivial (R ⧸ (⊤ : Ideal R)) inferInstance
  have hcomp : (algebraMap (R ⧸ J) (S ⧸ J.map (algebraMap R S))).comp (Ideal.Quotient.mk J) =
      (Ideal.Quotient.mk _).comp (algebraMap R S) :=
    RingHom.ext Ideal.Quotient.algebraMap_quotient_map_quotient
  rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, Ideal.map_map, hcomp,
    ← Ideal.map_map]
  exact ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.map_mono hJ))

open _root_.IsLocalRing in
/-- A local homomorphism satisfying going down with Noetherian local target preserves the drop in
Krull dimension modulo an ideal. If `dim R = dim (R ⧸ K) + d`, then `dim S = dim (S ⧸ K S) + d`. -/
theorem ringKrullDim_eq_ringKrullDim_quotient_map_add_of_hasGoingDown
    [IsLocalRing S] [IsNoetherianRing S] [IsLocalHom (algebraMap R S)]
    [Algebra.HasGoingDown R S] {K : Ideal R} {d : WithBot ℕ∞}
    (hdim : ringKrullDim R = ringKrullDim (R ⧸ K) + d) :
    ringKrullDim S = ringKrullDim (S ⧸ K.map (algebraMap R S)) + d := by
  have : IsLocalRing R := (algebraMap R S).domain_isLocalRing
  have hK : K ≠ ⊤ := by
    rintro rfl
    rw [ringKrullDim_eq_bot_of_subsingleton (R := R ⧸ (⊤ : Ideal R)), WithBot.bot_add,
      ringKrullDim_eq_bot_iff_subsingleton] at hdim
    exact not_subsingleton R hdim
  have hKR : K ≤ maximalIdeal R := le_maximalIdeal hK
  have hKS : K.map (algebraMap R S) ≤ maximalIdeal S :=
    (Ideal.map_mono hKR).trans (map_maximalIdeal_le _)
  have : IsLocalRing (R ⧸ K) := TauCeti.isLocalRing_quotient hK
  have : IsLocalRing (S ⧸ K.map (algebraMap R S)) :=
    TauCeti.isLocalRing_quotient (ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top hKS)
  have := K.hasGoingDown_quotient (S := S)
  have hR := ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal R (S := S)
  have hRK := ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal
    (R ⧸ K) (S := S ⧸ K.map (algebraMap R S))
  rw [ringKrullDim_quotient_map_maximalIdeal_quotient] at hRK
  rw [hR, hdim, add_right_comm, ← hRK]

end TauCeti
