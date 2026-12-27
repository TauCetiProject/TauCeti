/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Invariant
public import TauCeti.RingTheory.Perfectoid.RationalLocalization.CharP
import Mathlib.Algebra.CharP.Subring
import Mathlib.Algebra.Field.ZMod
import TauCeti.Data.Nat.Choose.Lucas
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Huber.Perfect
import TauCeti.RingTheory.Invariant.OrbitEsymm
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.Perfect.Action

/-!
# Invariants of rational localisations in characteristic `p`

Let a finite group `G` act continuously on a perfect complete Hausdorff Tate ring `A` with
`p = 0`, and let `T` and `s` be invariants. Then taking invariants commutes with rational
localisation: the comparison `Aᴳ⟨T/s⟩ → A⟨T/s⟩ᴳ` is a homeomorphism, whatever the order of `G`
(Caraiani–Gulotta–Johansson, Proposition 2.1.3(2) and Remark 2.1.4).

A comparison with dense image is a homeomorphism once `Aᴳ⟨T/s⟩` is uniform
(`TauCeti.Huber.isHomeomorph_ratLocFixedPointsHom_of_denseRange`), and here `Aᴳ⟨T/s⟩` is
perfectoid since `Aᴳ` is perfect. It remains to see that the image is dense. When `|G|` is
invertible one would average; in general write `|G| = pᵏ m` with `p ∤ m`. For an invariant `x`
approximated by `y ∈ A[1/s]`, the elementary symmetric function `e_{pᵏ}` of the orbit of `y`
lies in the image of `Aᴳ[1/s]` and approximates `e_{pᵏ}` of the orbit of `x`, which is
`(|G| choose pᵏ) x^{pᵏ}`. The binomial coefficient is a unit modulo `p` by Lucas's theorem, so
`x^{pᵏ}` lies in the closure of the image. That closure is perfect, so it contains `x`.

## Main results

* `TauCeti.Huber.denseRange_ratLocFixedPointsHom_of_perfectRing`: the comparison has dense image.
* `TauCeti.Huber.isHomeomorph_ratLocFixedPointsHom_of_perfectRing`: the comparison
  `Aᴳ⟨T/s⟩ → A⟨T/s⟩ᴳ` is a homeomorphism.

## References

* A. Caraiani, D. R. Gulotta, C. Johansson, *Vanishing theorems for Shimura varieties at
  unipotent level*, Proposition 2.1.3 and Remark 2.1.4.
-/

public section

open TauCeti.Localization Topology

namespace TauCeti.Huber

open PairOfDefinition

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A] [PerfectRing A p]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A]
  (P : PairOfDefinition A) (T : Finset (FixedPoints.subring A G)) (s : FixedPoints.subring A G)
  (hden : P.HasDenominatorPower (T.map (Function.Embedding.subtype _)) (s : A)
    (Localization.Away (s : A)))
  (P' : PairOfDefinition (FixedPoints.subring A G))
  (hden' : P'.HasDenominatorPower T s (Localization.Away s))

/-- For `n ≠ 0` with `pᵏ ∥ n`, the binomial coefficient `(n choose pᵏ)` is invertible in
characteristic `p`: by Lucas's theorem it is `n / pᵏ` modulo `p`, which `p` does not divide. -/
private theorem exists_natCast_mul_choose_eq_one {C : Type*} [CommRing C] [CharP C p] (n : ℕ)
    (hn : n ≠ 0) : ∃ d : ℕ, (d : C) * (n.choose (p ^ n.factorization p) : C) = 1 := by
  have hne : ((n / p ^ n.factorization p : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_ordCompl Fact.out hn
  have h := Choose.natCast_choose_pow_mul (R := C) (q := p) n (n.factorization p) 1
  rw [mul_one, Nat.choose_one_right] at h
  refine ⟨((n / p ^ n.factorization p : ℕ) : ZMod p)⁻¹.val, ?_⟩
  rw [h, ← map_natCast (ZMod.castHom (dvd_refl p) C), ← map_natCast (ZMod.castHom (dvd_refl p) C)
    (n / _), ← map_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hne, map_one]

/-- The closure of the image of a perfect ring in a perfect complete Hausdorff Tate ring of
characteristic `p` is closed under `pᵏ`-th roots, being perfect
(`RingHom.perfectRing_topologicalClosure_range`). -/
private theorem mem_topologicalClosure_range_of_pow_mem {R S : Type*} [CommRing R] [CommRing S]
    [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S] [IsTateRing S] [CompleteSpace S]
    [T2Space S] [CharP S p] [PerfectRing S p] [PerfectRing R p] (ρ : R →+* S)
    (k : ℕ) {x : S} (hx : x ^ p ^ k ∈ ρ.range.topologicalClosure) :
    x ∈ ρ.range.topologicalClosure := by
  have := ρ.perfectRing_topologicalClosure_range p
  obtain ⟨z, hz⟩ := (iterateFrobeniusEquiv ρ.range.topologicalClosure p k).surjective ⟨_, hx⟩
  have hzx : (z : S) = x := (iterateFrobeniusEquiv S p k).injective (congrArg Subtype.val hz)
  exact hzx ▸ z.property

omit [Fact p.Prime] [IsUniformAddGroup A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  [PerfectRing A p] [Finite G] in
/-- **Elementary symmetric functions of orbits land in the image of `Aᴳ⟨T/s⟩`.** For `z ∈ A[1/s]`,
the function `eₙ` of the `G`-orbit of `z` in `A⟨T/s⟩` lies in the image of the comparison:
writing `z = uᵐ a` with `u = 1/s` invariant and `a ∈ A`, it is `u^{mn} eₙ(g • a : g ∈ G)`, with
`eₙ(g • a : g ∈ G)` invariant. -/
private theorem esymm_map_univ_smul_coe_mem_range [Fintype G] (n : ℕ)
    (z : Localization.Away (s : A)) :
    (Finset.univ.val.map fun g : G ↦
        g • (z : ratLoc P (T.map (Function.Embedding.subtype _)) (s : A) hden)).esymm n ∈
      ((FixedPoints.subring _ G).subtype.comp
        (ratLocFixedPointsHom P T s hden P' hden')).range := by
  set ρ := (FixedPoints.subring _ G).subtype.comp (ratLocFixedPointsHom P T s hden P' hden')
  -- `u = 1/s` is invariant and lies in the image of `ρ`
  let u : ratLoc P (T.map (Function.Embedding.subtype _)) (s : A) hden :=
    ((divBy (1 : A) (s : A) : Localization.Away (s : A)) : ratLoc P _ (s : A) hden)
  have hu : u ∈ ρ.range :=
    ⟨((divBy 1 s : Localization.Away s) : ratLoc P' T s hden'),
      (coe_ratLocFixedPointsHom_divBy P T s hden P' hden' 1).trans (by rw [OneMemClass.coe_one])⟩
  have hgu (g : G) : g • u = u := by
    have h := smul_divBy_ratLoc P T s hden g 1
    rwa [OneMemClass.coe_one] at h
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (s : A)) z
  have hz : ((IsLocalization.mk' (Localization.Away (s : A)) a
      (⟨(s : A) ^ m, m, rfl⟩ : Submonoid.powers (s : A)) :
      Localization.Away (s : A)) : ratLoc P (T.map (Function.Embedding.subtype _)) (s : A) hden) =
        u ^ m * algebraMap A _ a := by
    let _ := P.locUniformSpace _ (s : A) (Localization.Away (s : A)) hden
    have _ := P.isUniformAddGroup_locUniformSpace _ (s : A) (Localization.Away (s : A)) hden
    have _ := P.isTopologicalRing_locUniformSpace _ (s : A) (Localization.Away (s : A)) hden
    have h : IsLocalization.mk' (Localization.Away (s : A)) a
        (⟨(s : A) ^ m, m, rfl⟩ : Submonoid.powers (s : A)) =
          divBy (1 : A) (s : A) ^ m * algebraMap A _ a := by
      rw [IsLocalization.mk'_eq_mul_mk'_one, mul_comm, divBy_def, ← IsLocalization.mk'_pow,
        one_pow, ← SubmonoidClass.mk_pow]
    rw [algebraMap_ratLoc, PairOfDefinition.toCompletionLoc_apply, h,
      UniformSpace.Completion.coe_mul]
    exact congrArg (· * _) (map_pow UniformSpace.Completion.coeRingHom _ m)
  have horbit : (Finset.univ.val.map fun g : G ↦ g • (u ^ m * algebraMap A
      (ratLoc P (T.map (Function.Embedding.subtype _)) (s : A) hden) a)) =
      ((Finset.univ.val.map fun g : G ↦ g • a).map (algebraMap A _)).map (u ^ m * ·) := by
    simp only [Multiset.map_map, Function.comp_def, smul_mul', smul_pow', hgu,
      smul_algebraMap_ratLoc]
  rw [hz, horbit, Multiset.esymm_map_mul, Multiset.esymm_map]
  refine ρ.range.mul_mem (ρ.range.pow_mem (ρ.range.pow_mem hu _) _)
    ⟨algebraMap _ _ (⟨_, fun g ↦ TauCeti.smul_esymm_map_univ_smul g a n⟩ :
      FixedPoints.subring A G), ?_⟩
  exact coe_ratLocFixedPointsHom_algebraMap P T s hden P' hden' _

/-- **Invariants of `A[1/s]` are dense in `A⟨T/s⟩ᴳ`** in characteristic `p`, for a perfect
complete Hausdorff Tate ring `A` and a finite group `G` of any order. Write `|G| = pᵏ m` with
`p ∤ m`. For an invariant `x`, the `pᵏ`-th elementary symmetric function of the orbit of an
approximation of `x` is an invariant approximation of `(|G| choose pᵏ) x^{pᵏ}`; the binomial
coefficient is a unit, and the closure of the image is perfect. -/
theorem denseRange_ratLocFixedPointsHom_of_perfectRing (hp0 : (p : A) = 0) :
    DenseRange (ratLocFixedPointsHom P T s hden P' hden') := by
  have := Fintype.ofFinite G
  let ρ : ratLoc P' T s hden' →+* ratLoc P (T.map (Function.Embedding.subtype _)) (s : A) hden :=
    (FixedPoints.subring _ G).subtype.comp (ratLocFixedPointsHom P T s hden P' hden')
  suffices h : ∀ x ∈ FixedPoints.subring (ratLoc P (T.map (Function.Embedding.subtype _)) (s : A)
      hden) G, x ∈ ρ.range.topologicalClosure by
    intro x
    rw [closure_subtype, ← Set.range_comp]
    exact h x x.property
  intro x hx
  rcases subsingleton_or_nontrivial (ratLoc P (T.map (Function.Embedding.subtype _)) (s : A) hden)
    with _ | _
  · exact Subsingleton.elim (0 : ratLoc P _ (s : A) hden) x ▸ zero_mem _
  -- everything in sight has characteristic `p` and is perfect
  have hp : p.Prime := Fact.out
  have := (algebraMap A (ratLoc P _ (s : A) hden)).domain_nontrivial
  have : CharP A p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
  have : CharP (ratLoc P (T.map (Function.Embedding.subtype _)) (s : A) hden) p :=
    charP_of_ringHom_of_prime (algebraMap A _) p
  have : PerfectRing (ratLoc P (T.map (Function.Embedding.subtype _)) (s : A) hden) p :=
    P.perfectRing_completion_locTopology _ _ _ hden hp0
  have hp0' : (p : FixedPoints.subring A G) = 0 := Subtype.ext (by simp)
  have := ρ.domain_nontrivial
  have : CharP (ratLoc P' T s hden') p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (algebraMap (FixedPoints.subring A G) (ratLoc P' T s hden')), hp0', map_zero])
  have : PerfectRing (ratLoc P' T s hden') p :=
    P'.perfectRing_completion_locTopology _ _ _ hden' hp0'
  -- `F = e_{pᵏ}` of the orbit, where `pᵏ ∥ |G|`, maps `A[1/s]` into the image of `ρ`
  let k := (Fintype.card G).factorization p
  let F : ratLoc P (T.map (Function.Embedding.subtype _)) (s : A) hden → ratLoc P _ (s : A) hden :=
    fun y ↦ (Finset.univ.val.map fun g : G ↦ g • y).esymm (p ^ k)
  have hF : Continuous F := by
    simp only [F, Finset.esymm_map_val]
    exact continuous_finsetSum _ fun t _ ↦ continuous_finsetProd _ fun g _ ↦ continuous_const_smul g
  -- hence `F x = (|G| choose pᵏ) x ^ pᵏ` lies in the closure of the image of `ρ`
  have hFS : F x ∈ ρ.range.topologicalClosure := by
    let _ := P.locUniformSpace _ (s : A) (Localization.Away (s : A)) hden
    refine map_mem_closure hF (UniformSpace.Completion.denseRange_coe x) ?_
    rintro _ ⟨z, rfl⟩
    exact esymm_map_univ_smul_coe_mem_range P T s hden P' hden' _ z
  have hFx : F x = ((Fintype.card G).choose (p ^ k) : _) * x ^ p ^ k :=
    TauCeti.esymm_map_univ_smul_of_forall_smul_eq hx _
  obtain ⟨d, hd⟩ := exists_natCast_mul_choose_eq_one
    (C := ratLoc P (T.map (Function.Embedding.subtype _)) (s : A) hden) (Fintype.card G)
    Fintype.card_ne_zero
  -- so `x ^ pᵏ` lies in the closure of the image of `ρ`, which is perfect
  have hxk : x ^ p ^ k ∈ ρ.range.topologicalClosure := by
    rw [← one_mul (x ^ _), ← hd, mul_assoc, ← hFx, ← map_natCast ρ]
    exact Subring.mul_mem _ (subset_closure ⟨_, rfl⟩) hFS
  exact mem_topologicalClosure_range_of_pow_mem ρ k hxk

omit [IsTateRing A] [Finite G] in
/-- The completed rational localisation `Aᴳ⟨T/s⟩` of the invariants is perfectoid, hence
uniform: `Aᴳ` is a perfect complete Hausdorff Tate ring with `p = 0`. -/
private theorem isUniform_ratLoc_fixedPoints [IsTateRing (FixedPoints.subring A G)]
    (hp0 : (p : A) = 0) : IsUniform (ratLoc P' T s hden') := by
  have hp0' : (p : FixedPoints.subring A G) = 0 := Subtype.ext (by simp [hp0])
  have : PerfectRing (FixedPoints.subring A G) p := by
    rcases subsingleton_or_nontrivial A with _ | _
    · exact ⟨Function.bijective_of_subsingleton _⟩
    · have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp0
      infer_instance
  let _ := P'.locUniformSpace T s (Localization.Away s) hden'
  have _ := P'.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden'
  have _ := P'.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden'
  have := P'.isTateRing_completion_locTopology_of_isTateRing T s (Localization.Away s) hden'
  have := P'.isPerfectoidTateRing_completion_locTopology T s (Localization.Away s) hden' hp0'
  exact Perfectoid.IsPerfectoidTateRing.isUniform p

/-- **Taking invariants commutes with rational localisation in characteristic `p`.** For a finite
group `G` of any order acting continuously on a perfect complete Hausdorff Tate ring `A` with
`p = 0`, the comparison `Aᴳ⟨T/s⟩ → A⟨T/s⟩ᴳ` is a homeomorphism, so a ring isomorphism onto the
invariants of `A⟨T/s⟩` with the subspace topology (Caraiani–Gulotta–Johansson,
Proposition 2.1.3(2) and Remark 2.1.4). -/
theorem isHomeomorph_ratLocFixedPointsHom_of_perfectRing (hp0 : (p : A) = 0) :
    IsHomeomorph (ratLocFixedPointsHom P T s hden P' hden') :=
  have := isUniform_ratLoc_fixedPoints T s P' hden' hp0
  isHomeomorph_ratLocFixedPointsHom_of_denseRange P T s hden P' hden'
    (denseRange_ratLocFixedPointsHom_of_perfectRing P T s hden P' hden' hp0)

end TauCeti.Huber
