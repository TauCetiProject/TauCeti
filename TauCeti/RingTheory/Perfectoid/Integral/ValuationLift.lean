/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Valuation
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Quotient
import TauCeti.RingTheory.AdicCompletion.SpanSingleton
import TauCeti.RingTheory.Perfectoid.Integral.RelativeTilting
import TauCeti.RingTheory.Perfectoid.Integral.ValuationRing
import TauCeti.FieldTheory.Perfect
import TauCeti.RingTheory.Perfect.Basic

/-!
# Lifting valuations from the tilt of an integral perfectoid ring

Let `R` be an integral perfectoid ring with tilt `R♭`. A valuation `v ≤ 1` on `R` for which the
powers of `p` tend to zero gives the valuation `v♭ = v ∘ ♯` on `R♭` (`Valuation.preTilt`). This
file proves the converse: every valuation `w ≤ 1` on `R♭` is equivalent to some `v♭`, provided that
the powers of the zeroth coordinate `ξ₀` of a generator `ξ` of the kernel of Fontaine's map
`θ : W(R♭) → R` tend to zero for `w`. The rank of `w` is arbitrary.

The valuation ring of `w` in the residue field of its support is perfect, and so is its
`ξ₀`-adic completion `S`, which is again a valuation ring. By the relative tilting equivalence `S`
is the tilt of an integral perfectoid `R`-algebra, and this algebra is a valuation ring, because
its tilt is one. Its valuation, restricted to `R`, is the required `v`.

## Main results

* `TauCeti.Perfectoid.exists_valuation_preTilt_isEquiv`: the lifting theorem.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §6, proof of Corollary 6.7.
* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, Proposition 2.1.9.
-/

public section

open Ideal WittVector

namespace TauCeti.Perfectoid

open RelativeTilting IsIntegralPerfectoid

universe u

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [IsIntegralPerfectoid p R]
  [Fact ¬IsUnit (p : R)] {ξ : WittVector p (PreTilt R p)}
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private theorem valuation_algebraMap_le_iff {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
    {a b : O} : ValuationRing.valuation O (FractionRing O) (algebraMap O _ a) ≤
      ValuationRing.valuation O (FractionRing O) (algebraMap O _ b) ↔ b ∣ a :=
  Valuation.Integers.le_iff_dvd
    { hom_inj := IsFractionRing.injective O (FractionRing O)
      map_le_one := fun x ↦ (ValuationRing.mem_integer_iff O _ _).mpr ⟨x, rfl⟩
      exists_of_le_one := fun {_} h ↦ (ValuationRing.mem_integer_iff O _ _).mp h }

/-- The lifting theorem for a valuation that is divisibility in a complete perfect valuation
ring over the tilt. -/
private theorem exists_valuation_of_dvd_iff (hξ : RingHom.ker (fontaineTheta R p) = span {ξ})
    (w : Valuation (PreTilt R p) Γ₀) (S : Type u) [CommRing S] [IsDomain S] [PreValuationRing S]
    [PerfectRing S p] [Algebra (PreTilt R p) S]
    [IsAdicComplete (span {algebraMap (PreTilt R p) S (ξ.coeff 0)}) S]
    (hdvd : ∀ x y, algebraMap (PreTilt R p) S x ∣ algebraMap _ S y ↔ w y ≤ w x)
    (hex : ∀ s : S, s ≠ 0 → ∃ x, w x ≠ 0 ∧ s ∣ algebraMap (PreTilt R p) S x) :
    ∃ (Γ : Type u) (_ : LinearOrderedCommGroupWithZero Γ) (v : Valuation R Γ)
      (hv : ∀ b : R, v b ≠ 0 → ∃ n : ℕ, ∀ c : R, v ((p : R) ^ n * c) < v b),
      (∀ a, v a ≤ 1) ∧ (v.preTilt hv).IsEquiv w ∧
        ∀ a, v a ≠ 0 → ∃ x : PreTilt R p, w x ≠ 0 ∧ v x.untilt ≤ v a := by
  let T : CompletePerfectAlg.{u, u} p (ξ.coeff 0) := ⟨CommAlgCat.of _ S, ‹_›, ‹_›⟩
  have : Nontrivial T.obj := inferInstanceAs (Nontrivial S)
  let O := ((untilt hξ).obj T).obj
  have : IsIntegralPerfectoid p O := ((untilt hξ).obj T).property
  have : Nontrivial O := inferInstanceAs (Nontrivial ((untilt hξ).obj T).obj)
  let e : S ≃+* PreTilt O p := equivPreTiltUntilt T hξ
  have he (x : PreTilt R p) : e (algebraMap _ S x) = PreTilt.map p (algebraMap R O) x :=
    equivPreTiltUntilt_algebraMap T hξ x
  have : IsDomain (PreTilt O p) := e.symm.toMulEquiv.isDomain S
  have : PreValuationRing (PreTilt O p) := e.surjective.preValuationRing (e : S →ₙ* PreTilt O p)
  have : ValuationRing (PreTilt O p) := { }
  have : IsDomain O := isDomain_of_valuationRing_preTilt p
  have : ValuationRing O := valuationRing_of_preValuationRing_preTilt p
  let v := (ValuationRing.valuation O (FractionRing O)).comap
    ((algebraMap O (FractionRing O)).comp (algebraMap R O))
  have hvle (a b : R) : v a ≤ v b ↔ algebraMap R O b ∣ algebraMap R O a :=
    valuation_algebraMap_le_iff
  have hv0 {a : R} (ha : v a ≠ 0) : algebraMap R O a ≠ 0 := fun h ↦ ha (by simp [v, h])
  have huntilt (x : PreTilt R p) :
      algebraMap R O x.untilt = (e (algebraMap _ S x)).untilt := by
    rw [he, PreTilt.untilt_natural]
  have hv (b : R) (hb : v b ≠ 0) : ∃ n : ℕ, ∀ c : R, v ((p : R) ^ n * c) < v b := by
    by_contra! h
    refine hv0 hb (IsHausdorff.haus (I := span {(p : O)}) inferInstance _ fun n ↦ ?_)
    obtain ⟨c, hc⟩ := h n
    rw [SModEq.zero, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton]
    refine dvd_trans ⟨algebraMap R O c, ?_⟩ ((hvle _ _).mp hc)
    simp
  refine ⟨_, inferInstance, v, hv, fun a ↦ ?_, fun x y ↦ ?_, fun a ha ↦ ?_⟩
  · rw [← map_one v, hvle, map_one]
    exact one_dvd _
  · rw [Valuation.preTilt_apply, Valuation.preTilt_apply, hvle, huntilt, huntilt,
      PreTilt.untilt_dvd_untilt_iff, map_dvd_iff, hdvd]
  · obtain ⟨b, hb⟩ := exists_associated_untilt_of_preValuationRing_preTilt (p := p)
      (algebraMap R O a)
    obtain ⟨s, rfl⟩ := e.surjective b
    obtain ⟨x, hx, hsx⟩ := hex s fun h ↦ hv0 ha (by simpa [h, PreTilt.untilt_zero] using hb)
    refine ⟨x, hx, (hvle _ _).mpr ?_⟩
    rw [huntilt]
    exact hb.dvd.trans (PreTilt.untilt_dvd_untilt_iff.mpr (map_dvd e hsx))

/-- The residue field of the support of a valuation on a perfect ring of characteristic `p`: a
perfect field with a valuation inducing the given one, all of whose elements are fractions. -/
private theorem exists_perfect_field {A : Type u} [CommRing A] [CharP A p] [PerfectRing A p]
    (w : Valuation A Γ₀) :
    ∃ (K : Type u) (_ : Field K) (_ : CharP K p) (_ : PerfectRing K p) (f : A →+* K)
      (wK : Valuation K Γ₀), (∀ x, wK (f x) = w x) ∧
        ∀ z, ∃ x y, w y ≠ 0 ∧ z * f y = f x := by
  have hrad : w.supp.IsRadical := (inferInstance : w.supp.IsPrime).isRadical
  have : CharP (A ⧸ w.supp) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
      rw [← map_natCast (Ideal.Quotient.mk w.supp), CharP.cast_eq_zero, map_zero])
  have : PerfectRing (A ⧸ w.supp) p := hrad.perfectRing_quotient p
  let K := FractionRing (A ⧸ w.supp)
  have : CharP K p :=
    charP_of_injective_ringHom (IsFractionRing.injective (A ⧸ w.supp) K) p
  have : PerfectRing K p := IsFractionRing.perfectRing (A ⧸ w.supp) p
  let q := w.onQuot le_rfl
  have hq (x : A) : q (Ideal.Quotient.mk _ x) = w x := rfl
  have hS : nonZeroDivisors (A ⧸ w.supp) ≤ q.supp.primeCompl := by
    rintro x hx h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact nonZeroDivisors.ne_zero hx (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  refine ⟨K, inferInstance, ‹_›, ‹_›, (algebraMap (A ⧸ w.supp) K).comp (Ideal.Quotient.mk w.supp),
    q.extendToLocalization hS K, fun x ↦ ?_, fun z ↦ ?_⟩
  · rw [RingHom.comp_apply, Valuation.extendToLocalization_apply_map_apply, hq]
  · obtain ⟨⟨x, y, hy⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (A ⧸ w.supp)) z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨x, y, hS hy, h⟩

private theorem perfectRing_valuationSubring {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (v : Valuation K Γ₀) : PerfectRing v.valuationSubring p := by
  have : CharP v.valuationSubring p :=
    v.valuationSubring.subtype.charP Subtype.val_injective p
  refine PerfectRing.ofSurjective _ p fun x ↦ ?_
  obtain ⟨y, hy⟩ := surjective_frobenius K p x
  have hle : v y ^ p ≤ 1 := by
    rw [← map_pow, ← frobenius_def, hy]
    exact (v.mem_valuationSubring_iff _).mp x.property
  exact ⟨⟨y, (v.mem_valuationSubring_iff _).mpr
    ((pow_le_one_iff (Fact.out : p.Prime).ne_zero).mp hle)⟩, Subtype.ext hy⟩

private theorem valuationSubring_dvd_iff {K : Type*} [Field K] (v : Valuation K Γ₀)
    {x y : v.valuationSubring} : x ∣ y ↔ v y ≤ v x :=
  (Valuation.Integers.le_iff_dvd (O := v.valuationSubring)
    { hom_inj := Subtype.val_injective
      map_le_one := fun x ↦ (v.mem_valuationSubring_iff _).mp x.property
      exists_of_le_one := fun {z} h ↦ ⟨⟨z, (v.mem_valuationSubring_iff _).mpr h⟩, rfl⟩ }).symm

/-- **Valuations lift from the tilt.** Let `R` be an integral perfectoid ring, `ξ` a generator of
the kernel of `θ : W(R♭) → R`, and `w ≤ 1` a valuation on `R♭` such that the powers of `ξ₀` tend to
zero for `w`. Then there is a valuation `v ≤ 1` on `R` whose tilt `v♭ = v ∘ ♯` is equivalent to
`w`. Every nonzero value of `v` is bounded below by a nonzero value at an element `x♯`. -/
theorem exists_valuation_preTilt_isEquiv (hξ : RingHom.ker (fontaineTheta R p) = span {ξ})
    (w : Valuation (PreTilt R p) Γ₀) (hw : ∀ x, w x ≤ 1)
    (hw' : ∀ x, w x ≠ 0 → ∃ n : ℕ, w (ξ.coeff 0) ^ n < w x) :
    ∃ (Γ : Type u) (_ : LinearOrderedCommGroupWithZero Γ) (v : Valuation R Γ)
      (hv : ∀ b : R, v b ≠ 0 → ∃ n : ℕ, ∀ c : R, v ((p : R) ^ n * c) < v b),
      (∀ a, v a ≤ 1) ∧ (v.preTilt hv).IsEquiv w ∧
        ∀ a, v a ≠ 0 → ∃ x : PreTilt R p, w x ≠ 0 ∧ v x.untilt ≤ v a := by
  obtain ⟨K, _, _, _, f, wK, hf, hfrac⟩ := exists_perfect_field (p := p) w
  let V := wK.valuationSubring
  have : PerfectRing V p := perfectRing_valuationSubring wK
  have : CharP V p := V.subtype.charP Subtype.val_injective p
  let g : PreTilt R p →+* V :=
    f.codRestrict V fun x ↦ (wK.mem_valuationSubring_iff _).mpr ((hf x).trans_le (hw x))
  have hg (x y : PreTilt R p) : g x ∣ g y ↔ w y ≤ w x := by
    rw [valuationSubring_dvd_iff, ← hf, ← hf]
    rfl
  -- every nonzero element of `V` divides an element of `R♭` with nonzero value
  have hV (z : V) (hz : z ≠ 0) : ∃ x, w x ≠ 0 ∧ z ∣ g x := by
    obtain ⟨x, y, hy, hxy⟩ := hfrac z
    have hzx : z * g y = g x := Subtype.ext hxy
    refine ⟨x, fun hx ↦ hz ?_, ⟨g y, hzx.symm⟩⟩
    have h0 : wK z * w y = 0 := by rw [← hf y, ← map_mul, hxy, hf, hx]
    exact Subtype.ext (wK.zero_iff.mp ((mul_eq_zero.mp h0).resolve_right hy))
  let t := g (ξ.coeff 0)
  have ht (z : V) (hz : z ≠ 0) : ∃ n, z ∣ t ^ n ∧ ¬t ^ n ∣ z := by
    obtain ⟨x, hx, hzx⟩ := hV z hz
    obtain ⟨n, hn⟩ := hw' x hx
    have hxt : ¬g (ξ.coeff 0 ^ n) ∣ g x := by rwa [hg, map_pow, not_le]
    rw [map_pow] at hxt
    refine ⟨n, hzx.trans ?_, fun h ↦ hxt (h.trans hzx)⟩
    rw [← map_pow, hg, map_pow]
    exact hn.le
  let S := AdicCompletion (span {t}) V
  have hinj : Function.Injective (algebraMap V S) := (injective_iff_map_eq_zero _).mpr fun b hb ↦ by
    by_contra h
    obtain ⟨n, -, hn⟩ := ht b h
    exact hn (AdicCompletion.algebraMap_pow_dvd_algebraMap_iff.mp (hb ▸ dvd_zero _))
  have hS {a b : V} : algebraMap V S a ∣ algebraMap V S b ↔ a ∣ b := by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [map_zero, zero_dvd_iff, zero_dvd_iff, map_eq_zero_iff _ hinj]
    · exact AdicCompletion.algebraMap_dvd_algebraMap_iff ((ht a ha).imp fun _ ↦ And.left)
  have : Nontrivial S := hinj.nontrivial
  have : PerfectRing S p := AdicCompletion.perfectRing_span_singleton p
  have : IsReduced S := AdicCompletion.isReduced_span_singleton p
  have : NoZeroDivisors S := ⟨fun {x y} hxy ↦ by
    obtain ⟨c, hc | hc⟩ := PreValuationRing.cond x y
    · exact .inr (IsReduced.eq_zero y ⟨2, by linear_combination c * hxy - y * hc⟩)
    · exact .inl (IsReduced.eq_zero x ⟨2, by linear_combination c * hxy - x * hc⟩)⟩
  have : IsDomain S := NoZeroDivisors.to_isDomain S
  let _ : Algebra (PreTilt R p) S := ((algebraMap V S).comp g).toAlgebra
  have : IsAdicComplete (span {algebraMap (PreTilt R p) S (ξ.coeff 0)}) S :=
    AdicCompletion.isAdicComplete_span_algebraMap t
  refine exists_valuation_of_dvd_iff hξ w S (fun x y ↦ hS.trans (hg x y)) fun s hs ↦ ?_
  obtain ⟨a, ha⟩ := AdicCompletion.exists_associated_algebraMap hs
  obtain ⟨x, hx, hax⟩ := hV a fun h ↦ hs (by simpa [h] using ha.symm)
  exact ⟨x, hx, ha.symm.dvd.trans (map_dvd (algebraMap V S) hax)⟩

end TauCeti.Perfectoid
