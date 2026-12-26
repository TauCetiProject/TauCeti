/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Valuation
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.AdicCompletion.SpanSingleton
import TauCeti.RingTheory.Perfectoid.Integral.RelativeTilting
import TauCeti.RingTheory.Perfectoid.Integral.ValuationRing
import TauCeti.RingTheory.Valuation.Integral.Basic
import TauCeti.RingTheory.Valuation.ResidueField
import TauCeti.FieldTheory.Perfect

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
    (ValuationRing.integers O (FractionRing O)).le_iff_dvd
  have hv0 {a : R} (ha : v a ≠ 0) : algebraMap R O a ≠ 0 := fun h ↦ ha (by simp [v, h])
  have huntilt (x : PreTilt R p) :
      algebraMap R O x.untilt = (e (algebraMap _ S x)).untilt := by
    rw [he, PreTilt.untilt_natural]
  have hv (b : R) (hb : v b ≠ 0) : ∃ n : ℕ, ∀ c : R, v ((p : R) ^ n * c) < v b := by
    by_contra! h
    refine hv0 hb (IsHausdorff.eq_zero_of_forall_pow_dvd (p : O) fun n ↦ ?_)
    obtain ⟨c, hc⟩ := h n
    exact dvd_trans ⟨algebraMap R O c, by simp⟩ ((hvle _ _).mp hc)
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

/-- The residue field of the support of a valuation on a perfect ring of characteristic `p` is
perfect. -/
private theorem perfectRing_residueField_supp {A : Type*} [CommRing A] [CharP A p] [PerfectRing A p]
    (w : Valuation A Γ₀) : PerfectRing w.supp.ResidueField p := by
  have : CharP (A ⧸ w.supp) p := charP_of_ringHom_of_prime (Ideal.Quotient.mk w.supp) p
  have : PerfectRing (A ⧸ w.supp) p :=
    (inferInstance : w.supp.IsPrime).isRadical.perfectRing_quotient p
  exact IsFractionRing.perfectRing (A ⧸ w.supp) p

/-- Every element of the residue field of the support of a valuation `w` is a fraction `f x / f y`
with `w y ≠ 0`. -/
private theorem exists_mul_algebraMap_residueField_supp {A : Type*} [CommRing A]
    (w : Valuation A Γ₀) (z : w.supp.ResidueField) :
    ∃ x y, w y ≠ 0 ∧ z * algebraMap A _ y = algebraMap A _ x := by
  obtain ⟨⟨x, y, hy⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (A ⧸ w.supp)) z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨x, y, w.onQuot_ne_zero rfl (nonZeroDivisors.ne_zero hy), h⟩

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
  let f := algebraMap (PreTilt R p) w.supp.ResidueField
  let wK := w.residueFieldValuation rfl
  have hf (x : PreTilt R p) : wK (f x) = w x := w.residueFieldValuation_algebraMap rfl x
  have : CharP w.supp.ResidueField p := charP_of_ringHom_of_prime f p
  have : PerfectRing w.supp.ResidueField p := perfectRing_residueField_supp w
  let V := wK.valuationSubring
  have : CharP V p := V.subtype.charP Subtype.val_injective p
  have : PerfectRing V p := inferInstanceAs (PerfectRing wK.integer p)
  let g : PreTilt R p →+* V :=
    f.codRestrict V fun x ↦ (wK.mem_valuationSubring_iff _).mpr ((hf x).trans_le (hw x))
  have hg (x y : PreTilt R p) : g x ∣ g y ↔ w y ≤ w x := by
    rw [← hf, ← hf]
    exact (Valuation.valuationSubring.integers wK).dvd_iff_le
  -- every nonzero element of `V` divides an element of `R♭` with nonzero value
  have hV (z : V) (hz : z ≠ 0) : ∃ x, w x ≠ 0 ∧ z ∣ g x := by
    obtain ⟨x, y, hy, hxy⟩ := exists_mul_algebraMap_residueField_supp w z
    refine ⟨x, fun hx ↦ hz ?_, ⟨g y, Subtype.ext hxy.symm⟩⟩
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
  have hinj : Function.Injective (algebraMap V S) := (injective_iff_map_eq_zero _).mpr fun b hb ↦
    of_not_not fun h ↦ (ht b h).elim fun _ hn ↦
      hn.2 (AdicCompletion.algebraMap_pow_dvd_algebraMap_iff.mp (hb ▸ dvd_zero _))
  have hS {a b : V} : algebraMap V S a ∣ algebraMap V S b ↔ a ∣ b := by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [map_zero, zero_dvd_iff, zero_dvd_iff, map_eq_zero_iff _ hinj]
    · exact AdicCompletion.algebraMap_dvd_algebraMap_iff ((ht a ha).imp fun _ ↦ And.left)
  have : Nontrivial S := hinj.nontrivial
  have : PerfectRing S p := AdicCompletion.perfectRing_span_singleton p
  have : IsReduced S := AdicCompletion.isReduced_span_singleton p
  have : (⊥ : Ideal S).IsPrime := by
    rw [← (RingHom.injective_iff_ker_eq_bot (RingHom.id S)).mp Function.injective_id]
    exact RingHom.ker_isPrime_of_dvd_total _ (PreValuationRing.iff_dvd_total.mp inferInstance).total
  have : IsDomain S := .of_bot_isPrime S
  let _ : Algebra (PreTilt R p) S := ((algebraMap V S).comp g).toAlgebra
  have : IsAdicComplete (span {algebraMap (PreTilt R p) S (ξ.coeff 0)}) S :=
    AdicCompletion.isAdicComplete_span_algebraMap t
  refine exists_valuation_of_dvd_iff hξ w S (fun x y ↦ hS.trans (hg x y)) fun s hs ↦ ?_
  obtain ⟨a, ha⟩ := AdicCompletion.exists_associated_algebraMap hs
  obtain ⟨x, hx, hax⟩ := hV a fun h ↦ hs (by simpa [h] using ha.symm)
  exact ⟨x, hx, ha.symm.dvd.trans (map_dvd (algebraMap V S) hax)⟩

end TauCeti.Perfectoid
