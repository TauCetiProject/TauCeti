/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Taylor.Equalizer
public import TauCeti.RingTheory.PowerSeries.WeightIdeal
import TauCeti.RingTheory.AdicCompletion.AdjoinRoot
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Approximation
import TauCeti.RingTheory.Polynomial.Cyclotomic.PadicHabiroRing

/-!
# Local description of the Taylor equalizer, and approximation

Let `(A, R)` be a pair of a perfectly covered `Λ`-ring and an étale algebra. The gluing equations of
its Taylor equalizer (`TauCeti.EtaleLambdaPair.taylorEqualizer`) relate the components of orders `m`
and `p m`, whose coefficients lie in different rings: the twists `R^(m)` and `R^(p m)`. This file
rewrites the equations at a prime `p` over a single ring for each chain `d, p d, p ^ 2 d, …` with
`p ∤ d`.

For `m = p ^ v d` the iterated twist Frobenius is a homomorphism `R^(m) → (R^(d))^_p`. Applied to
the coefficients it gives the *local Taylor map* `R^(m)[ζ_m]⟦q - ζ_m⟧ → (R^(d))^_p[ζ_m]⟦q - ζ_m⟧`
(`TauCeti.EtaleLambdaPair.taylorLocal`). A family belongs to the Taylor equalizer exactly when for
all `p` and `d` the images of its components along the chain are the Taylor expansions of one
element of the completion of `(R^(d))^_p[q]` at all cyclotomic polynomials
(`TauCeti.EtaleLambdaPair.mem_taylorEqualizer_iff_exists_taylorAt`). That element can be chosen to
vanish at all orders outside the chain.

The equations at different primes are independent to finite precision. Let `m (k + 1)` be the weight
of the coefficient of degree `k` in order `m`. A family agrees up to weight `N` with an element of
the Taylor equalizer exactly when it satisfies the local condition up to weight `N` for all `p` and
`d` (`TauCeti.EtaleLambdaPair.exists_mem_taylorEqualizer_sub_mem_weightIdeal_iff`). So one can
construct elements of the Taylor equalizer with prescribed coefficients of small weight.

## Main definitions

* `TauCeti.EtaleLambdaPair.taylorLocalCoeff`, `TauCeti.EtaleLambdaPair.taylorLocal`: the local
  Taylor map, on the coefficients and on power series.

## Main results

* `TauCeti.EtaleLambdaPair.taylorLocal_taylorFactorMap`: naturality of the local Taylor map.
* `TauCeti.EtaleLambdaPair.mem_taylorEqualizer_iff_exists_taylorAt`: the local description.
* `TauCeti.EtaleLambdaPair.exists_taylorAt_eq_taylorLocal`: the local elements can be chosen to
  vanish outside the chain.
* `TauCeti.EtaleLambdaPair.exists_mem_taylorEqualizer_sub_mem_weightIdeal_iff`: approximation up to
  weight `N`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §2.11 and Lemma 2.12,
  pp. 17–18, for the gluing equations.
* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), Proposition 5.3, p. 65, for the untwisted gluing equations over `ℤ`.
-/

public section

noncomputable section

open CategoryTheory Ideal Polynomial

universe u

namespace TauCeti.EtaleLambdaPair

variable (P : EtaleLambdaPair.{u, u})

variable (p : ℕ) [hp : Fact p.Prime] {d m n : ℕ+} {v : ℕ}

/-- For `m = p ^ v * d`, the homomorphism `R^(m)[X]/(Φ_m) → (R^(d))^_p[X]/(Φ_m)` which fixes the
class of `X`, and is the iterated twist Frobenius `R^(m) → (R^(d))^_p` on the coefficients. -/
def taylorLocalCoeff (h : (m : ℕ) = p ^ v * d) : AdjoinRoot (cyclotomic (m : ℕ) (P.Twist m)) →+*
    AdjoinRoot (cyclotomic (m : ℕ) (P.TwistCompletion p d)) :=
  AdjoinRoot.map
    ((P.twistFrobeniusEquiv p h : P.TwistCompletion p m →+* P.TwistCompletion p d).comp
      (algebraMap (P.Twist m) (P.TwistCompletion p m))) _ _ (map_cyclotomic (m : ℕ) _).symm.dvd

/-- **The local Taylor map** for `m = p ^ v * d`: the ring homomorphism
`T_m = R^(m)[ζ_m]⟦q - ζ_m⟧ → (R^(d))^_p[ζ_m]⟦q - ζ_m⟧` which applies the iterated twist Frobenius
`R^(m) → (R^(d))^_p` to the coefficients. -/
def taylorLocal (h : (m : ℕ) = p ^ v * d) :
    P.TaylorFactor m →+* PowerSeries (AdjoinRoot (cyclotomic (m : ℕ) (P.TwistCompletion p d))) :=
  PowerSeries.map (P.taylorLocalCoeff p h)

variable {P}

@[simp]
theorem taylorLocalCoeff_of (h : (m : ℕ) = p ^ v * d) (x : P.Twist m) :
    P.taylorLocalCoeff p h (AdjoinRoot.of _ x) =
      AdjoinRoot.of _ (P.twistFrobeniusEquiv p h (algebraMap (P.Twist m) _ x)) :=
  AdjoinRoot.map_of _ _ _ _ _

@[simp]
theorem taylorLocalCoeff_root (h : (m : ℕ) = p ^ v * d) :
    P.taylorLocalCoeff p h (AdjoinRoot.root _) = AdjoinRoot.root _ :=
  AdjoinRoot.map_root _ _ _ _

@[simp]
theorem coeff_taylorLocal (h : (m : ℕ) = p ^ v * d) (f : P.TaylorFactor m) (k : ℕ) :
    PowerSeries.coeff k (P.taylorLocal p h f) =
      P.taylorLocalCoeff p h (PowerSeries.coeff k f) :=
  PowerSeries.coeff_map _ _ _

theorem taylorLocal_apply (h : (m : ℕ) = p ^ v * d) (f : P.TaylorFactor m) :
    P.taylorLocal p h f = PowerSeries.map (P.taylorLocalCoeff p h) f :=
  (rfl)

@[simp]
theorem taylorLocal_C (h : (m : ℕ) = p ^ v * d)
    (x : AdjoinRoot (cyclotomic (m : ℕ) (P.Twist m))) :
    P.taylorLocal p h (PowerSeries.C x) = PowerSeries.C (P.taylorLocalCoeff p h x) := by
  rw [taylorLocal_apply, PowerSeries.map_C]

@[simp]
theorem taylorLocal_X (h : (m : ℕ) = p ^ v * d) :
    P.taylorLocal p h PowerSeries.X = PowerSeries.X := by
  rw [taylorLocal_apply, PowerSeries.map_X]

/-- The map of coefficients `R^(m)[X]/(Φ_m) → (R^(d))^_p[X]/(Φ_m)` is natural in the pair. -/
@[simp]
theorem taylorLocalCoeff_map {Q : EtaleLambdaPair.{u, u}} (φ : P ⟶ Q) (h : (m : ℕ) = p ^ v * d)
    (x : AdjoinRoot (cyclotomic (m : ℕ) (P.Twist m))) :
    Q.taylorLocalCoeff p h
        (AdjoinRoot.map (twistMap φ m) _ _ (map_cyclotomic (m : ℕ) _).symm.dvd x) =
      AdjoinRoot.map (twistCompletionMap φ p d) _ _ (map_cyclotomic (m : ℕ) _).symm.dvd
        (P.taylorLocalCoeff p h x) := by
  have key : (Q.taylorLocalCoeff p h).comp
      (AdjoinRoot.map (twistMap φ m) _ _ (map_cyclotomic (m : ℕ) _).symm.dvd) =
        (AdjoinRoot.map (twistCompletionMap φ p d) _ _ (map_cyclotomic (m : ℕ) _).symm.dvd).comp
          (P.taylorLocalCoeff p h) :=
    AdjoinRoot.ringHom_ext (RingHom.ext fun x ↦ by simp [← twistFrobeniusEquiv_twistCompletionMap])
      (by simp)
  exact RingHom.congr_fun key x

/-- **Naturality of the local Taylor map** in the pair. -/
@[simp]
theorem taylorLocal_taylorFactorMap {Q : EtaleLambdaPair.{u, u}} (φ : P ⟶ Q)
    (h : (m : ℕ) = p ^ v * d) (f : P.TaylorFactor m) :
    Q.taylorLocal p h (taylorFactorMap φ m f) =
      PowerSeries.map (AdjoinRoot.map (twistCompletionMap φ p d) _ _
        (map_cyclotomic (m : ℕ) _).symm.dvd) (P.taylorLocal p h f) := by
  ext k
  rw [coeff_taylorLocal, taylorFactorMap_apply, PowerSeries.coeff_map, taylorLocalCoeff_map,
    PowerSeries.coeff_map, coeff_taylorLocal]

/-- The local Taylor map does not depend on the way in which `m` is written as `p ^ v * d`. -/
private theorem taylorLocal_congr {w : ℕ} (h : (m : ℕ) = p ^ v * d) (h' : (m : ℕ) = p ^ w * d)
    (f : P.TaylorFactor m) : P.taylorLocal p h f = P.taylorLocal p h' f := by
  obtain rfl : v = w := Nat.pow_right_injective hp.out.two_le
    (Nat.eq_of_mul_eq_mul_right d.pos (h.symm.trans h'))
  rfl

/-- The gluing equation on an edge `m → n = p * m`, over `(R^(m))^_p`, is the untwisted equation
for the images of the two components under the local Taylor maps. -/
private theorem taylorExtend_eq_taylorFrobenius_iff_taylorLocal (h : (m : ℕ) = p ^ v * d)
    (hn : (n : ℕ) = p * m) (hn' : (n : ℕ) = p ^ (v + 1) * d) {f : P.TaylorFactor m}
    {g : P.TaylorFactor n} :
    P.taylorExtend p hn f = P.taylorFrobenius p hn g ↔
      cyclotomicReexpand (P.TwistCompletion p d) p hn (P.taylorLocal p h f) =
        P.taylorLocal p hn' g := by
  let e : P.TwistCompletion p m →+* P.TwistCompletion p d := P.twistFrobeniusEquiv p h
  have he : Function.Injective e := (P.twistFrobeniusEquiv p h).injective
  have hcomp : e.comp (RingHomClass.toRingHom (P.twistFrobenius p hn)) =
      (P.twistFrobeniusEquiv p hn' : P.TwistCompletion p n →+* P.TwistCompletion p d).comp
        (algebraMap (P.Twist n) (P.TwistCompletion p n)) :=
    RingHom.ext fun x ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe,
        ← twistFrobeniusEquiv_algebraMap p hn (by rw [hn, pow_one])]
      exact twistFrobeniusEquiv_twistFrobeniusEquiv p h _ hn' _
  rw [taylorExtend_eq_taylorFrobenius_iff, ← (PowerSeries.map_injective _
    (AdjoinRoot.map_injective he (cyclotomic.monic _ _)
      (map_cyclotomic (n : ℕ) _).symm)).eq_iff, map_cyclotomicReexpand, taylorLocal_apply,
    taylorLocal_apply, taylorLocalCoeff, taylorLocalCoeff]
  simp only [← RingHom.comp_apply, ← PowerSeries.map_comp, AdjoinRoot.map_comp_map, hcomp, e]

/-- For an element `f` of the Taylor equalizer, a prime `p` and an order `d` prime to `p`, the
images of the components of orders `m = p ^ v * d` under the local Taylor maps are the Taylor
expansions of an element of the full cyclotomic completion of `(R^(d))^_p[q]` which vanishes at all
other orders. -/
theorem exists_taylorAt_eq_taylorLocal {f : ∀ n : ℕ+, P.TaylorFactor n} (hf : f ∈ P.taylorEqualizer)
    (hd : ¬p ∣ (d : ℕ)) : ∃ x : CycloCompletion (P.TwistCompletion p d) {n | 0 < n},
      (∀ (v : ℕ) (m : ℕ+) (h : (m : ℕ) = p ^ v * d),
        CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic (P.TwistCompletion p d)
          (P.TwistCompletion p d) m) x = P.taylorLocal p h (f m)) ∧
      ∀ m : ℕ+, (¬∃ v, (m : ℕ) = p ^ v * d) →
        CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic (P.TwistCompletion p d)
          (P.TwistCompletion p d) m) x = 0 := by
  classical
  obtain ⟨x, hx⟩ := exists_taylorAt_eq_of_chain hd
    (fun m ↦ if h : ∃ v, (m : ℕ) = p ^ v * d then P.taylorLocal p h.choose_spec (f m) else 0)
    fun v m n h hn ↦ by
      have hm : ∃ v, (m : ℕ) = p ^ v * d := ⟨v, h⟩
      have hn' : ∃ v, (n : ℕ) = p ^ v * d := (exists_eq_pow_mul_iff hd hn).2 hm
      have hs : (n : ℕ) = p ^ (hm.choose + 1) * d := by
        rw [hn, pow_succ', mul_assoc, ← hm.choose_spec]
      rw [dite_eq_left hm, dite_eq_left hn',
        (taylorExtend_eq_taylorFrobenius_iff_taylorLocal p hm.choose_spec hn hs).1
          (mem_taylorEqualizer_iff.1 hf p hn)]
      exact taylorLocal_congr p _ _ _
  refine ⟨x, fun v m h ↦ ((hx m).1 ⟨v, h⟩).trans ?_, fun m ↦ (hx m).2⟩
  rw [dite_eq_left (⟨v, h⟩ : ∃ v, (m : ℕ) = p ^ v * d)]
  exact taylorLocal_congr p _ _ _

/-- **Local description of the Taylor equalizer.** A family `(f_m)` belongs to the Taylor equalizer
exactly when for every prime `p` and every order `d` prime to `p` the images of its components of
orders `m = p ^ v * d` under the local Taylor maps are the Taylor expansions of one element of the
full cyclotomic completion of `(R^(d))^_p[q]`. -/
theorem mem_taylorEqualizer_iff_exists_taylorAt {f : ∀ n : ℕ+, P.TaylorFactor n} :
    f ∈ P.taylorEqualizer ↔ ∀ (p : ℕ) [Fact p.Prime] (d : ℕ+), ¬p ∣ (d : ℕ) →
      ∃ x : CycloCompletion (P.TwistCompletion p d) {n | 0 < n},
        ∀ (v : ℕ) (m : ℕ+) (h : (m : ℕ) = p ^ v * d),
          CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic _ _ m) x =
            P.taylorLocal p h (f m) := by
  refine ⟨fun hf p _ d hd ↦ (exists_taylorAt_eq_taylorLocal p hf hd).imp fun _ ↦ And.left,
    fun hf ↦ mem_taylorEqualizer_iff.2 fun p hp m n hn ↦ ?_⟩
  obtain ⟨v, d, hd, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd m.ne_zero p hp.out.ne_one
  lift d to ℕ+ using Nat.pos_of_ne_zero fun h0 ↦ m.ne_zero (by rw [h, h0, mul_zero])
  obtain ⟨x, hx⟩ := hf p d hd
  have hn' : (n : ℕ) = p ^ (v + 1) * d := by rw [hn, h, pow_succ', mul_assoc]
  rw [taylorExtend_eq_taylorFrobenius_iff_taylorLocal p h hn hn', ← hx, ← hx]
  exact cyclotomicReexpand_taylorAt p hn m.pos n.pos x

/-- Let `n` be a nonzero integer. For every prime `p` write `m = p ^ v * d` with `p ∤ d`, and take
an element of `(R^(d))^_p[X]/(Φ_m)`. Some element of `R^(m)[X]/(Φ_m)` is congruent modulo `n` to all
of these, under the iterated twist Frobenius maps. -/
private theorem exists_forall_natCast_dvd_sub_taylorLocalCoeff (m : ℕ+) {n : ℕ} (hn : n ≠ 0)
    (z : ∀ i : Σ p : Nat.Primes, {d : ℕ+ // ¬(p : ℕ) ∣ (d : ℕ)},
      AdjoinRoot (cyclotomic (m : ℕ) (P.TwistCompletion i.1 i.2))) :
    ∃ a : AdjoinRoot (cyclotomic (m : ℕ) (P.Twist m)), ∀ i [Fact (i.1 : ℕ).Prime] (v : ℕ)
      (h : (m : ℕ) = (i.1 : ℕ) ^ v * (i.2 : ℕ+)),
        (n : AdjoinRoot (cyclotomic (m : ℕ) (P.TwistCompletion i.1 i.2))) ∣
          z i - P.taylorLocalCoeff i.1 h a := by
  have hd (p : Nat.Primes) : ∃ (d : ℕ+) (v : ℕ),
      ¬(p : ℕ) ∣ (d : ℕ) ∧ (m : ℕ) = (p : ℕ) ^ v * d := by
    obtain ⟨v, d, hd, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd m.ne_zero p p.property.ne_one
    lift d to ℕ+ using Nat.pos_of_ne_zero fun h0 ↦ m.ne_zero (by rw [h, h0, mul_zero])
    exact ⟨d, v, hd, h⟩
  choose d v hd hm using hd
  have hfact (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩
  -- The iterated twist Frobenius maps are surjective on completions.
  obtain ⟨a, ha⟩ := AdjoinRoot.exists_forall_natCast_dvd_sub_map
    (f := cyclotomic (m : ℕ) (P.Twist m)) (fun p ↦ (P.twistFrobeniusEquiv p (hm p)).surjective)
    (σ := fun p ↦ (P.twistFrobeniusEquiv p (hm p) : P.TwistCompletion p m →+*
      P.TwistCompletion p (d p))) (fun p ↦ (map_cyclotomic (m : ℕ) _).symm) hn
    fun p ↦ z ⟨p, d p, hd p⟩
  refine ⟨a, fun ⟨p, d', hd'⟩ _ w h ↦ ?_⟩
  obtain rfl : d p = d' := PNat.eq <| by
    rw [← Nat.ordCompl_pow_mul_of_not_dvd (v p) p.property (hd p), ← hm, h,
      Nat.ordCompl_pow_mul_of_not_dvd w p.property hd']
  obtain rfl : v p = w := Nat.pow_right_injective p.property.two_le
    (Nat.eq_of_mul_eq_mul_right (d p).pos ((hm p).symm.trans h))
  exact ha p

/-- **Approximation in the Taylor equalizer.** A family `f` is congruent, up to weight `N`, to an
element of the Taylor equalizer exactly when this holds locally: for every prime `p` and every order
`d` prime to `p`, the coefficients of weight less than `N` of the images of its components of orders
`m = p ^ v * d` under the local Taylor maps are those of the Taylor expansions of one element of the
full cyclotomic completion of `(R^(d))^_p[q]`. -/
theorem exists_mem_taylorEqualizer_sub_mem_weightIdeal_iff {N : ℕ}
    {f : ∀ n : ℕ+, P.TaylorFactor n} :
    (∃ g ∈ P.taylorEqualizer, g - f ∈ PowerSeries.weightIdeal _ N) ↔
      ∀ (p : ℕ) [Fact p.Prime] (d : ℕ+), ¬p ∣ (d : ℕ) →
        ∃ x : CycloCompletion (P.TwistCompletion p d) {n | 0 < n},
          ∀ (v : ℕ) (m : ℕ+) (h : (m : ℕ) = p ^ v * d) (k : ℕ), (m : ℕ) * (k + 1) < N →
            PowerSeries.coeff k (P.taylorLocal p h (f m)) = PowerSeries.coeff k
              (CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic _ _ m) x) := by
  refine ⟨fun ⟨g, hg, hgf⟩ p _ d hd ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨x, hx⟩ := mem_taylorEqualizer_iff_exists_taylorAt.1 hg p d hd
    refine ⟨x, fun v m h k hk ↦ ?_⟩
    have h1 := PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.1 hgf m k hk
    rw [Pi.sub_apply, map_sub, sub_eq_zero] at h1
    rw [hx, coeff_taylorLocal, coeff_taylorLocal, h1]
  have hfact (i : Σ p : Nat.Primes, {d : ℕ+ // ¬(p : ℕ) ∣ (d : ℕ)}) : Fact (i.1 : ℕ).Prime :=
    ⟨i.1.property⟩
  let S (i : Σ p : Nat.Primes, {d : ℕ+ // ¬(p : ℕ) ∣ (d : ℕ)}) : Set ℕ+ :=
    {m | ∃ v, (m : ℕ) = (i.1 : ℕ) ^ v * (i.2 : ℕ+)}
  obtain ⟨g, hgf, hg⟩ := CycloCompletion.exists_sub_mem_weightIdeal_forall_taylorAt_eq (S := S)
    (fun i m h ↦ P.taylorLocalCoeff (i.1 : ℕ) h.choose_spec)
    (fun i ↦ exists_taylorAt_eq_of_chain i.2.property (fun _ ↦ 1)
      fun _ _ _ _ _ ↦ map_one _)
    (fun m n hn z ↦ (P.exists_forall_natCast_dvd_sub_taylorLocalCoeff m hn z).imp
      fun _ ha i h ↦ ha i _ h.choose_spec)
    (fun i ↦ by
      obtain ⟨x, hx⟩ := hf i.1 i.2 i.2.property
      refine ⟨x, fun m h k hk ↦ ?_⟩
      rw [← hx _ m h.choose_spec k hk, coeff_taylorLocal])
  refine ⟨g, mem_taylorEqualizer_iff_exists_taylorAt.2 fun p hp d hd ↦ ?_, hgf⟩
  obtain ⟨x, hx⟩ := hg ⟨⟨p, hp.out⟩, d, hd⟩
  exact ⟨x, fun v m h ↦ by
    rw [hx m ⟨v, h⟩, ← taylorLocal_apply]
    exact taylorLocal_congr p _ _ _⟩

end TauCeti.EtaleLambdaPair
