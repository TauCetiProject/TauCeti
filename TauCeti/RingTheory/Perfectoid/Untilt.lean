/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfectoid.Untilt
public import TauCeti.Algebra.Ring.NonZeroDivisors
public import TauCeti.RingTheory.AdicCompletion.Frobenius
public import TauCeti.RingTheory.Jacobson.Associated
public import TauCeti.RingTheory.Perfection

/-!
# Approximation and divisibility along the untilt map

Let `p` be a prime and `A` a `(p)`-adically complete commutative ring in which `p` is not a unit,
so Mathlib's tilt `PreTilt A p` and multiplicative untilt map `PreTilt.untilt : PreTilt A p →* A`
are defined.

Under the hypotheses of Bhatt–Morrow–Scholze, *Integral `p`-adic Hodge theory*, Lemmas 3.9 and
3.10(ii) — `A` is `π`-adically complete with `π ^ p ∣ p` and surjective relative Frobenius
`A ⧸ (π) → A ⧸ (π ^ p)` — every element of `A` agrees modulo `π p` with `f.untilt` for some
`f : PreTilt A p`. In particular, a unit multiple of `π` lies in the image of `PreTilt.untilt` and
therefore admits compatible `p`-power roots in `A`.

When `ϖ : PreTilt A p` has a nonzerodivisor untilt `ϖ.untilt ∈ A⁰`, `ϖ` is a nonzerodivisor of
`PreTilt A p`. If moreover `ϖ.untilt ^ p ∣ p` and relative Frobenius
`A ⧸ (ϖ.untilt) → A ⧸ (ϖ.untilt ^ p)` is injective, divisibility by `ϖ` in `PreTilt A p` is
detected after untilting (`ϖ ∣ f ↔ ϖ.untilt ∣ f.untilt`). For integral perfectoid rings the
same holds without the nonzerodivisor hypothesis, and the sharp map induces
`PreTilt A p ⧸ (ϖ) ≃+* A ⧸ (ϖ.untilt)` (`TauCeti.RingTheory.Perfectoid.Integral.Tilt`).

## Main results

* `PreTilt.untilt_equivPerfection_symm`, `PreTilt.teichmuller₀_equivPerfection`,
  `PreTilt.untilt_zero`: compatibility of `PreTilt.untilt` and `Perfection.teichmuller₀` across
  `PreTilt.equivPerfection`, and `(0 : PreTilt A p).untilt = 0`.
* `PreTilt.untilt_add_sModEq`: `(x + y)♯` is congruent modulo `p ^ (n + 1)` to the `p ^ n`-th
  power of the sum of the sharps of the `p ^ n`-th roots of `x` and `y`.
* `PreTilt.isUnit_untilt_iff`: `x` is a unit exactly when `x.untilt` is.
* `PreTilt.ofRoots f hf`: the tilt element whose `p ^ n`-th root untilts to `f n`, for a
  compatible sequence `f (n + 1) ^ p = f n` in `A` (`PreTilt.untilt_iterate_ofRoots`). Every
  tilt element is `ofRoots` of the untilts of its `p`-power roots
  (`PreTilt.ofRoots_untilt_iterate`).
* `PreTilt.exists_pow_eq_self_and_untilt_eq`: a solution of `t ^ (p ^ f) = t` in `A`, `f ≠ 0`,
  is the untilt of a solution in the tilt.
* `PreTilt.untilt_surjective`: the untilt is onto when every element of `A` has a `p`-th root.
* `PreTilt.coeff_eq_mk_untilt_iterate`, `PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow`:
  the `n`-th `ModP A p` coordinate of `x : PreTilt A p` is the reduction modulo `p` of
  `untilt ((frobeniusEquiv.symm^[n]) x)`, whose `p`-th powers step along the root tower. Hence
  `x` is determined by these untilts (`PreTilt.ext_untilt_iterate`).
* `PreTilt.untilt_eq_one_of_geom_sum_eq_zero`: if `ζ = (ε ^ (1 / p))♯` satisfies
  `∑_{j < p} ζ ^ j = 0`, then `ε♯ = 1`.
* `PreTilt.mem_nonZeroDivisors_of_untilt`: `ϖ` is a nonzerodivisor of `PreTilt A p` whenever
  `ϖ.untilt` is a nonzerodivisor of `A`.
* `PreTilt.untilt_eq_zero_iff`, `PreTilt.untilt_ne_zero_iff`, `PreTilt.instIsDomain`: for reduced
  `A`, `x.untilt = 0` if and only if `x = 0`, so `PreTilt A p` is a domain when `A` is.
* `PreTilt.exists_mul_natCast_dvd_sub_untilt`, `PreTilt.exists_associated_untilt`: every element of
  `A` is congruent modulo `π p` to an untilt, and `π` is associated to an untilt.
* `PreTilt.dvd_iff_untilt_dvd`: `ϖ ∣ f` in `PreTilt A p` iff `ϖ.untilt ∣ f.untilt` in `A`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Lemmas 3.9 and 3.10.
* P. Scholze, *Étale cohomology of diamonds*, Lemma 3.10 and Lemma 3.14.
-/

public section

open Ideal
open scoped nonZeroDivisors

namespace PreTilt

variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

/-- An integer power of a tilt unit untilting to one also untilts to one. -/
theorem untilt_zpow_eq_one (ε : (PreTilt A p)ˣ) (hε : (ε : PreTilt A p).untilt = 1)
    (n : ℤ) : untilt ((ε ^ n : (PreTilt A p)ˣ) : PreTilt A p) = 1 := by
  have h : Units.map untilt ε = 1 := Units.ext hε
  rw [← Units.coe_map, map_zpow, h, one_zpow, Units.val_one]

/-- A tilt element is a unit exactly when its untilt is: both are detected by the zeroth
coordinate modulo `p`. -/
@[simp]
theorem isUnit_untilt_iff {x : PreTilt A p} : IsUnit x.untilt ↔ IsUnit x :=
  ⟨fun h ↦ isUnit_of_map_unit (coeff 0) x (mk_untilt_eq_coeff_zero x ▸ h.map _),
    fun h ↦ h.map untilt⟩

/-- The `n`-th coordinate of `x : PreTilt A p` is the reduction modulo `p` of the untilt of its
`p ^ n`-th root `(frobeniusEquiv.symm^[n]) x`. -/
theorem coeff_eq_mk_untilt_iterate (n : ℕ) (x : PreTilt A p) :
    coeff n x =
      Ideal.Quotient.mk (span {(p : A)})
        (untilt (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x)) := by
  have h0 : coeff 0 (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x) = coeff n x := by
    simpa only [zero_add] using coeff_iterate_frobeniusEquiv_symm 0 n x
  exact h0.symm.trans (mk_untilt_eq_coeff_zero _).symm

/-- A tilt element is determined by the untilts of its `p`-power roots. -/
theorem ext_untilt_iterate {x y : PreTilt A p}
    (h : ∀ n, (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x).untilt =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) y).untilt) : x = y := by
  ext n
  rw [coeff_eq_mk_untilt_iterate, coeff_eq_mk_untilt_iterate, h]

/-- Raising the untilt of `(frobeniusEquiv.symm^[n + 1]) x` to the `p`-th power recovers the untilt
of `(frobeniusEquiv.symm^[n]) x`. -/
theorem untilt_iterate_frobeniusEquiv_symm_succ_pow (x : PreTilt A p) (n : ℕ) :
    untilt (((frobeniusEquiv (PreTilt A p) p).symm^[n + 1]) x) ^ p =
      untilt (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x) := by
  rw [← map_pow, Function.iterate_succ_apply', frobeniusEquiv_symm_pow_p]

/-- If `ζ = (ε ^ (1 / p))♯` satisfies `∑_{j < p} ζ ^ j = 0`, then `ε♯ = ζ ^ p = 1`. -/
theorem untilt_eq_one_of_geom_sum_eq_zero {ε : PreTilt A p}
    (hε : ∑ j ∈ Finset.range p, ((frobeniusEquiv (PreTilt A p) p).symm ε).untilt ^ j = 0) :
    ε.untilt = 1 := by
  rw [← sub_eq_zero, ← untilt_iterate_frobeniusEquiv_symm_pow ε 1, pow_one,
    Function.iterate_one, ← mul_geom_sum, hε, mul_zero]

/-- `PreTilt.untilt` on `equivPerfection.symm x` is `Perfection.teichmuller₀` on `x`. -/
@[simp]
theorem untilt_equivPerfection_symm (x : Perfection (ModP A p) p) :
    (equivPerfection.symm x).untilt = Perfection.teichmuller₀ p (span {(p : A)}) x := by
  symm
  refine Perfection.teichmuller₀_spec fun n ↦
    ⟨untilt (((frobeniusEquiv (PreTilt A p) p).symm^[n]) (equivPerfection.symm x)), ?_, ?_⟩
  · rw [← coeff_equivPerfection_symm, coeff_eq_mk_untilt_iterate]
  · rw [untilt_iterate_frobeniusEquiv_symm_pow]

/-- `Perfection.teichmuller₀` on `equivPerfection x` is `x.untilt`. -/
@[simp]
theorem teichmuller₀_equivPerfection (x : PreTilt A p) :
    Perfection.teichmuller₀ p (span {(p : A)}) (equivPerfection x) = x.untilt := by
  symm
  simpa using untilt_equivPerfection_symm (equivPerfection x)

/-- The untilt of `0 : PreTilt A p` is `0`. -/
@[simp]
theorem untilt_zero : (0 : PreTilt A p).untilt = 0 := by
  rw [← teichmuller₀_equivPerfection, map_zero, map_zero]

/-- The sharp of a sum is congruent modulo `p ^ (n + 1)` to the `p ^ n`-th power of the sum of
the sharps of the `p ^ n`-th roots of the summands: `(x + y)♯` is the `p`-adic limit of these
powers. -/
theorem untilt_add_sModEq (x y : PreTilt A p) (n : ℕ) :
    (x + y).untilt ≡ (((frobeniusEquiv (PreTilt A p) p).symm^[n] x).untilt +
      ((frobeniusEquiv (PreTilt A p) p).symm^[n] y).untilt) ^ p ^ n
      [SMOD span {(p : A)} ^ (n + 1)] := by
  -- `x ↦ x♯` is the Teichmüller map of `A ⧸ p`, and the right side lifts the `n`-th coordinate
  rw [← teichmuller₀_equivPerfection]
  refine Perfection.teichmuller₀_sModEq ?_
  rw [coeff_equivPerfection, map_add, map_add, coeff_eq_mk_untilt_iterate,
    coeff_eq_mk_untilt_iterate]

section ofRoots

omit [IsAdicComplete (span {(p : A)}) A] in
/-- The tilt element whose `p ^ n`-th root untilts to `f n`, for a sequence `f` of compatible
`p`-power roots in `A` (`PreTilt.untilt_iterate_ofRoots`). -/
def ofRoots (f : ℕ → A) (hf : ∀ n, f (n + 1) ^ p = f n) : PreTilt A p :=
  equivPerfection.symm (Perfection.mapMonoidHom p (Ideal.Quotient.mk (span {(p : A)}))
    (⟨f, hf⟩ : Perfection A p))

omit [IsAdicComplete (span {(p : A)}) A] in
/-- The `n`-th coordinate of `ofRoots f hf` is the reduction of `f n` modulo `p`. -/
@[simp]
theorem coeff_ofRoots (f : ℕ → A) (hf : ∀ n, f (n + 1) ^ p = f n) (n : ℕ) :
    coeff n (ofRoots f hf) = Ideal.Quotient.mk (span {(p : A)}) (f n) := by
  rw [ofRoots, coeff_equivPerfection_symm]
  -- `Perfection.coeff_mapMonoidHom`, up to the `n`-th coordinate of `⟨f, hf⟩` being `f n` by
  -- definition (`rw` cannot match the anonymous constructor against `Perfection A p`)
  exact Perfection.coeff_mapMonoidHom _ n _

omit [IsAdicComplete (span {(p : A)}) A] in
/-- The `p ^ n`-th root of `ofRoots f hf` is `ofRoots` of the shifted sequence. -/
theorem iterate_frobeniusEquiv_symm_ofRoots (f : ℕ → A) (hf : ∀ n, f (n + 1) ^ p = f n)
    (n : ℕ) :
    ((frobeniusEquiv (PreTilt A p) p).symm^[n]) (ofRoots f hf) =
      ofRoots (fun m ↦ f (m + n)) (fun m ↦ by rw [Nat.add_right_comm]; exact hf _) := by
  ext m
  rw [coeff_iterate_frobeniusEquiv_symm, coeff_ofRoots, coeff_ofRoots]

/-- `ofRoots f hf` untilts to `f 0`. -/
@[simp]
theorem untilt_ofRoots (f : ℕ → A) (hf : ∀ n, f (n + 1) ^ p = f n) : (ofRoots f hf).untilt = f 0 :=
  (untilt_equivPerfection_symm _).trans Perfection.teichmuller₀_mapMonoidHom_idealQuotientMk

/-- The `p ^ n`-th root of `ofRoots f hf` untilts to `f n`. -/
@[simp]
theorem untilt_iterate_ofRoots (f : ℕ → A) (hf : ∀ n, f (n + 1) ^ p = f n) (n : ℕ) :
    (((frobeniusEquiv (PreTilt A p) p).symm^[n]) (ofRoots f hf)).untilt = f n := by
  rw [iterate_frobeniusEquiv_symm_ofRoots, untilt_ofRoots, zero_add]

/-- A tilt element is `ofRoots` of the untilts of its `p`-power roots. -/
@[simp]
theorem ofRoots_untilt_iterate (x : PreTilt A p) :
    ofRoots (fun n ↦ (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x).untilt)
      (untilt_iterate_frobeniusEquiv_symm_succ_pow x) = x :=
  ext_untilt_iterate fun n ↦ untilt_iterate_ofRoots _ _ n

/-- An element `t` of `A` with `t ^ (p ^ f) = t`, for `f ≠ 0`, is the untilt of an element of the
tilt satisfying the same equation. -/
theorem exists_pow_eq_self_and_untilt_eq {f : ℕ} (hf : f ≠ 0) {t : A} (ht : t ^ p ^ f = t) :
    ∃ a : PreTilt A p, a ^ p ^ f = a ∧ a.untilt = t := by
  -- The `p`-power roots of `t` are its powers `t ^ p ^ ((f - 1) * n)`.
  have hroot (n : ℕ) : (t ^ p ^ ((f - 1) * (n + 1))) ^ p = t ^ p ^ ((f - 1) * n) := by
    have h : (f - 1) * (n + 1) + 1 = f + (f - 1) * n := by
      rw [mul_add, mul_one, add_assoc, Nat.sub_add_cancel (Nat.pos_of_ne_zero hf), add_comm]
    rw [← pow_mul, ← pow_succ, h, pow_add, pow_mul, ht]
  refine ⟨ofRoots (fun n ↦ t ^ p ^ ((f - 1) * n)) hroot, PreTilt.ext fun n ↦ ?_, by simp⟩
  rw [map_pow, coeff_ofRoots, ← map_pow, pow_right_comm, ht]

end ofRoots

/-- **The untilt is onto when every element has a `p`-th root.** If `x ↦ x ^ p` is surjective on
`A`, for instance if `A` is absolutely integrally closed, then every `a ∈ A` is the untilt `x♯` of
some `x : PreTilt A p`: reducing a compatible system of `p`-power roots of `a` modulo `p` gives `x`.
-/
theorem untilt_surjective (h : Function.Surjective fun x : A ↦ x ^ p) :
    Function.Surjective (untilt : PreTilt A p → A) := by
  intro a
  obtain ⟨f, rfl⟩ := Perfection.coeffMonoidHom_surjective h 0 a
  exact ⟨ofRoots f.val f.property, untilt_ofRoots f.val f.property⟩

/-- **Nonzerodivisors lift along `untilt`.** If `ϖ.untilt` is a nonzerodivisor of `A`, then `ϖ`
is a nonzerodivisor of `PreTilt A p` (the converse can fail when `A` has nilpotent elements killed
by perfection). -/
theorem mem_nonZeroDivisors_of_untilt {ϖ : PreTilt A p} (hreg : ϖ.untilt ∈ A⁰) :
    ϖ ∈ (PreTilt A p)⁰ := by
  refine mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ ext fun n ↦ ?_
  set ψ : PreTilt A p ≃+* PreTilt A p := (frobeniusEquiv (PreTilt A p) p).symm
  have hmul : untilt ((ψ^[n]) ϖ) * untilt ((ψ^[n]) x) = 0 := by
    rw [← map_mul, ← iterate_map_mul ψ n ϖ x, hx, iterate_map_zero ψ n, untilt_zero]
  have hpow : untilt ((ψ^[n]) ϖ) ^ p ^ n = ϖ.untilt :=
    untilt_iterate_frobeniusEquiv_symm_pow ϖ n
  have hreg_n : untilt ((ψ^[n]) ϖ) ∈ A⁰ :=
    (TauCeti.pow_mem_nonZeroDivisors_iff (pow_ne_zero n hp.out.ne_zero)).mp (hpow.symm ▸ hreg)
  have hx_n : untilt ((ψ^[n]) x) = 0 :=
    (mul_left_mem_nonZeroDivisors_eq_zero_iff hreg_n).mp hmul
  rw [map_zero, coeff_eq_mk_untilt_iterate, hx_n, map_zero]

/-- **The sharp map detects zero on the tilt of a reduced ring.** If `A` is reduced, then
`x♯ = 0` only for `x = 0`. -/
@[simp]
theorem untilt_eq_zero_iff [IsReduced A] {x : PreTilt A p} : x.untilt = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ext fun n ↦ ?_, fun h ↦ h ▸ untilt_zero⟩
  have hn : untilt (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x) = 0 :=
    IsReduced.eq_zero _ ⟨p ^ n, by rw [untilt_iterate_frobeniusEquiv_symm_pow, h]⟩
  rw [coeff_eq_mk_untilt_iterate, hn, map_zero, map_zero]

/-- For reduced `A`, `x♯ ≠ 0` if and only if `x ≠ 0`. -/
theorem untilt_ne_zero_iff [IsReduced A] {x : PreTilt A p} : x.untilt ≠ 0 ↔ x ≠ 0 :=
  untilt_eq_zero_iff.not

/-- **The tilt of a `p`-adically complete domain is a domain.** -/
instance instIsDomain [IsDomain A] : IsDomain (PreTilt A p) :=
  have : Nontrivial (PreTilt A p) := CharP.nontrivial_of_char_ne_one hp.out.ne_one
  have : NoZeroDivisors (PreTilt A p) := ⟨fun {x y} hxy ↦ by
    have h0 : x.untilt * y.untilt = 0 := by rw [← map_mul, hxy, untilt_zero]
    simpa only [untilt_eq_zero_iff] using mul_eq_zero.mp h0⟩
  NoZeroDivisors.to_isDomain _

/-- **Approximation modulo `π p` by untilts** (Bhatt–Morrow–Scholze, *Integral `p`-adic Hodge
theory*, Lemma 3.9). In a `π`-adically complete ring `A` with `π ^ p ∣ p` in which every element is
a `p`-th power modulo `π ^ p`, every element of `A` is congruent modulo `π p` to `f.untilt` for
some `f : PreTilt A p`. -/
theorem exists_mul_natCast_dvd_sub_untilt {π : A} (hdvd : π ^ p ∣ (p : A))
    [IsAdicComplete (span {π}) A] (hs : ∀ x : A, ∃ y, π ^ p ∣ x - y ^ p) (x : A) :
    ∃ f : PreTilt A p, π * (p : A) ∣ x - f.untilt := by
  choose r hr using fun a : A ↦ TauCeti.exists_mul_dvd_sub_pow hs a
  let f₀ : Perfection (ModP A p) p := ⟨fun n ↦ Ideal.Quotient.mk (span {(p : A)}) (r^[n] x),
    fun n ↦ by
      dsimp only
      rw [Function.iterate_succ_apply', ← map_pow, Ideal.Quotient.eq, mem_span_singleton]
      exact (dvd_mul_left (p : A) π).trans (dvd_sub_comm.mp (hr (r^[n] x)))⟩
  let f : PreTilt A p := equivPerfection.symm f₀
  have hmod : (r x) ^ p ≡ f.untilt [SMOD (span {(p : A)}) ^ 2] := by
    have hf1 : Ideal.Quotient.mk (span {(p : A)}) (r x) =
        Perfection.coeff (ModP A p) p 1 (equivPerfection f) := by
      rw [equivPerfection.apply_symm_apply]
      symm
      exact Perfection.coeff_mk _ _ 1
    have h := Perfection.teichmuller₀_sModEq (I := span {(p : A)})
      (x := equivPerfection f) (y := r x) (n := 1) hf1
    rw [teichmuller₀_equivPerfection, pow_one] at h
    exact h.symm
  have hp2 : (p : A) ^ 2 ∣ (r x) ^ p - f.untilt := by
    rwa [SModEq.sub_mem, span_singleton_pow, mem_span_singleton] at hmod
  have hπp : π * (p : A) ∣ (p : A) ^ 2 := by
    rw [sq]
    exact mul_dvd_mul_right ((dvd_pow_self π hp.out.ne_zero).trans hdvd) _
  refine ⟨f, ?_⟩
  have hadd := dvd_add (hr x) (hπp.trans hp2)
  rwa [sub_add_sub_cancel] at hadd

/-- **Existence of compatible `p`-power roots up to a unit** (Bhatt–Morrow–Scholze, *Integral
`p`-adic Hodge theory*, Lemma 3.9). In a `π`-adically complete ring `A` with `π ^ p ∣ p` in which
every element is a `p`-th power modulo `π ^ p`, some `ϖ : PreTilt A p` satisfies
`π * p ∣ π - ϖ.untilt` and `Associated π ϖ.untilt`. -/
theorem exists_associated_untilt {π : A} (hdvd : π ^ p ∣ (p : A))
    [IsAdicComplete (span {π}) A] (hs : ∀ x : A, ∃ y, π ^ p ∣ x - y ^ p) :
    ∃ ϖ : PreTilt A p, π * (p : A) ∣ π - ϖ.untilt ∧ Associated π ϖ.untilt := by
  obtain ⟨ϖ, hϖ⟩ := exists_mul_natCast_dvd_sub_untilt hdvd hs π
  have hp_mem : (p : A) ∈ span {π} :=
    mem_span_singleton.mpr ((dvd_pow_self π hp.out.ne_zero).trans hdvd)
  have hp_jac : (p : A) ∈ Ring.jacobson A := IsAdicComplete.le_jacobson (span {π}) hp_mem
  exact ⟨ϖ, hϖ,
    TauCeti.associated_of_mul_dvd_sub_of_mem_jacobson hp_jac (dvd_sub_comm.mp hϖ)⟩

/-- **Divisibility by `ϖ` is detected after untilting.** Let `ϖ : PreTilt A p` be such that
`ϖ.untilt` is a nonzerodivisor of `A` with `ϖ.untilt ^ p ∣ p` and injective relative Frobenius
`A ⧸ (ϖ.untilt) → A ⧸ (ϖ.untilt ^ p)`. Then `ϖ ∣ f` in `PreTilt A p` if and only if
`ϖ.untilt ∣ f.untilt` in `A`. -/
theorem dvd_iff_untilt_dvd {ϖ : PreTilt A p} {hdvd : ϖ.untilt ^ p ∣ (p : A)}
    (hreg : ϖ.untilt ∈ A⁰) (hinj : Function.Injective (TauCeti.frobeniusModPow p hdvd))
    {f : PreTilt A p} : ϖ ∣ f ↔ ϖ.untilt ∣ f.untilt := by
  refine ⟨map_dvd untilt, fun hf ↦ ?_⟩
  set ψ : PreTilt A p ≃+* PreTilt A p := (frobeniusEquiv (PreTilt A p) p).symm
  set w : ℕ → A := fun n ↦ untilt ((ψ^[n]) ϖ)
  set y : ℕ → A := fun n ↦ untilt ((ψ^[n]) f)
  have hw_pow (n : ℕ) : w (n + 1) ^ p = w n := untilt_iterate_frobeniusEquiv_symm_succ_pow ϖ n
  have hy_pow (n : ℕ) : y (n + 1) ^ p = y n := untilt_iterate_frobeniusEquiv_symm_succ_pow f n
  -- Inductively propagate regularity, root-divisibility, and `w n ∣ y n` along the root tower.
  have hstep (n : ℕ) :
      w n ∈ A⁰ ∧ (∀ z : A, w n ^ p ∣ z ^ p → w n ∣ z) ∧ w n ∣ y n := by
    induction n with
    | zero => exact ⟨hreg, (TauCeti.frobeniusModPow_injective_iff hdvd).mp hinj, hf⟩
    | succ n ih =>
      obtain ⟨hwn_reg, hwn_inj, _⟩ := ih
      have hw1_reg : w (n + 1) ∈ A⁰ :=
        (TauCeti.pow_mem_nonZeroDivisors_iff hp.out.ne_zero).mp ((hw_pow n).symm ▸ hwn_reg)
      have hw1_inj (z : A) (hz : w (n + 1) ^ p ∣ z ^ p) : w (n + 1) ∣ z :=
        TauCeti.dvd_of_pow_dvd_pow hp.out.ne_zero ((hw_pow n).symm ▸ hwn_reg)
          ((hw_pow n).symm ▸ hwn_inj) hz
      refine ⟨hw1_reg, hw1_inj, hw1_inj (y (n + 1)) ?_⟩
      rwa [hw_pow n, hy_pow n]
  choose q hq using fun n ↦ (hstep n).2.2
  have hq_compat (n : ℕ) : q (n + 1) ^ p = q n := by
    apply (mul_cancel_left_mem_nonZeroDivisors (hstep n).1).mp
    calc w n * q (n + 1) ^ p
      _ = (w (n + 1) * q (n + 1)) ^ p := by rw [← hw_pow n, mul_pow]
      _ = y n := by rw [← hq (n + 1), hy_pow n]
      _ = w n * q n := hq n
  refine ⟨ofRoots q hq_compat, ext fun n ↦ ?_⟩
  rw [map_mul, coeff_eq_mk_untilt_iterate n f, coeff_eq_mk_untilt_iterate n ϖ, coeff_ofRoots,
    ← map_mul]
  exact congrArg (Ideal.Quotient.mk (span {(p : A)})) (hq n)

end PreTilt

end
