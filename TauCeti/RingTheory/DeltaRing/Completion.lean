/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.DeltaRing.Basic
import TauCeti.RingTheory.AdicCompletion.Multiplicity
import TauCeti.RingTheory.Ideal.Maps

/-!
# The `δ`-structure on an adic completion

Let `A` be a `δ`-ring and `I` an ideal of `A` containing `p`. The `δ`-operation is not additive
and does not preserve `I`, but it loses exactly one power of `I`: if `x ∈ I ^ (n + 1)` then
`δ x ∈ I ^ n`, and more generally `δ x - δ y ∈ I ^ n` whenever `x - y ∈ I ^ (n + 1)`. Hence `δ`
descends to functions `A ⧸ I ^ (n + 1) → A ⧸ I ^ n`, compatible with the transition maps, and
passes to the inverse limit: the `I`-adic completion `AdicCompletion I A` carries a `δ`-structure
for which the canonical map `A → AdicCompletion I A` is a map of `δ`-rings. No finiteness
hypothesis on `I` is needed for the construction. When `I` is finitely generated this is the only
`δ`-structure on the completion compatible with the canonical map.

A ring endomorphism of the `p`-adic completion of any commutative ring `R` is a Frobenius lift if
and only if it lifts the `p`-th power map modulo `p` on the image of `R`.

None of this assumes that `p` is prime, that `A` is `p`-torsion free, or that `A` is `I`-adically
separated.

A Frobenius lift `φ` of a ring `R` inherits properties of the `p`-th power map of `R ⧸ p`: if that
map is surjective and `R` is `p`-adically complete, then `φ` is surjective; if it is injective, `R`
is `p`-adically separated and `p` is regular in `R`, then `φ` is injective.

## Main definitions and results

* `TauCeti.DeltaRing.delta_mem_pow_of_mem_pow_succ`: if `p ∈ I` and `x ∈ I ^ (n + 1)`, then
  `δ x ∈ I ^ n`.
* `TauCeti.DeltaRing.delta_sub_delta_mem_pow`: if `p ∈ I` and `x - y ∈ I ^ (n + 1)`, then
  `δ x - δ y ∈ I ^ n`.
* `TauCeti.DeltaRing.quotientDelta`: the function `A ⧸ I ^ (n + 1) → A ⧸ I ^ n` induced by `δ`,
  with its compatibility with the transition maps `TauCeti.DeltaRing.factorPow_quotientDelta`.
* `TauCeti.DeltaRing.adicCompletion`: the `δ`-structure on `AdicCompletion I A`, characterised
  by `TauCeti.DeltaRing.evalₐ_delta_adicCompletion`, and compatible with the canonical map
  (`TauCeti.DeltaRing.delta_adicCompletion_algebraMap`), which is thus a `δ`-map
  (`TauCeti.DeltaRing.isDeltaMap_algebraMap_adicCompletion`).
* `TauCeti.DeltaRing.eq_adicCompletion`: for finitely generated `I`, every `δ`-structure on the
  completion compatible with the canonical map is `TauCeti.DeltaRing.adicCompletion`.
* `TauCeti.DeltaRing.isDeltaMap_liftOfComplete`: a `δ`-map to a complete `δ`-ring extends to a
  `δ`-map on the completion, for an arbitrary ideal `I`.
* `TauCeti.DeltaRing.isFrobeniusLift_adicCompletion_iff`: being a Frobenius lift of the `p`-adic
  completion of a ring can be checked on the ring.
* `TauCeti.DeltaRing.IsFrobeniusLift.surjective`, `TauCeti.DeltaRing.IsFrobeniusLift.injective`:
  a Frobenius lift of a `p`-adically complete ring is surjective, or injective if `p` is regular,
  as soon as the `p`-th power map modulo `p` is.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 2.17.
-/

public section

namespace TauCeti

namespace DeltaRing

open AdicCompletion

variable {p : ℕ} {A : Type*} [CommRing A] [DeltaRing p A] {I : Ideal A}

section Ideal

/-- If `p ∈ I`, then `δ` sends `I ^ (n + 1)` into `I ^ n` (Bhatt and Scholze, *Prisms and
prismatic cohomology*, Lemma 2.17). The loss of one power is sharp: in `ℤ` with `I = (p)`,
`δ (p ^ (n + 1))` has `p`-adic valuation exactly `n`. -/
theorem delta_mem_pow_of_mem_pow_succ (hp : (p : A) ∈ I) {n : ℕ} {x : A}
    (hx : x ∈ I ^ (n + 1)) : delta p x ∈ I ^ n := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [delta_eq_zero_of_p_eq_zero rfl]
    exact zero_mem _
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [delta_mul]
      refine add_mem (add_mem ?_ ?_) ?_
      · rw [pow_succ']
        exact Ideal.mul_mem_mul (I.pow_mem_of_mem ha p (Nat.pos_of_ne_zero hp0)) (ih hb)
      · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hb p (Nat.pos_of_ne_zero hp0))
      · rw [mul_assoc, pow_succ']
        exact Ideal.mul_mem_mul hp (Ideal.mul_mem_left _ _ (ih hb))
    | add x hx y hy hx' hy' =>
      rw [delta_add]
      exact add_mem (add_mem hx' hy') (addCorrection_mem_of_mem_left y (Ideal.mul_le_right hx))

/-- If `p ∈ I` and `x ≡ y` modulo `I ^ (n + 1)`, then `δ x ≡ δ y` modulo `I ^ n`
(Bhatt and Scholze, *Prisms and prismatic cohomology*, Lemma 2.17): `δ` is uniformly continuous
for the `I`-adic topology, with modulus `n + 1`. -/
theorem delta_sub_delta_mem_pow (hp : (p : A) ∈ I) {n : ℕ} {x y : A}
    (h : x - y ∈ I ^ (n + 1)) : delta p x - delta p y ∈ I ^ n :=
  (delta_sub_mem_iff (Ideal.pow_le_pow_right n.le_succ h)).1 (delta_mem_pow_of_mem_pow_succ hp h)

end Ideal

section Quotient

/-- For `p ∈ I`, the function `A ⧸ I ^ (n + 1) → A ⧸ I ^ n` sending the class of `a` to the class
of `δ a`; it is well defined by `delta_sub_delta_mem_pow`. It is neither additive nor
multiplicative. -/
def quotientDelta (hp : (p : A) ∈ I) (n : ℕ) : A ⧸ I ^ (n + 1) → A ⧸ I ^ n :=
  Quotient.lift (fun a ↦ Ideal.Quotient.mk (I ^ n) (delta p a)) fun _ _ h ↦
    Ideal.Quotient.eq.mpr <| delta_sub_delta_mem_pow hp <| Ideal.Quotient.eq.mp <| Quotient.sound h

/-- `quotientDelta` sends the class of `a` to the class of `δ a`. -/
@[simp]
theorem quotientDelta_mk (hp : (p : A) ∈ I) (n : ℕ) (a : A) :
    quotientDelta hp n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (delta p a) :=
  (rfl)

/-- `quotientDelta` sends `0` to `0`, since `δ 0 = 0`. -/
@[simp]
theorem quotientDelta_zero (hp : (p : A) ∈ I) (n : ℕ) : quotientDelta hp n 0 = 0 := by
  rw [← _root_.map_zero (Ideal.Quotient.mk (I ^ (n + 1))), quotientDelta_mk, delta_zero,
    _root_.map_zero]

/-- The functions `quotientDelta` are compatible with the transition maps of the `I`-adic
quotients. -/
theorem factorPow_quotientDelta (hp : (p : A) ∈ I) {m n : ℕ} (h : m ≤ n)
    (z : A ⧸ I ^ (n + 1)) :
    Ideal.Quotient.factorPow I h (quotientDelta hp n z) =
      quotientDelta hp m (Ideal.Quotient.factorPow I (Nat.succ_le_succ h) z) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp

end Quotient

section Completion

/-- The `δ`-operation on the completion, on a chosen adic Cauchy sequence representing the input:
its `n`-th term is `δ` of the `(n + 1)`-st term of the input sequence. -/
private noncomputable def completionDelta (hp : (p : A) ∈ I) (x : AdicCompletion I A) :
    AdicCompletion I A :=
  let f := Function.surjInv (mk_surjective I A) x
  AdicCompletion.mk I A <| AdicCauchySequence.mk I A (fun n ↦ delta p (f (n + 1))) fun n ↦ by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact delta_sub_delta_mem_pow hp <| by
      simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using f.property (Nat.le_succ (n + 1))

private theorem evalₐ_completionDelta (hp : (p : A) ∈ I) (n : ℕ) (x : AdicCompletion I A) :
    evalₐ I n (completionDelta hp x) = quotientDelta hp n (evalₐ I (n + 1) x) := by
  conv_rhs => rw [← Function.surjInv_eq (mk_surjective I A) x]
  simp [completionDelta]

private theorem evalₐ_completionDelta_of_evalₐ_eq (hp : (p : A) ∈ I) {n : ℕ}
    {x : AdicCompletion I A} {a : A} (h : evalₐ I (n + 1) x = Ideal.Quotient.mk _ a) :
    evalₐ I n (completionDelta hp x) = Ideal.Quotient.mk _ (delta p a) := by
  rw [evalₐ_completionDelta, h, quotientDelta_mk]

/-- The `δ`-structure on the `I`-adic completion of a `δ`-ring `A`, for an ideal `I` containing
`p` (Bhatt and Scholze, *Prisms and prismatic cohomology*, Lemma 2.17). The image of `δ x` in
`A ⧸ I ^ n` is `δ` of a lift of the image of `x` in `A ⧸ I ^ (n + 1)`
(`evalₐ_delta_adicCompletion`), and the canonical map `A → AdicCompletion I A` commutes with `δ`
(`delta_adicCompletion_algebraMap`). The ideal `I` need not be finitely generated; when it is,
this is the only such `δ`-structure (`eq_adicCompletion`). -/
@[instance_reducible]
noncomputable def adicCompletion (hp : (p : A) ∈ I) : DeltaRing p (AdicCompletion I A) where
  delta := completionDelta hp
  delta_zero := ext_evalₐ fun n ↦ by simp [evalₐ_completionDelta]
  delta_one := ext_evalₐ fun n ↦ by
    rw [evalₐ_completionDelta_of_evalₐ_eq hp (n := n) (a := 1) (by simp)]
    simp
  delta_add x y := ext_evalₐ fun n ↦ by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I (n + 1) x)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (evalₐ I (n + 1) y)
    rw [evalₐ_completionDelta_of_evalₐ_eq hp (a := a + b) (by simp [ha, hb]), delta_add]
    simp only [map_add, map_addCorrection,
      evalₐ_completionDelta_of_evalₐ_eq hp ha.symm, evalₐ_completionDelta_of_evalₐ_eq hp hb.symm,
      evalₐ_eq_mk_of_le n.le_succ ha.symm, evalₐ_eq_mk_of_le n.le_succ hb.symm]
  delta_mul x y := ext_evalₐ fun n ↦ by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I (n + 1) x)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (evalₐ I (n + 1) y)
    rw [evalₐ_completionDelta_of_evalₐ_eq hp (a := a * b) (by simp [ha, hb]), delta_mul]
    simp only [map_add, map_mul, map_pow, map_natCast,
      evalₐ_completionDelta_of_evalₐ_eq hp ha.symm, evalₐ_completionDelta_of_evalₐ_eq hp hb.symm,
      evalₐ_eq_mk_of_le n.le_succ ha.symm, evalₐ_eq_mk_of_le n.le_succ hb.symm]

/-- The image of `δ x` in `A ⧸ I ^ n` is `quotientDelta` of the image of `x` in
`A ⧸ I ^ (n + 1)`. In particular it only depends on the image of `x` in `A ⧸ I ^ (n + 1)`. -/
@[simp]
theorem evalₐ_delta_adicCompletion (hp : (p : A) ∈ I) (n : ℕ) (x : AdicCompletion I A) :
    evalₐ I n ((adicCompletion hp).delta x) = quotientDelta hp n (evalₐ I (n + 1) x) :=
  evalₐ_completionDelta hp n x

/-- The image of `δ x` in `A ⧸ I ^ n` only depends on the image of `x` in `A ⧸ I ^ (n + 1)`. -/
theorem evalₐ_delta_adicCompletion_eq_of_evalₐ_eq (hp : (p : A) ∈ I) {n : ℕ}
    {x y : AdicCompletion I A} (h : evalₐ I (n + 1) x = evalₐ I (n + 1) y) :
    evalₐ I n ((adicCompletion hp).delta x) = evalₐ I n ((adicCompletion hp).delta y) := by
  simp [h]

/-- The canonical map `A → AdicCompletion I A` commutes with `δ`. -/
@[simp]
theorem delta_adicCompletion_algebraMap (hp : (p : A) ∈ I) (a : A) :
    (adicCompletion hp).delta (algebraMap A (AdicCompletion I A) a) =
      algebraMap A (AdicCompletion I A) (delta p a) :=
  ext_evalₐ fun n ↦ by simp [evalₐ_delta_adicCompletion]

/-- The canonical map `A → AdicCompletion I A` is a `δ`-map for the `δ`-structure
`TauCeti.DeltaRing.adicCompletion`. -/
theorem isDeltaMap_algebraMap_adicCompletion (hp : (p : A) ∈ I) :
    letI := adicCompletion hp
    IsDeltaMap p (algebraMap A (AdicCompletion I A)) :=
  letI := adicCompletion hp
  ⟨fun a ↦ (delta_adicCompletion_algebraMap hp a).symm⟩

/-- For a finitely generated ideal `I` containing `p`, every `δ`-structure on `AdicCompletion I A`
for which the canonical map from `A` commutes with `δ` is `adicCompletion` (Bhatt and Scholze,
*Prisms and prismatic cohomology*, Lemma 2.17). -/
theorem eq_adicCompletion (fg : I.FG) (hp : (p : A) ∈ I) (d : DeltaRing p (AdicCompletion I A))
    (hd : ∀ a, d.delta (algebraMap A (AdicCompletion I A) a) =
      algebraMap A (AdicCompletion I A) (delta p a)) :
    d = adicCompletion hp := by
  refine DeltaRing.ext (funext fun x ↦ ext_evalₐ fun n ↦ ?_)
  -- Approximate `x` by the image of some `a : A` modulo the `(n + 1)`-st power of `I`.
  obtain ⟨a, ha⟩ := exists_sub_algebraMap_mem_map_pow fg (n + 1) x
  have hp' : (p : AdicCompletion I A) ∈ I.map (algebraMap A (AdicCompletion I A)) := by
    simpa using Ideal.mem_map_of_mem (algebraMap A (AdicCompletion I A)) hp
  -- The continuity of `d` makes `d.delta x` congruent to `δ a` modulo the `n`-th power of `I`.
  let := d
  have hd' := delta_sub_delta_mem_pow hp' (n := n) (by rwa [← Ideal.map_pow])
  rw [hd, ← Ideal.map_pow, ← ker_evalₐ_eq_map_pow fg, RingHom.mem_ker, RingHom.coe_coe, map_sub,
    sub_eq_zero] at hd'
  rw [← ker_evalₐ_eq_map_pow fg, RingHom.mem_ker, RingHom.coe_coe, map_sub, sub_eq_zero] at ha
  simp [hd', ha]

/-- **Extension of `δ`-maps to the completion.** Let `φ : A → B` be a `δ`-map with `I B ⊆ J` into a
`J`-adically complete `δ`-ring, where `p ∈ I`. The extension of `φ` to the `I`-adic completion of
`A` is a `δ`-map. The ideal `I` need not be finitely generated. -/
theorem isDeltaMap_liftOfComplete {B : Type*} [CommRing B] [DeltaRing p B] {J : Ideal B}
    [IsAdicComplete J B] (hp : (p : A) ∈ I) {φ : A →+* B} (hφ : IsDeltaMap p φ)
    (hJ : I.map φ ≤ J) :
    letI := adicCompletion hp
    IsDeltaMap p (liftOfComplete φ hJ) := by
  let := adicCompletion hp
  have hpJ : (p : B) ∈ J := by simpa using hJ (Ideal.mem_map_of_mem φ hp)
  refine ⟨fun x ↦ (IsHausdorff.eq_iff_smodEq (I := J)).2 fun n ↦ ?_⟩
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  -- Approximate `x` by `a : A` modulo `I ^ (n + 1)`; both sides are then congruent to `φ (δ a)`.
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I (n + 1) x)
  have h₁ := liftOfComplete_sub_mem_pow φ hJ (evalₐ_completionDelta_of_evalₐ_eq hp ha.symm)
  have h₂ := delta_sub_delta_mem_pow hpJ (liftOfComplete_sub_mem_pow φ hJ ha.symm)
  rw [hφ.map_delta] at h₁
  exact sub_sub_sub_cancel_right _ _ (delta p (φ a)) ▸ sub_mem h₁ h₂

end Completion

section FrobeniusLift

variable {R : Type*} [CommRing R]

/-- A ring endomorphism of the `p`-adic completion of `R` is a Frobenius lift if and only if it
lifts the `p`-th power map modulo `p` on the image of `R`. -/
theorem isFrobeniusLift_adicCompletion_iff
    {φ : AdicCompletion (Ideal.span {(p : R)}) R →+* AdicCompletion (Ideal.span {(p : R)}) R} :
    IsFrobeniusLift p φ ↔ ∀ x : R, (p : AdicCompletion (Ideal.span {(p : R)}) R) ∣
      φ (algebraMap R _ x) - algebraMap R _ x ^ p := by
  refine ⟨fun h x ↦ h.dvd_sub_pow _, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  -- `x` is congruent modulo `p` to the image of some `r : R`.
  obtain ⟨r, hr⟩ := exists_algebraMap_pow_dvd_sub x 1
  rw [pow_one, map_natCast] at hr
  have h₁ : (p : AdicCompletion (Ideal.span {(p : R)}) R) ∣ φ x - φ (algebraMap R _ r) := by
    simpa using map_dvd φ hr
  have h₂ := hr.trans (sub_dvd_pow_sub_pow x (algebraMap R _ r) p)
  convert dvd_sub (dvd_add h₁ (h r)) h₂ using 1
  ring

variable {φ : R →+* R}

open Ideal Function in
/-- A Frobenius lift of a `p`-adically complete ring `R` is surjective if the `p`-th power map of
`R ⧸ p` is. -/
theorem IsFrobeniusLift.surjective [IsAdicComplete (span {(p : R)}) R] (hφ : IsFrobeniusLift p φ)
    (h : Surjective fun x : R ⧸ span {(p : R)} ↦ x ^ p) : Surjective φ := by
  have hI : (span {(p : R)}).map φ = span {(p : R)} := map_span_natCast φ p
  have : IsHausdorff ((span {(p : R)}).map φ) R := by rw [hI]; infer_instance
  refine surjective_of_mk_map_comp_surjective φ (I := span {(p : R)}) ?_
  rw [hI]
  intro x
  obtain ⟨y, rfl⟩ := h x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨y, (hφ.mk_eq y).trans (map_pow _ y p)⟩

open Ideal Function in
/-- A Frobenius lift of a `p`-adically separated ring `R` in which `p` is regular is injective if
the `p`-th power map of `R ⧸ p` is. -/
theorem IsFrobeniusLift.injective [IsHausdorff (span {(p : R)}) R] (hφ : IsFrobeniusLift p φ)
    (hp : IsRegular (p : R)) (h : Injective fun x : R ⧸ span {(p : R)} ↦ x ^ p) :
    Injective φ :=
  φ.injective_of_ker_le_span_singleton (by rw [map_natCast]; exact hp.left.isSMulRegular)
    fun x hx ↦ by
      have hx' : Ideal.Quotient.mk (span {(p : R)}) x = Ideal.Quotient.mk _ 0 := h <| by
        simp only [← map_pow, ← hφ.mk_eq, RingHom.mem_ker.mp hx, φ.map_zero]
      rwa [RingHom.map_zero, Ideal.Quotient.eq_zero_iff_mem] at hx'

end FrobeniusLift

end DeltaRing

end TauCeti
