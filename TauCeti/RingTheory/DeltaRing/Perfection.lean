/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Free
public import TauCeti.RingTheory.DeltaRing.Pi
public import TauCeti.RingTheory.DeltaRing.Subring

/-!
# The inverse perfection of a `δ`-ring

For a `δ`-ring `A` with Frobenius lift `φ`, the inverse limit `lim_φ A` of
`⋯ → A → A → A` along `φ` is the ring of sequences `(a_n)_{n ≥ 0}` in `A` with
`φ a_(n+1) = a_n`, a subring of `ℕ → A` (`TauCeti.DeltaRing.limPerfection`). Since `φ` commutes
with `δ` (`TauCeti.DeltaRing.delta_frobenius`), this subring is closed under the coordinatewise
`δ`, so `lim_φ A` is a `δ`-ring and each coefficient map `a ↦ a_n` is a `δ`-map. Its Frobenius
lift is coordinatewise; it is bijective, with inverse the shift `(a_n) ↦ (a_(n+1))`, so
`lim_φ A` is a perfect `δ`-ring.

By Remark 2.27 of Bhatt and Scholze, `lim_φ` is right adjoint to the inclusion of perfect
`δ`-rings into `δ`-rings. This file proves the bijection on hom-sets of that adjunction: for a
perfect `δ`-ring `P`, composing with the zeroth coefficient is a bijection from `δ`-maps
`P → lim_φ A` to `δ`-maps `P → A` (`TauCeti.DeltaRing.limPerfection.lift`). The inverse sends
`g` to `x ↦ (g (φ⁻ⁿ x))_n`. It is natural in `P` and `A`: see
`TauCeti.DeltaRingCat.limPerfectionAdjunction` for the adjunction of functors.

## Main definitions

* `TauCeti.DeltaRing.limPerfection p A`: the inverse perfection `lim_φ A`, with its `δ`-structure
  `TauCeti.DeltaRing.instDeltaRingLimPerfection`.
* `TauCeti.DeltaRing.limPerfection.coeff p A n`: the `n`-th coefficient `lim_φ A →+* A`.
* `TauCeti.DeltaRing.limPerfection.map`: the `δ`-map `lim_φ A → lim_φ B` induced by a `δ`-map
  `A → B`.
* `TauCeti.DeltaRing.limPerfection.lift`: the hom-set bijection of the adjunction.
* `TauCeti.DeltaRing.limPerfection.coeffZeroEquiv`: for perfect `A`, the zeroth coefficient is an
  isomorphism `lim_φ A ≃+* A`.

## Main results

* `TauCeti.DeltaRing.limPerfection.isDeltaMap_coeff`: the coefficients are `δ`-maps.
* `TauCeti.DeltaRing.limPerfection.coeff_frobenius`: the Frobenius lift is coordinatewise.
* `TauCeti.DeltaRing.limPerfection.isPerfect`: `lim_φ A` is perfect.
* `TauCeti.DeltaRing.limPerfection.coeff_frobeniusEquiv_symm`: the inverse of its Frobenius lift
  is the shift.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Definition 2.26 and Remark 2.27.
-/

public section

namespace TauCeti.DeltaRing

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [DeltaRing p A]

/-- The **inverse perfection** `lim_φ A` of a `δ`-ring: the sequences `(a_n)_{n ≥ 0}` in `A` with
`φ a_(n+1) = a_n`, as a subring of `ℕ → A`. -/
def limPerfection : Subring (ℕ → A) where
  carrier := {a | ∀ n, frobenius p A (a (n + 1)) = a n}
  mul_mem' ha hb n := by simp [ha n, hb n]
  one_mem' n := by simp
  add_mem' ha hb n := by simp [ha n, hb n]
  zero_mem' n := by simp
  neg_mem' ha n := by simp [ha n]

variable {p A}

/-- Membership in `lim_φ A`: `φ a_(n+1) = a_n` for every `n`. -/
theorem mem_limPerfection {a : ℕ → A} :
    a ∈ limPerfection p A ↔ ∀ n, frobenius p A (a (n + 1)) = a n :=
  Iff.rfl

/-- `lim_φ A` is closed under the coordinatewise `δ`, since `φ` commutes with `δ`. -/
theorem delta_mem_limPerfection {a : ℕ → A} (ha : a ∈ limPerfection p A) :
    delta p a ∈ limPerfection p A := fun n ↦ by
  rw [pi_delta_apply, pi_delta_apply, ← delta_frobenius, ha n]

variable (p A)

/-- The `δ`-structure on `lim_φ A`, restricting the coordinatewise `δ`-structure of `ℕ → A`. -/
noncomputable instance instDeltaRingLimPerfection : DeltaRing p (limPerfection p A) :=
  subring _ fun _ ↦ delta_mem_limPerfection

namespace limPerfection

/-- The `n`-th coefficient `lim_φ A →+* A`, `(a_m)_m ↦ a_n`. -/
def coeff (n : ℕ) : limPerfection p A →+* A :=
  (Pi.evalRingHom (fun _ ↦ A) n).comp (limPerfection p A).subtype

variable {p A}

/-- The `n`-th coefficient of `a ∈ lim_φ A` is the `n`-th term of the sequence `a`. -/
theorem coeff_apply (a : limPerfection p A) (n : ℕ) : coeff p A n a = (a : ℕ → A) n :=
  (rfl)

/-- Elements of `lim_φ A` with the same coefficients are equal. -/
@[ext]
theorem ext {a b : limPerfection p A} (h : ∀ n, coeff p A n a = coeff p A n b) : a = b :=
  Subtype.ext (funext h)

/-- `φ` of the `(n + 1)`-th coefficient is the `n`-th coefficient. -/
@[simp]
theorem frobenius_coeff_succ (a : limPerfection p A) (n : ℕ) :
    frobenius p A (coeff p A (n + 1) a) = coeff p A n a :=
  a.property n

/-- `δ` on `lim_φ A` is coordinatewise. -/
@[simp]
theorem coeff_delta (a : limPerfection p A) (n : ℕ) :
    coeff p A n (delta p a) = delta p (coeff p A n a) :=
  congrFun (coe_delta_subring _ _ a) n

variable (p A) in
/-- **The coefficients of `lim_φ A` are `δ`-maps.** -/
theorem isDeltaMap_coeff (n : ℕ) : IsDeltaMap p (coeff p A n) :=
  ⟨fun a ↦ coeff_delta a n⟩

/-- The Frobenius lift of `lim_φ A` is coordinatewise. -/
@[simp]
theorem coeff_frobenius (a : limPerfection p A) (n : ℕ) :
    coeff p A n (frobenius p _ a) = frobenius p A (coeff p A n a) :=
  ((isDeltaMap_coeff p A n).map_frobenius a)

/-- The Frobenius lift of `lim_φ A` moves the coefficients up by one. -/
theorem coeff_succ_frobenius (a : limPerfection p A) (n : ℕ) :
    coeff p A (n + 1) (frobenius p _ a) = coeff p A n a := by
  rw [coeff_frobenius, frobenius_coeff_succ]

variable (p A) in
/-- **`lim_φ A` is a perfect `δ`-ring**: its Frobenius lift is bijective, with inverse the shift
`(a_n) ↦ (a_(n+1))`. -/
theorem isPerfect : IsPerfect p (limPerfection p A) := by
  refine isPerfect_iff.2 ⟨fun a b h ↦ ext fun n ↦ ?_, fun b ↦ ?_⟩
  · rw [← coeff_succ_frobenius a, h, coeff_succ_frobenius]
  · refine ⟨⟨fun n ↦ coeff p A (n + 1) b, fun n ↦ frobenius_coeff_succ b (n + 1)⟩,
      ext fun n ↦ ?_⟩
    rw [coeff_frobenius]
    exact frobenius_coeff_succ b n

/-- The inverse of the Frobenius lift of `lim_φ A` is the shift `(a_n) ↦ (a_(n+1))`. -/
@[simp]
theorem coeff_frobeniusEquiv_symm (a : limPerfection p A) (n : ℕ) :
    coeff p A n ((isPerfect p A).frobeniusEquiv.symm a) = coeff p A (n + 1) a := by
  conv_rhs => rw [← (isPerfect p A).frobenius_frobeniusEquiv_symm a]
  rw [coeff_succ_frobenius]

section Map

variable {B C : Type*} [CommRing B] [DeltaRing p B] [CommRing C] [DeltaRing p C]

/-- The map `lim_φ A → lim_φ B` applying a `δ`-map `f : A → B` to every coefficient. -/
def map (f : A →+* B) (hf : IsDeltaMap p f) : limPerfection p A →+* limPerfection p B :=
  (RingHom.pi fun n ↦ f.comp (coeff p A n)).codRestrict _ fun a n ↦ by
    simp only [RingHom.pi_apply, RingHom.comp_apply, ← hf.map_frobenius, frobenius_coeff_succ]

@[simp]
theorem coeff_map (f : A →+* B) (hf : IsDeltaMap p f) (n : ℕ) (a : limPerfection p A) :
    coeff p B n (map f hf a) = f (coeff p A n a) :=
  (rfl)

/-- The map induced by a `δ`-map is a `δ`-map. -/
theorem isDeltaMap_map (f : A →+* B) (hf : IsDeltaMap p f) : IsDeltaMap p (map f hf) :=
  ⟨fun a ↦ ext fun n ↦ by simp [hf.map_delta]⟩

variable (p A) in
@[simp]
theorem map_id : map (RingHom.id A) (isDeltaMap_id p A) = RingHom.id _ :=
  RingHom.ext fun a ↦ ext fun n ↦ by simp

theorem map_comp (g : B →+* C) (hg : IsDeltaMap p g) (f : A →+* B) (hf : IsDeltaMap p f) :
    map (g.comp f) (hg.comp hf) = (map g hg).comp (map f hf) :=
  RingHom.ext fun a ↦ ext fun n ↦ by simp

end Map

section Lift

variable {P : Type*} [CommRing P] [DeltaRing p P] (hP : IsPerfect p P)

/-- The ring homomorphism `x ↦ (g (φ⁻ⁿ x))_n` into `lim_φ A`, for a `δ`-map `g : P → A` out of a
perfect `δ`-ring. -/
private noncomputable def liftRingHom (g : P →+* A) (hg : IsDeltaMap p g) :
    P →+* limPerfection p A :=
  (RingHom.pi fun n ↦ g.comp ((hP.frobeniusEquiv.symm : P →+* P) ^ n)).codRestrict _ fun x n ↦ by
    simp only [RingHom.pi_apply, RingHom.comp_apply, RingHom.coe_pow, RingHom.coe_coe,
      Function.iterate_succ_apply', ← hg.map_frobenius, IsPerfect.frobenius_frobeniusEquiv_symm]

private theorem coeff_liftRingHom (g : P →+* A) (hg : IsDeltaMap p g) (x : P) (n : ℕ) :
    coeff p A n (liftRingHom hP g hg x) = g (hP.frobeniusEquiv.symm^[n] x) :=
  (rfl)

private theorem isDeltaMap_liftRingHom (g : P →+* A) (hg : IsDeltaMap p g) :
    IsDeltaMap p (liftRingHom hP g hg) :=
  IsDeltaMap.codRestrict _ _ (IsDeltaMap.pi fun n ↦ hg.comp ⟨fun x ↦ by
    rw [RingHom.coe_pow, RingHom.coe_coe,
      Function.Commute.iterate_right (f := delta p) hP.delta_frobeniusEquiv_symm n x]⟩) _

/-- The coefficients of a `δ`-map `f : P → lim_φ A` out of a perfect `δ`-ring are determined by
its zeroth coefficient: `f(x)_n = f(φ⁻ⁿ x)_0`. -/
private theorem coeff_eq_coeff_zero {f : P →+* limPerfection p A} (hf : IsDeltaMap p f) (n : ℕ)
    (x : P) : coeff p A n (f x) = coeff p A 0 (f (hP.frobeniusEquiv.symm^[n] x)) := by
  induction n generalizing x with
  | zero => rw [Function.iterate_zero_apply]
  | succ n ih =>
    conv_lhs =>
      rw [← hP.frobenius_frobeniusEquiv_symm x, hf.map_frobenius, coeff_succ_frobenius]
    rw [ih, Function.iterate_succ_apply]

variable (p A) in
/-- **The hom-set bijection of the adjunction between `lim_φ` and the inclusion of perfect
`δ`-rings**: for a perfect `δ`-ring `P`, `δ`-maps `P → A` correspond to `δ`-maps `P → lim_φ A`,
by composing with the zeroth coefficient (Bhatt and Scholze, *Prisms and prismatic cohomology*,
Remark 2.27). -/
noncomputable def lift :
    {g : P →+* A // IsDeltaMap p g} ≃ {f : P →+* limPerfection p A // IsDeltaMap p f} where
  toFun g := ⟨liftRingHom hP g.val g.property, isDeltaMap_liftRingHom hP g.val g.property⟩
  invFun f := ⟨(coeff p A 0).comp f.val, (isDeltaMap_coeff p A 0).comp f.property⟩
  left_inv g := Subtype.ext (RingHom.ext fun x ↦ by
    rw [RingHom.comp_apply, coeff_liftRingHom, Function.iterate_zero_apply])
  right_inv f := Subtype.ext (RingHom.ext fun x ↦ ext fun n ↦ by
    rw [coeff_liftRingHom, coeff_eq_coeff_zero hP f.property n x, RingHom.comp_apply])

/-- The `n`-th coefficient of the `δ`-map `P → lim_φ A` attached to `g` is `x ↦ g (φ⁻ⁿ x)`. -/
@[simp]
theorem coeff_lift (g : {g : P →+* A // IsDeltaMap p g}) (n : ℕ) (x : P) :
    coeff p A n ((lift p A hP g).val x) = g.val (hP.frobeniusEquiv.symm^[n] x) :=
  coeff_liftRingHom hP g.val g.property x n

/-- The `δ`-map `P → lim_φ A` attached to `g` has zeroth coefficient `g`. -/
theorem coeff_zero_lift (g : {g : P →+* A // IsDeltaMap p g}) (x : P) :
    coeff p A 0 ((lift p A hP g).val x) = g.val x := by
  rw [coeff_lift, Function.iterate_zero_apply]

/-- The `δ`-map `P → A` attached to `f : P → lim_φ A` is its zeroth coefficient. -/
@[simp]
theorem lift_symm_apply (f : {f : P →+* limPerfection p A // IsDeltaMap p f}) (x : P) :
    ((lift p A hP).symm f).val x = coeff p A 0 (f.val x) :=
  (rfl)

end Lift

section Perfect

variable (hA : IsPerfect p A)

/-- **For a perfect `δ`-ring `A`, the zeroth coefficient is an isomorphism `lim_φ A ≃+* A`**: the
counit of the adjunction is an isomorphism on perfect `δ`-rings. -/
noncomputable def coeffZeroEquiv : limPerfection p A ≃+* A :=
  RingEquiv.ofRingHom (coeff p A 0) (lift p A hA ⟨RingHom.id A, isDeltaMap_id p A⟩).val
    (RingHom.ext fun x ↦ by rw [RingHom.comp_apply, coeff_zero_lift])
    (RingHom.ext fun a ↦ ext fun n ↦ by
      rw [RingHom.comp_apply, coeff_lift, RingHom.id_apply, RingHom.id_apply]
      induction n with
      | zero => rw [Function.iterate_zero_apply]
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, ← frobenius_coeff_succ a n,
          IsPerfect.frobeniusEquiv_symm_frobenius])

/-- `coeffZeroEquiv` is the zeroth coefficient. -/
@[simp]
theorem coeffZeroEquiv_apply (a : limPerfection p A) : coeffZeroEquiv hA a = coeff p A 0 a :=
  (rfl)

/-- The inverse of `coeffZeroEquiv` sends `x` to the sequence `(φ⁻ⁿ x)_n`. -/
@[simp]
theorem coeff_coeffZeroEquiv_symm (x : A) (n : ℕ) :
    coeff p A n ((coeffZeroEquiv hA).symm x) = hA.frobeniusEquiv.symm^[n] x :=
  coeff_lift hA _ n x

/-- The inverse of `coeffZeroEquiv` is a left inverse of the zeroth coefficient. -/
@[simp]
theorem coeffZeroEquiv_symm_coeff_zero (a : limPerfection p A) :
    (coeffZeroEquiv hA).symm (coeff p A 0 a) = a := by
  rw [RingEquiv.symm_apply_eq, coeffZeroEquiv_apply]

/-- `coeffZeroEquiv` is a `δ`-map. -/
theorem isDeltaMap_coeffZeroEquiv :
    IsDeltaMap p (coeffZeroEquiv hA : limPerfection p A →+* A) :=
  isDeltaMap_coeff p A 0

/-- The inverse of `coeffZeroEquiv` is a `δ`-map. -/
theorem isDeltaMap_coeffZeroEquiv_symm :
    IsDeltaMap p ((coeffZeroEquiv hA).symm : A →+* limPerfection p A) :=
  (lift p A hA ⟨RingHom.id A, isDeltaMap_id p A⟩).property

end Perfect

end limPerfection

end TauCeti.DeltaRing
