/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Group.Pow
public import TauCeti.Algebra.GroupWithZero.Basic
public import TauCeti.RingTheory.Perfection

/-!
# Roots of elements of perfect rings

Let `R` be a perfect ring of exponential characteristic `p`. Every `x ∈ R` has a unique
`p ^ n`-th root `(iterateFrobeniusEquiv R p n).symm x` for each `n`. This file records how these
roots relate to each other, the fact that `R` is reduced when `p` is prime, and the fact that
`p`-th powers can be cancelled from annihilation relations.

## Main results

* `PerfectRing.of_subsingleton`: a trivial monoid, for instance the zero ring, is perfect.
* `PerfectRing.pi`: a product of perfect monoids is perfect.
* `PerfectRing.of_dvd`: bijectivity of the `n`-th power map passes to the divisors of `n`.
* `MulEquiv.perfectRing`: a multiplicative equivalence preserves bijectivity of the
  `p`-th power map.
* `PerfectRing.of_forall_eq_iff`: an intersection of perfect monoids is perfect.
* `PerfectRing.injective_pow_of_submonoidClass`: the `p`-th power map is injective on any
  submonoid of a perfect monoid.
* `PerfectRing.mem_of_pow_mem`: a perfect submonoid of a perfect monoid is closed under
  `p ^ k`-th roots.
* `AlgHom.perfectRing_range`: the range of an algebra homomorphism between perfect rings is
  perfect.
* `Subalgebra.perfectRing_saturation`: the saturation of a perfect subalgebra of a perfect ring
  by any submonoid contained in it is perfect.
* `TauCeti.zpow_powMulEquiv_neg_add_one_pow`: in a perfect monoid, the `p`-th power of the
  `(i + 1)`-st iterated `p`-th root is the `i`-th one, for `i : ℤ`.
* `TauCeti.iterateFrobeniusEquiv_symm_pow`: the `p ^ n`-th power of the `p ^ n`-th root of `x`
  is `x`.
* `TauCeti.iterateFrobeniusEquiv_symm_add_pow`: the `p ^ n`-th power of the `p ^ (m + n)`-th root
  of `x` is its `p ^ m`-th root.
* `TauCeti.iterateFrobeniusEquiv_symm_succ_pow`: the `p`-th power of the `p ^ (n + 1)`-th root
  of `x` is its `p ^ n`-th root.
* `TauCeti.iterateFrobeniusEquiv_symm_zero_apply`: the zeroth inverse Frobenius iterate is the
  identity.
* `TauCeti.iterateFrobeniusEquiv_symm_apply_eq_iterate`: `(iterateFrobeniusEquiv R p n).symm x` is
  `((frobeniusEquiv R p).symm^[n]) x`.
* `RingHom.map_iterateFrobeniusEquiv_symm`: ring homomorphisms between perfect rings commute with
  inverse iterated Frobenius.
* `TauCeti.iterateFrobenius_comp_surjective`: every ring homomorphism to a perfect ring factors
  through each power of its Frobenius.
* `Subring.coe_iterateFrobeniusEquiv_symm`: coercion from a perfect subring commutes with
  inverse iterated Frobenius.
* `TauCeti.iterateFrobeniusEquiv_symm_dvd_of_le`: deeper roots of `x` divide shallower ones.
* `TauCeti.isReduced_of_perfectRing_of_ne_one`: a ring on which `x ↦ x ^ n` is bijective for some
  `n ≠ 1` is reduced.
* `TauCeti.isReduced_of_perfectRing_of_natCast_eq_zero`: a ring in which `p = 0` and `x ↦ x ^ p` is
  bijective is reduced.
* `TauCeti.isReduced_of_perfectRing`: a ring which is perfect for a prime exponent is reduced.
* `TauCeti.mul_eq_zero_of_mul_pow_eq_zero_of_perfectRing`: `a * b ^ p = 0` implies `a * b = 0`.
* `TauCeti.mul_iterateFrobeniusEquiv_symm_succ_eq_zero`: an element killing the `p ^ n`-th root
  of `x` also kills its `p ^ (n + 1)`-th root.
* `TauCeti.frobeniusEquiv_symm_smul`: over a perfect ring of scalars, `p`-th roots are semilinear
  along the `p`-th root of the scalars.
* `TauCeti.isRadical_iff_frobeniusEquiv_symm_mem`: an ideal is radical exactly when it contains
  the `p`-th roots of its elements.
* `TauCeti.frobeniusEquiv_symm_sub_one_pow`: in exponential characteristic `p`, `x ^ (1 / p) - 1`
  is a `p`-th root of `x - 1`.
* `Ideal.IsRadical.sup`, `Ideal.IsRadical.map`, `Ideal.IsRadical.map_inf`: sums of radical ideals
  are radical, and extension along a homomorphism of perfect rings preserves radical ideals and
  their intersections. The first fails for general rings: in `ℚ[x, y]` the sum of the radical
  ideals `(x)` and `(x - y ^ 2)` is `(x, y ^ 2)`, which is not radical.
* `Ideal.IsRadical.perfectRing_quotient`, `Ideal.Quotient.perfectRing_iff_isRadical`: the quotient
  of a perfect ring by a radical ideal is perfect, and in prime characteristic this characterizes
  radical ideals. `Ideal.IsRadical.perfectRing_quotient_of_natCast_eq_zero` is the version for rings
  with `p = 0`, which may be zero.

Every quotient of a perfect ring is semiperfect, by `Function.Surjective.surjective_pow`.

## Provenance

`AlgHom.perfectRing_range` and `Subalgebra.perfectRing_saturation` are adapted from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` (`perfectRing_saturation_range`).
-/

public section

/-- A trivial monoid is perfect for every exponent. In particular the zero ring is perfect, although
it has no exponential characteristic. -/
theorem PerfectRing.of_subsingleton (M : Type*) [Monoid M] [Subsingleton M] (p : ℕ) :
    PerfectRing M p :=
  ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩

/-- A product of perfect monoids is perfect. -/
instance PerfectRing.pi {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)] (p : ℕ)
    [∀ i, PerfectRing (M i) p] : PerfectRing (∀ i, M i) p :=
  ⟨.piMap fun _ ↦ PerfectRing.bijective_frobenius⟩

/-- If the `n`-th power map is bijective, so is the `p`-th power map for every divisor `p` of `n`.
In particular a monoid which is perfect for `p ^ f`, with `f ≠ 0`, is perfect for `p`. -/
theorem PerfectRing.of_dvd {M : Type*} [Monoid M] {p n : ℕ} (h : p ∣ n) [PerfectRing M n] :
    PerfectRing M p := by
  obtain ⟨c, rfl⟩ := h
  have hM := PerfectRing.bijective_frobenius (R := M) (p := p * c)
  refine ⟨.of_comp (f := (· ^ c)) ?_, .of_comp (g := (· ^ c)) ?_⟩
  · simpa only [Function.comp_def, ← pow_mul] using hM.injective
  · simpa only [Function.comp_def, ← pow_mul'] using hM.surjective

/-- A multiplicative equivalence transports bijectivity of the `p`-th power map. -/
theorem MulEquiv.perfectRing {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N)
    (p : ℕ) [PerfectRing M p] : PerfectRing N p := by
  refine ⟨(Function.Bijective.of_comp_iff (fun x : N ↦ x ^ p) e.bijective).mp ?_⟩
  have hcomm : (fun x : N ↦ x ^ p) ∘ e = e ∘ (fun x : M ↦ x ^ p) :=
    funext fun x ↦ (map_pow e x p).symm
  rw [hcomm]
  exact e.bijective.comp PerfectRing.bijective_frobenius

/-- **Intersections of perfect monoids are perfect.** Let `α : N → K` and `β : N → L` be the
pullback of `φ : K → M` and `ψ : L → M`, with `α` injective. If `K` and `L` are perfect and the
`p`-th power map is injective on `M`, then `N` is perfect. -/
theorem PerfectRing.of_forall_eq_iff {N K L M : Type*} [Monoid N] [Monoid K] [Monoid L] [Monoid M]
    {p : ℕ} [PerfectRing K p] [PerfectRing L p] {α : N →* K} {β : N →* L} {φ : K →* M}
    {ψ : L →* M} (hα : Function.Injective α) (hM : Function.Injective fun x : M ↦ x ^ p)
    (h : ∀ a b, φ a = ψ b ↔ ∃ c, α c = a ∧ β c = b) : PerfectRing N p := by
  have hK := PerfectRing.bijective_frobenius (R := K) (p := p)
  have hL := PerfectRing.bijective_frobenius (R := L) (p := p)
  refine ⟨fun a b hab ↦ hα (hK.1 (by simpa using congrArg α hab)), fun a ↦ ?_⟩
  obtain ⟨b, hb⟩ := hK.2 (α a)
  obtain ⟨c, hc⟩ := hL.2 (β a)
  obtain ⟨d, rfl, rfl⟩ := (h b c).1 <| hM <| by
    simpa [← map_pow, hb, hc] using (h _ _).2 ⟨a, rfl, rfl⟩
  exact ⟨d, hα (by simpa using hb)⟩

/-- The `p`-th power map is injective on any submonoid of a perfect monoid. -/
theorem PerfectRing.injective_pow_of_submonoidClass {A T : Type*} [Monoid A]
    [SetLike T A] [SubmonoidClass T A] {p : ℕ} [PerfectRing A p] (t : T) :
    Function.Injective fun x : t ↦ x ^ p := fun _ _ h ↦
  Subtype.ext <| (PerfectRing.bijective_frobenius (R := A) (p := p)).injective <| by
    simpa only [SubmonoidClass.coe_pow] using congrArg Subtype.val h

/-- A perfect submonoid `S` of a perfect monoid is closed under `p ^ k`-th roots: if `x ^ p ^ k`
lies in `S`, so does `x`. -/
theorem PerfectRing.mem_of_pow_mem {A T : Type*} [Monoid A] [SetLike T A] [SubmonoidClass T A]
    {p : ℕ} [PerfectRing A p] (S : T) [PerfectRing S p] (k : ℕ) {x : A} (hx : x ^ p ^ k ∈ S) :
    x ∈ S := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ, pow_mul] at hx
    obtain ⟨z, hz⟩ := (PerfectRing.bijective_frobenius (R := S) (p := p)).surjective ⟨_, hx⟩
    have hz' : (z : A) ^ p = (x ^ p ^ k) ^ p := by
      simpa only [SubmonoidClass.coe_pow] using congrArg Subtype.val hz
    have hzx := (PerfectRing.bijective_frobenius (R := A) (p := p)).injective hz'
    exact ih (hzx ▸ z.property)

/-- The range of an algebra homomorphism between perfect rings is perfect. -/
instance AlgHom.perfectRing_range {S R A : Type*} [CommSemiring S] [CommSemiring R]
    [CommSemiring A] [Algebra S R] [Algebra S A] {p : ℕ}
    [PerfectRing R p] [PerfectRing A p] (f : R →ₐ[S] A) : PerfectRing f.range p where
  bijective_frobenius := by
    refine ⟨PerfectRing.injective_pow_of_submonoidClass f.range, fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨r, rfl⟩ := f.mem_range.mp hy
    obtain ⟨r', rfl⟩ := (PerfectRing.bijective_frobenius (R := R) (p := p)).surjective r
    exact ⟨⟨f r', f.mem_range.mpr ⟨r', rfl⟩⟩,
      Subtype.ext ((SubmonoidClass.coe_pow _ p).trans (map_pow f r' p).symm)⟩

/-- The saturation of a perfect subalgebra of a perfect ring by any submonoid contained in it is
again a perfect ring. -/
instance Subalgebra.perfectRing_saturation {S A : Type*} [CommSemiring S] [CommSemiring A]
    [Algebra S A] {p : ℕ} [PerfectRing A p] (T : Subalgebra S A) [PerfectRing T p]
    (M : Submonoid A) (hM : M ≤ T.toSubmonoid) :
    PerfectRing (T.saturation M hM) p where
  bijective_frobenius := by
    refine ⟨PerfectRing.injective_pow_of_submonoidClass (T.saturation M hM), fun ⟨z, hz⟩ ↦ ?_⟩
    obtain rfl | hp := eq_or_ne p 0
    · obtain ⟨y, hy⟩ := (PerfectRing.bijective_frobenius (R := A) (p := 0)).surjective z
      exact ⟨1, Subtype.ext (by simpa using hy)⟩
    · obtain ⟨y, rfl⟩ := (PerfectRing.bijective_frobenius (R := A) (p := p)).surjective z
      obtain ⟨m, hm, hmy⟩ := hz
      have hmem : m ^ (p - 1) * (m * y ^ p) ∈ T := mul_mem (pow_mem (hM hm) (p - 1)) hmy
      obtain ⟨⟨t, ht⟩, htp⟩ :=
        (PerfectRing.bijective_frobenius (R := T) (p := p)).surjective ⟨_, hmem⟩
      have ht' : t ^ p = m ^ (p - 1) * (m * y ^ p) := by
        simpa only [SubmonoidClass.coe_pow] using congrArg Subtype.val htp
      have hty : t = m * y := (PerfectRing.bijective_frobenius (R := A) (p := p)).injective <| by
        calc t ^ p = m ^ (p - 1) * m * y ^ p := by rw [ht']; ring
          _ = (m * y) ^ p := by rw [pow_sub_one_mul hp, mul_pow]
      exact ⟨⟨y, m, hm, hty ▸ ht⟩, Subtype.ext (SubmonoidClass.coe_pow _ p)⟩

namespace TauCeti

/-- In a perfect monoid, the `p`-th power of the `(i + 1)`-st iterated `p`-th root is the `i`-th
one, for `i : ℤ`. -/
theorem zpow_powMulEquiv_neg_add_one_pow {M : Type*} [CommMonoid M] {p : ℕ} [PerfectRing M p]
    (a : M) (i : ℤ) : ((powMulEquiv M p ^ (-(i + 1))) a) ^ p = (powMulEquiv M p ^ (-i)) a := by
  rw [← powMulEquiv_apply, ← MulAut.mul_apply, ← zpow_one_add, neg_add_rev, add_neg_cancel_left]

variable {R : Type*} [CommSemiring R] {p : ℕ} [ExpChar R p] [PerfectRing R p]

/-- The `p ^ n`-th power of the `p ^ n`-th root of `x` is `x`. -/
@[simp]
theorem iterateFrobeniusEquiv_symm_pow (x : R) (n : ℕ) :
    (iterateFrobeniusEquiv R p n).symm x ^ p ^ n = x := by
  rw [← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]

/-- The `p ^ n`-th power of the `p ^ (m + n)`-th root of `x` is its `p ^ m`-th root. -/
@[simp]
theorem iterateFrobeniusEquiv_symm_add_pow (x : R) (m n : ℕ) :
    (iterateFrobeniusEquiv R p (m + n)).symm x ^ p ^ n = (iterateFrobeniusEquiv R p m).symm x := by
  rw [add_comm, iterateFrobeniusEquiv_symm_add_apply, ← iterateFrobeniusEquiv_def,
    RingEquiv.apply_symm_apply]

/-- The `p`-th power of the `p ^ (n + 1)`-th root of `x` is its `p ^ n`-th root. -/
@[simp]
theorem iterateFrobeniusEquiv_symm_succ_pow (x : R) (n : ℕ) :
    (iterateFrobeniusEquiv R p (n + 1)).symm x ^ p = (iterateFrobeniusEquiv R p n).symm x := by
  rw [← iterateFrobeniusEquiv_symm_add_pow x n 1, pow_one]

-- Not `@[simp]`: `simp` already reduces the LHS via `iterateFrobeniusEquiv_zero`,
-- `RingEquiv.symm_refl`, and `RingEquiv.refl_apply`.
/-- The zeroth inverse Frobenius iterate acts as the identity. -/
theorem iterateFrobeniusEquiv_symm_zero_apply (x : R) :
    (iterateFrobeniusEquiv R p 0).symm x = x := by
  rw [iterateFrobeniusEquiv_zero, RingEquiv.symm_refl, RingEquiv.refl_apply]

/-- The inverse of `iterateFrobeniusEquiv R p n` agrees pointwise with `n`-fold iteration of
`(frobeniusEquiv R p).symm`. -/
theorem iterateFrobeniusEquiv_symm_apply_eq_iterate (x : R) (n : ℕ) :
    (iterateFrobeniusEquiv R p n).symm x = ((frobeniusEquiv R p).symm^[n]) x := by
  rw [iterateFrobeniusEquiv_symm, RingAut.coe_pow]

/-- Ring homomorphisms between perfect rings of the same exponential characteristic commute with
taking `p ^ n`-th roots. -/
@[simp]
theorem _root_.RingHom.map_iterateFrobeniusEquiv_symm {S : Type*} [CommSemiring S]
    [ExpChar S p] [PerfectRing S p] (f : R →+* S) (n : ℕ) (x : R) :
    f ((iterateFrobeniusEquiv R p n).symm x) = (iterateFrobeniusEquiv S p n).symm (f x) := by
  rw [iterateFrobeniusEquiv_symm_apply_eq_iterate, iterateFrobeniusEquiv_symm_apply_eq_iterate,
    RingHom.map_iterate_frobeniusEquiv_symm]

/-- Every ring homomorphism from `A` to a perfect ring `K` factors through the `n`-th power of the
Frobenius of `K`. -/
theorem iterateFrobenius_comp_surjective (A K : Type*) [NonAssocSemiring A] [CommSemiring K]
    (p : ℕ) [ExpChar K p] [PerfectRing K p] (n : ℕ) :
    Function.Surjective fun ψ : A →+* K ↦ (iterateFrobenius K p n).comp ψ := fun ψ ↦
  ⟨((iterateFrobeniusEquiv K p n).symm : K →+* K).comp ψ,
    RingHom.ext fun x ↦ (iterateFrobeniusEquiv K p n).apply_symm_apply (ψ x)⟩

/-- Coercion from a perfect subring commutes with taking `p ^ n`-th roots. -/
@[simp, norm_cast]
theorem _root_.Subring.coe_iterateFrobeniusEquiv_symm {R : Type*} [CommRing R] {p : ℕ}
    [ExpChar R p] [PerfectRing R p] (S : Subring R) [ExpChar S p] [PerfectRing S p]
    (a : S) (n : ℕ) :
    ((iterateFrobeniusEquiv S p n).symm a : R) = (iterateFrobeniusEquiv R p n).symm a :=
  S.subtype.map_iterateFrobeniusEquiv_symm n a

/-- Deeper roots of `x` divide shallower ones: the `p ^ n`-th root of `x` divides its
`p ^ m`-th root when `m ≤ n`. -/
theorem iterateFrobeniusEquiv_symm_dvd_of_le (x : R) {m n : ℕ} (h : m ≤ n) :
    (iterateFrobeniusEquiv R p n).symm x ∣ (iterateFrobeniusEquiv R p m).symm x :=
  dvd_of_compatible_roots (r := fun n ↦ (iterateFrobeniusEquiv R p n).symm x)
    (iterateFrobeniusEquiv_symm_succ_pow x) h

/-- If `x ↦ x ^ n` is bijective on `R` for some `n ≠ 1`, then `R` is reduced: for `n ≥ 2`, if
`x ^ n = 0 = 0 ^ n` then `x = 0`. For `n = 0` such an `R` is trivial. -/
theorem isReduced_of_perfectRing_of_ne_one {R : Type*} [MonoidWithZero R] {n : ℕ} [PerfectRing R n]
    (hn : n ≠ 1) : IsReduced R := by
  have hinj := (PerfectRing.bijective_frobenius (R := R) (p := n)).1
  rcases eq_or_ne n 0 with rfl | hn₀
  · have : Subsingleton R := ⟨fun x y ↦ hinj (by simp)⟩
    infer_instance
  · exact (isReduced_iff_pow_one_lt n (by lia)).2 fun x hx ↦ hinj (by simp [hx, hn₀])

omit [ExpChar R p] in
/-- A ring in which `p = 0` and `x ↦ x ^ p` is bijective is reduced. For `p = 0` and `p = 1` such a
ring is trivial. -/
theorem isReduced_of_perfectRing_of_natCast_eq_zero (h : (p : R) = 0) : IsReduced R := by
  rcases eq_or_ne p 1 with rfl | hp
  · have : Subsingleton R := subsingleton_of_zero_eq_one (by simpa using h.symm)
    infer_instance
  · exact isReduced_of_perfectRing_of_ne_one hp

/-- If `x ↦ x ^ p` is bijective on `R` for a prime `p`, then `R` is reduced. In particular, a
perfect ring in which `p = 0` is reduced. -/
theorem isReduced_of_perfectRing (R : Type*) [MonoidWithZero R] (p : ℕ) [hp : Fact p.Prime]
    [PerfectRing R p] : IsReduced R :=
  isReduced_of_perfectRing_of_ne_one hp.out.ne_one

omit [ExpChar R p] in
/-- In a perfect ring for the exponent `p`, if `a` kills `b ^ p` then `a` kills
`b`. -/
theorem mul_eq_zero_of_mul_pow_eq_zero_of_perfectRing {a b : R} (h : a * b ^ p = 0) :
    a * b = 0 := by
  -- Frobenius is injective; for `p = 0` it is constant, so `R` is trivial.
  have hinj := (PerfectRing.bijective_frobenius (R := R) (p := p)).1
  cases p with
  | zero => exact hinj (by simp : (a * b) ^ 0 = (0 : R) ^ 0)
  | succ q =>
    refine hinj (show (a * b) ^ (q + 1) = (0 : R) ^ (q + 1) by
      rw [mul_pow, zero_pow q.succ_ne_zero,
        show a ^ (q + 1) * b ^ (q + 1) = a ^ q * (a * b ^ (q + 1)) by ring, h, mul_zero])

/-- If `c` kills the `p ^ n`-th root of `x`, then it kills the `p ^ (n + 1)`-th root of `x`. -/
theorem mul_iterateFrobeniusEquiv_symm_succ_eq_zero {x c : R} {n : ℕ}
    (h : c * (iterateFrobeniusEquiv R p n).symm x = 0) :
    c * (iterateFrobeniusEquiv R p (n + 1)).symm x = 0 := by
  -- The `p ^ n`-th root is the `p`-th power of the `p ^ (n + 1)`-th root.
  rw [← iterateFrobeniusEquiv_symm_succ_pow x n] at h
  exact mul_eq_zero_of_mul_pow_eq_zero_of_perfectRing h

/-- If `c` kills the `p ^ n`-th root of `x`, then it kills every positive power of the
`p ^ (n + 1)`-th root of `x`. -/
theorem mul_iterateFrobeniusEquiv_symm_succ_pow_eq_zero {x c : R} {n k : ℕ} (hk : k ≠ 0)
    (h : c * (iterateFrobeniusEquiv R p n).symm x = 0) :
    c * (iterateFrobeniusEquiv R p (n + 1)).symm x ^ k = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pow_succ', ← mul_assoc, mul_iterateFrobeniusEquiv_symm_succ_eq_zero h, zero_mul]

/-- Over a perfect ring of scalars `A`, the `p`-th root of `R` is semilinear along the `p`-th root
of `A`: `(a • x) ^ (1 / p) = a ^ (1 / p) • x ^ (1 / p)`. -/
theorem frobeniusEquiv_symm_smul {A : Type*} [CommSemiring A] [ExpChar A p] [PerfectRing A p]
    [Algebra A R] (a : A) (x : R) :
    (frobeniusEquiv R p).symm (a • x) =
      (frobeniusEquiv A p).symm a • (frobeniusEquiv R p).symm x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, RingHom.map_frobeniusEquiv_symm]

/-- In a perfect ring of exponential characteristic `p`, `x ^ (1 / p) - 1` is a `p`-th root of
`x - 1`. -/
theorem frobeniusEquiv_symm_sub_one_pow {A : Type*} [CommRing A] [ExpChar A p] [PerfectRing A p]
    (x : A) : ((frobeniusEquiv A p).symm x - 1) ^ p = x - 1 := by
  rw [sub_pow_expChar_of_commute _ (Commute.one_right _), one_pow, frobeniusEquiv_symm_pow_p]

variable (p) [Fact p.Prime]

/-- In a perfect ring of prime characteristic `p`, an ideal is radical exactly when it contains
the `p`-th roots of its elements. -/
theorem isRadical_iff_frobeniusEquiv_symm_mem {I : Ideal R} :
    I.IsRadical ↔ ∀ x ∈ I, (frobeniusEquiv R p).symm x ∈ I := by
  rw [Ideal.isRadical_iff_pow_one_lt p (Fact.out : p.Prime).one_lt]
  refine ⟨fun h x hx ↦ h _ ?_, fun h x hx ↦ ?_⟩
  · rwa [← frobenius_def, frobenius_apply_frobeniusEquiv_symm]
  · simpa using h _ hx

end TauCeti

namespace Ideal.IsRadical

open TauCeti

variable {R S F : Type*} [CommSemiring R] [CommSemiring S] {I J : Ideal R}

/-- In a perfect ring of prime characteristic, the sum of two radical ideals is radical: taking
`p`-th roots is additive. -/
theorem sup (p : ℕ) [Fact p.Prime] [ExpChar R p] [PerfectRing R p] (hI : I.IsRadical)
    (hJ : J.IsRadical) : (I ⊔ J).IsRadical := by
  refine (isRadical_iff_frobeniusEquiv_symm_mem p).mpr fun x hx ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact add_mem (mem_sup_left ((isRadical_iff_frobeniusEquiv_symm_mem p).mp hI a ha))
    (mem_sup_right ((isRadical_iff_frobeniusEquiv_symm_mem p).mp hJ b hb))

variable [FunLike F R S] [RingHomClass F R S]

/-- The extension of a radical ideal along a homomorphism of perfect rings of prime
characteristic is radical. -/
theorem map (p : ℕ) [Fact p.Prime] [ExpChar R p] [PerfectRing R p] [ExpChar S p]
    [PerfectRing S p] (hI : I.IsRadical) (φ : F) : (I.map (φ : R →+* S)).IsRadical := by
  refine (isRadical_iff_frobeniusEquiv_symm_mem p).mpr fun y hy ↦ ?_
  -- Taking `p`-th roots commutes with `φ` and preserves `I`, hence preserves `I.map φ`.
  refine (map_le_iff_le_comap.mpr fun x hx ↦ ?_ : I.map (φ : R →+* S) ≤ (I.map (φ : R →+* S)).comap
    ((frobeniusEquiv S p).symm : S →+* S)) hy
  rw [mem_comap, mem_comap, RingHom.coe_coe (frobeniusEquiv S p).symm,
    ← RingHom.map_frobeniusEquiv_symm]
  exact mem_map_of_mem _ ((isRadical_iff_frobeniusEquiv_symm_mem p).mp hI x hx)

/-- Extension along a homomorphism of perfect rings of prime characteristic commutes with
intersections of radical ideals. -/
theorem map_inf (p : ℕ) [Fact p.Prime] [ExpChar R p] [PerfectRing R p] [ExpChar S p]
    [PerfectRing S p] (hI : I.IsRadical) (hJ : J.IsRadical) (φ : F) :
    (I ⊓ J).map (φ : R →+* S) = I.map (φ : R →+* S) ⊓ J.map (φ : R →+* S) := by
  refine le_antisymm (map_inf_le _) ?_
  calc I.map (φ : R →+* S) ⊓ J.map (φ : R →+* S) ≤ ((I * J).map (φ : R →+* S)).radical := by
        rw [Ideal.map_mul, radical_mul]
        exact inf_le_inf le_radical le_radical
    _ ≤ ((I ⊓ J).map (φ : R →+* S)).radical := radical_mono (map_mono mul_le_inf)
    _ = (I ⊓ J).map (φ : R →+* S) := ((hI.inf hJ).map p φ).radical

/-- The quotient of a perfect ring of exponential characteristic `p` by a radical ideal is perfect,
including the degenerate case `I = ⊤`. -/
theorem perfectRing_quotient {A : Type*} [CommRing A] (p : ℕ) [ExpChar A p] [PerfectRing A p]
    {I : Ideal A} (hI : I.IsRadical) : PerfectRing (A ⧸ I) p where
  bijective_frobenius := by
    refine ⟨?_, fun x ↦ ?_⟩
    · intro x y h
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      dsimp only at h
      rw [← map_pow, ← map_pow, Ideal.Quotient.eq] at h
      exact Ideal.Quotient.eq.mpr (hI ⟨p, by rwa [sub_pow_expChar]⟩)
    · exact Ideal.Quotient.mk_surjective.surjective_pow
        (PerfectRing.bijective_frobenius (p := p)).2 x

/-- The quotient of a perfect ring with `p = 0`, for a prime `p`, by a radical ideal is perfect.
This is `Ideal.IsRadical.perfectRing_quotient` with the zero ring allowed. -/
theorem perfectRing_quotient_of_natCast_eq_zero {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]
    [PerfectRing A p] (hp : (p : A) = 0) {I : Ideal A} (hI : I.IsRadical) :
    PerfectRing (A ⧸ I) p := by
  rcases subsingleton_or_nontrivial A with _ | _
  · have : Subsingleton (A ⧸ I) := Ideal.Quotient.mk_surjective.subsingleton
    exact .of_subsingleton _ p
  · have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
    exact hI.perfectRing_quotient p

end Ideal.IsRadical

namespace Ideal.Quotient

/-- For an ideal `I` of a perfect ring `A` of prime characteristic `p`, the quotient `A ⧸ I` is
perfect if and only if `I` is radical. -/
@[simp]
theorem perfectRing_iff_isRadical {A : Type*} [CommRing A] (p : ℕ) [hp : Fact p.Prime]
    [ExpChar A p] [PerfectRing A p] {I : Ideal A} :
    PerfectRing (A ⧸ I) p ↔ I.IsRadical := by
  refine ⟨fun _ ↦ (Ideal.isRadical_iff_pow_one_lt p hp.out.one_lt).mpr fun x hx ↦ ?_,
    fun hI ↦ hI.perfectRing_quotient p⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
  exact PerfectRing.bijective_frobenius.1
    (by rw [← map_pow, hx, zero_pow hp.out.ne_zero] :
      (Ideal.Quotient.mk I x) ^ p = (0 : A ⧸ I) ^ p)

end Ideal.Quotient
