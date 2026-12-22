/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.RingTheory.DividedPowers.Padic
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal

/-!
# Divided powers induced from an overring

When every factorial `n !` is a unit of a commutative semiring `B`, every ideal of `B` carries the
divided powers `x ↦ x ^ n / n!`. Divided powers on an ideal of a subring of such a `B` are then
inherited from `B`, as soon as `x ^ n / n!` lies in the subring ideal for every element `x` of that
ideal and every `n ≥ 1` (for `n = 0` it is `1`, which lies in the subring). This is how
divided power envelopes are built inside a localization in which the factorials become units,
for instance the principal Fontaine envelope inside `A[1/p]` for a `ℤ_[p]`-algebra `A`.

Mathlib's `DividedPowers.ofInjective` induces divided powers on an ideal `I` of `A` along an
injective ring map `f : A →+* B`, from divided powers on `I.map f`, provided that each divided
power `hJ.dpow n (f x)` with `x ∈ I` is the image of an element of `A` which lies in `I` when
`n ≠ 0`. This file shows that this condition only has to be checked on a set of generators of
`I` that `f` maps into `J`. When every factorial is a regular element of `B`, `f` is then a
divided power morphism by `DividedPowers.isDPMorphism_of_isSMulRegular_factorial`, in
`TauCeti.RingTheory.DividedPowers.DPMorphism`.

More generally, divided powers `γ` on an ideal `J` of `B` restrict along an injective ring map
`f : A →+* B` to every ideal `I` of `A` with `f(I) ⊆ J` that is stable, that is,
`γₙ(f(x)) ∈ f(I)` for all `x ∈ I` and `n ≠ 0`; then `f` is a divided power morphism, and this is the
only divided power structure on `I` for which it is one. Stability is not automatic: in `ℚ`, with
`γₙ(x) = xⁿ / n!` on the unit ideal, the ideal `3ℤ` of `ℤ` is not stable, since `γ₃(3) = 9 / 2`.
`DividedPowers.ofInjective` treats the case `I.map f = J`; `DividedPowers.comapOfInjective` only
assumes `I.map f ≤ J`, which is the case of a subring `A` of `B`.

Divided powers are unique on an ideal of a ring in which every factorial is a regular element,
since `n! • dpow n x = x ^ n`; this applies to every subring of a ring in which the factorials are
units.

## Main definitions

* `DividedPowers.ofIsUnitFactorial`: the divided powers `x ↦ x ^ n / n!` on an ideal of a
  semiring in which every factorial is a unit.
* `DividedPowers.comapOfInjective`: the divided powers on a stable ideal `I` of `A`, restricted
  along an injective ring map `f : A →+* B` from a divided power structure on `J ⊇ f(I)`.

## Main results

* `DividedPowers.ofIsUnitFactorial_dpow`: the formula for `DividedPowers.ofIsUnitFactorial`.
* `DividedPowers.exists_dpow_eq_of_mem_span`: the hypothesis of `DividedPowers.ofInjective` holds
  on an ideal as soon as it holds on a set of generators which `f` maps into `J`.
* `DividedPowers.map_ofInjective_dpow`: the divided powers `DividedPowers.ofInjective` are
  computed in `B`.
* `DividedPowers.map_comapOfInjective_dpow`, `DividedPowers.isDPMorphism_comapOfInjective`,
  `DividedPowers.eq_comapOfInjective_iff`: the restricted divided powers are computed in `B`, and
  they are the only divided powers on `I` making `f` a divided power morphism.
* `DividedPowers.isDPMorphism_comapOfInjective_iff`: a ring map into `A` is a divided power
  morphism for the restricted divided powers if and only if its composite with `f` is one for `γ`.
* `DividedPowers.eq_of_isSMulRegular_factorial`: divided powers are unique on an ideal of a ring
  in which every factorial is a regular element.

## References

The definition of `DividedPowers.ofIsUnitFactorial` follows Mathlib's
`DividedPowers.RatAlgebra.dividedPowers` (A. Chambert-Loir and M. I. de Frutos-Fernández), with
the invertibility of the factorials as a hypothesis in place of a `ℚ`-algebra structure, which
rings such as `A[1/p]` for a `ℤ_[p]`-algebra `A` do not carry as an instance. The span induction
in `DividedPowers.exists_dpow_eq_of_mem_span` follows Mathlib's
`DividedPowers.span_isSubDPIdeal_iff`.

* P. Berthelot and A. Ogus, *Notes on crystalline cohomology*, Princeton University Press, 1978,
  §3, Example 3.2(2) and Lemma 3.6.
* [Stacks Project, Tag 07GV](https://stacks.math.columbia.edu/tag/07GV).
-/

public section

open Finset Ideal Nat

namespace DividedPowers

section InvertibleFactorial

variable {B : Type*} [CommSemiring B]

/-- If every factorial is a unit of `B`, then every ideal `I` of `B` has the divided powers
`x ↦ x ^ n / n!`. Over a `ℚ`-algebra this is `DividedPowers.RatAlgebra.dividedPowers`. -/
noncomputable def ofIsUnitFactorial (h : ∀ n : ℕ, IsUnit (n ! : B)) (I : Ideal B) :
    DividedPowers I :=
  open scoped Classical in
  { dpow := OfInvertibleFactorial.dpow I
    dpow_null := OfInvertibleFactorial.dpow_null
    dpow_zero := OfInvertibleFactorial.dpow_zero
    dpow_one := OfInvertibleFactorial.dpow_one
    dpow_mem := fun hn hx ↦ OfInvertibleFactorial.dpow_mem hn hx
    dpow_add := fun {n} _ _ hx hy ↦
      OfInvertibleFactorial.dpow_add_of_lt (h _) n.lt_succ_self hx hy
    dpow_mul := OfInvertibleFactorial.dpow_mul
    mul_dpow := fun {m} k _ hx ↦
      OfInvertibleFactorial.dpow_mul_of_add_lt (h _) (m + k).lt_succ_self hx
    dpow_comp := fun hk hx ↦
      OfInvertibleFactorial.dpow_comp_of_mul_lt (h _) hk (lt_add_one _) hx }

/-- The divided powers `DividedPowers.ofIsUnitFactorial h I` are `x ↦ x ^ n / n!` on `I`. -/
theorem ofIsUnitFactorial_dpow (h : ∀ n : ℕ, IsUnit (n ! : B)) {I : Ideal B} (n : ℕ) {x : B}
    (hx : x ∈ I) : (ofIsUnitFactorial h I).dpow n x = Ring.inverse (n ! : B) * x ^ n := by
  classical
  exact OfInvertibleFactorial.dpow_eq_of_mem (I := I) (m := n) hx

end InvertibleFactorial

section Injective

variable {A B : Type*} [CommSemiring A] [CommSemiring B] {J : Ideal B}

/-- The hypothesis of `DividedPowers.ofInjective` holds on the ideal generated by a set `S` as soon
as it holds at every element of `S`: if `f` maps `S` into `J` and each positive divided power
`hJ.dpow n (f s)`, `s ∈ S`, is the image of an element of `Ideal.span S`, then so is
`hJ.dpow n (f x)` for every `x ∈ Ideal.span S` and `n ≠ 0`. -/
theorem exists_dpow_eq_of_mem_span (f : A →+* B) (hJ : DividedPowers J) {S : Set A}
    (hSJ : ∀ s ∈ S, f s ∈ J)
    (hS : ∀ n ≠ 0, ∀ s ∈ S, ∃ y ∈ span S, f y = hJ.dpow n (f s))
    (n : ℕ) {x : A} (hx : x ∈ span S) :
    ∃ (y : A) (_ : n ≠ 0 → y ∈ span S), f y = hJ.dpow n (f x) := by
  have hmemJ {z : A} (hz : z ∈ span S) : f z ∈ J := by
    have hz' := mem_map_of_mem f hz
    rw [map_span] at hz'
    exact (span_le.mpr (by rintro _ ⟨s, hs, rfl⟩; exact hSJ s hs)) hz'
  -- In degree `0` the divided power is `1 = f 1`.
  have hzero {z : A} (hz : z ∈ span S) :
      ∃ (y : A) (_ : (0 : ℕ) ≠ 0 → y ∈ span S), f y = hJ.dpow 0 (f z) :=
    ⟨1, fun h ↦ absurd rfl h, by rw [map_one, hJ.dpow_zero (hmemJ hz)]⟩
  induction hx using Submodule.span_induction generalizing n with
  | mem s hs =>
    obtain rfl | hn := eq_or_ne n 0
    · exact hzero (subset_span hs)
    · obtain ⟨y, hy, hfy⟩ := hS n hn s hs
      exact ⟨y, fun _ ↦ hy, hfy⟩
  | zero =>
    obtain rfl | hn := eq_or_ne n 0
    · exact hzero (zero_mem _)
    · exact ⟨0, fun _ ↦ zero_mem _, by rw [map_zero, hJ.dpow_eval_zero hn]⟩
  | add x y hx hy ihx ihy =>
    choose gx hgx hfgx using ihx
    choose gy hgy hfgy using ihy
    refine ⟨∑ k ∈ antidiagonal n, gx k.1 * gy k.2, fun hn ↦ sum_mem fun k hk ↦ ?_, ?_⟩
    · obtain hk1 | hk1 := eq_or_ne k.1 0
      · have hk2 : k.2 ≠ 0 := by rw [mem_antidiagonal] at hk; omega
        exact mul_mem_left _ _ (hgy _ hk2)
      · exact mul_mem_right _ _ (hgx _ hk1)
    · simp only [map_sum, map_mul, hfgx, hfgy, map_add, hJ.dpow_add (hmemJ hx) (hmemJ hy)]
  | smul a x hx ihx =>
    obtain ⟨y, hy, hfy⟩ := ihx n
    refine ⟨a ^ n * y, fun hn ↦ mul_mem_left _ _ (hy hn), ?_⟩
    rw [smul_eq_mul, map_mul, map_mul, map_pow, hfy, hJ.dpow_mul (hmemJ hx)]

/-- The divided powers `DividedPowers.ofInjective` are computed in `B`: `f(δₙ(x)) = γₙ(f(x))` for
`x ∈ I`. -/
theorem map_ofInjective_dpow {I : Ideal A} (f : A →+* B) (hf : Function.Injective f)
    (hJ : DividedPowers J) (hIJ : I.map f = J)
    (hmem : ∀ (n : ℕ) {x : A} (_ : x ∈ I), ∃ (y : A) (_ : n ≠ 0 → y ∈ I), f y = hJ.dpow n (f x))
    {n : ℕ} {x : A} (hx : x ∈ I) :
    f ((ofInjective I J f hf hJ hIJ hmem).dpow n x) = hJ.dpow n (f x) := by
  classical
  simp only [ofInjective, dite_eq_left hx]
  exact (Exists.choose_spec (hmem n hx)).2

variable (hJ : DividedPowers J) {f : A →+* B} {I : Ideal A}

/-- An ideal `I` of `A` with `f(I) ⊆ J` and `γₙ(f(x)) ∈ f(I)` for all `x ∈ I` and `n ≠ 0` is a
sub-divided-power ideal after mapping along `f`. -/
theorem isSubDPIdeal_map_of_dpow_mem_image (hIJ : I.map f ≤ J)
    (hstab : ∀ n ≠ 0, ∀ x ∈ I, hJ.dpow n (f x) ∈ f '' I) : hJ.IsSubDPIdeal (I.map f) := by
  refine (span_isSubDPIdeal_iff (hI := hJ) ?_).mpr ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hIJ (mem_map_of_mem f hx)
  · rintro n hn _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hstab n hn x hx
    exact hyx ▸ subset_span ⟨y, hy, rfl⟩

/-- The divided powers on an ideal `I` of `A`, restricted along an injective ring map
`f : A →+* B` from a divided power structure `γ` on an ideal `J ⊇ f(I)` of `B`, provided `I` is
stable: `γₙ(f(x)) ∈ f(I)` for all `x ∈ I` and `n ≠ 0`. Its divided powers satisfy
`f(δₙ(x)) = γₙ(f(x))` (`DividedPowers.map_comapOfInjective_dpow`). -/
noncomputable def comapOfInjective (hf : Function.Injective f) (hIJ : I.map f ≤ J)
    (hstab : ∀ n ≠ 0, ∀ x ∈ I, hJ.dpow n (f x) ∈ f '' I) : DividedPowers I :=
  open scoped Classical in
  ofInjective I (I.map f) f hf ((hJ.isSubDPIdeal_map_of_dpow_mem_image hIJ hstab).dividedPowers hJ)
    rfl fun n x hx ↦ by
      classical
      rw [IsSubDPIdeal.dpow_eq_of_mem _ _ (mem_map_of_mem f hx)]
      by_cases hn : n = 0
      · exact ⟨1, fun h ↦ (h hn).elim,
          by rw [hn, hJ.dpow_zero (hIJ (mem_map_of_mem f hx)), map_one]⟩
      · obtain ⟨y, hy, hyx⟩ := hstab n hn x hx
        exact ⟨y, fun _ ↦ hy, hyx⟩

variable (hf : Function.Injective f) (hIJ : I.map f ≤ J)
  (hstab : ∀ n ≠ 0, ∀ x ∈ I, hJ.dpow n (f x) ∈ f '' I)

/-- The restricted divided powers are computed in `B`: `f(δₙ(x)) = γₙ(f(x))` for `x ∈ I`. -/
@[simp]
theorem map_comapOfInjective_dpow {n : ℕ} {x : A} (hx : x ∈ I) :
    f ((hJ.comapOfInjective hf hIJ hstab).dpow n x) = hJ.dpow n (f x) := by
  classical
  rw [comapOfInjective, map_ofInjective_dpow _ _ _ _ _ hx, IsSubDPIdeal.dpow_eq_of_mem _ _
    (mem_map_of_mem f hx)]

/-- The inclusion `f` is a divided power morphism for the restricted divided powers. -/
theorem isDPMorphism_comapOfInjective :
    IsDPMorphism (hJ.comapOfInjective hf hIJ hstab) hJ f :=
  ⟨hIJ, fun _ hx ↦ (hJ.map_comapOfInjective_dpow hf hIJ hstab hx).symm⟩

/-- The restricted divided powers are the only divided power structure on `I` for which the
injective map `f` is a divided power morphism. -/
theorem eq_comapOfInjective_iff (δ : DividedPowers I) :
    δ = hJ.comapOfInjective hf hIJ hstab ↔ IsDPMorphism δ hJ f := by
  refine ⟨fun h ↦ h ▸ hJ.isDPMorphism_comapOfInjective hf hIJ hstab, fun h ↦ ?_⟩
  refine DividedPowers.ext _ _ fun n x hx ↦ hf ?_
  rw [hJ.map_comapOfInjective_dpow hf hIJ hstab hx, h.dpow_comp x hx]

/-- A ring map `g : R →+* A` with `g(K) ⊆ I` is a divided power morphism into the restricted
divided powers on `I` if and only if `f ∘ g` is a divided power morphism into `(J, γ)`. -/
theorem isDPMorphism_comapOfInjective_iff {R : Type*} [CommSemiring R] {K : Ideal R}
    (hK : DividedPowers K) {g : R →+* A} (hKI : K.map g ≤ I) :
    IsDPMorphism hK (hJ.comapOfInjective hf hIJ hstab) g ↔ IsDPMorphism hK hJ (f.comp g) := by
  refine ⟨(hJ.isDPMorphism_comapOfInjective hf hIJ hstab).comp, fun h ↦ ⟨hKI, fun a ha ↦ hf ?_⟩⟩
  rw [hJ.map_comapOfInjective_dpow hf hIJ hstab (hKI (mem_map_of_mem g ha))]
  exact h.dpow_comp a ha

end Injective

/-- Divided powers on an ideal of a ring in which every factorial is a regular element are unique,
since `n! * dpow n x = x ^ n`. -/
theorem eq_of_isSMulRegular_factorial {A : Type*} [CommSemiring A] {I : Ideal A}
    (h : ∀ n : ℕ, IsSMulRegular A (n ! : A)) (hI hI' : DividedPowers I) : hI = hI' :=
  hI.ext hI' fun n x hx ↦ h n <| by
    simp only [smul_eq_mul, factorial_mul_dpow_eq_pow _ hx]

end DividedPowers
