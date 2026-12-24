/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.RingTheory.RootsOfUnity.CompatibleRoots
import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
import TauCeti.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.RootsOfUnity.Complex.CompatibleRoots
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic

/-!
# Transitions between full cyclotomic algebras

For a commutative ring `B` and an order `m`, the full cyclotomic algebra is `B[X]/Φ_m`, written
`AdjoinRoot (cyclotomic m B)`, with the distinguished root `ζ_m`, the class of `X`. It is the whole
quotient, not one of its field factors: `ℚ[X]/Φ_4` is a field but `ℚ(i)[X]/Φ_4` is not.

For `m ∣ n` the transition `TauCeti.cyclotomicTransition B h : B[X]/Φ_m →ₐ[B] B[X]/Φ_n` sends
`ζ_m` to `ζ_n ^ e`, where `e = TauCeti.cyclotomicTransitionExponent m n` is the residue modulo `n`
congruent to `p ^ (v_p(n) - v_p(m))` modulo `p ^ v_p(n)` for every prime `p`. It exists because
`n / gcd(n, e) = m`, so that `ζ_n ^ e` is a root of `Φ_m` over every ring. For a prime edge
`m → p * m` with `m = p ^ k * m'` and `p ∤ m'`, the exponent `e` is congruent to `p` modulo
`p ^ (k + 1)` and to `1` modulo `m'`. The power `ζ_n ^ (n / m)` would not do: under the
complex realization below `ζ_6 ^ 2` is `ζ_3 ^ 2`, not `ζ_3`.

The transitions are natural in `B`, the identity from an order to itself, and they compose along
`l ∣ m ∣ n`, so iterated transitions along different chains of orders agree. They are compatible
with realizing the roots by any compatible system `ζ` of primitive roots of unity
(`TauCeti.IsCompatiblePrimitiveRoots`): realizing `ζ_n ^ e` at `ζ n` gives `ζ m`. Over `ℤ` the
realization at the compatible complex roots `TauCeti.complexCompatibleRoot` is injective
(`Polynomial.lift_adjoinRoot_cyclotomic_injective`), and so are the transitions to orders `n ≠ 0`.

For a prime `p` and `k = v_p(m)`, let `c = ζ_{p m} - ζ_m` in `B[X]/Φ_{p m}`, where `ζ_m` stands for
its image under the transition. Then `c ^ φ(p ^ (k + 1))` is associated to `p`: on each factor of
the full cyclotomic algebra over a `p`-adic ring, `c` has valuation `1 / φ(p ^ (k + 1))` for the
valuation normalized by `v(p) = 1`. In particular `c` is topologically nilpotent for every adic
topology whose ideal of definition contains `p`.

## Main definitions

* `TauCeti.cyclotomicTransition B h`: the transition `B[X]/Φ_m →ₐ[B] B[X]/Φ_n` for `h : m ∣ n`.

## Main results

* `TauCeti.cyclotomicTransition_root`: the transition sends `ζ_m` to `ζ_n ^ e`.
* `TauCeti.cyclotomicTransition_refl`, `TauCeti.cyclotomicTransition_comp_cyclotomicTransition`:
  identity and composition.
* `TauCeti.map_cyclotomicTransition`: naturality in the coefficient ring.
* `TauCeti.lift_cyclotomicTransition`: compatibility with realizations by compatible systems.
* `TauCeti.div_gcd_cyclotomicTransitionExponent`: `n / gcd(n, e) = m` for `m ∣ n ≠ 0`.
* `TauCeti.cyclotomicTransition_injective`: over `ℤ` the transitions to orders `n ≠ 0` are
  injective.
* `TauCeti.associated_root_sub_cyclotomicTransition_root_pow_totient`: `c ^ φ(p ^ (k + 1))` is
  associated to `p`.
* `TauCeti.root_sub_cyclotomicTransition_root_mem_radical`: `c` lies in the radical of `(p)`.
* `TauCeti.root_sub_cyclotomicTransition_root_mem_radical_of_eq_pow_mul`: so does `ζ_n - ζ_m` for
  `n = p ^ k * m`.
* `TauCeti.isTopologicallyNilpotent_root_sub_cyclotomicTransition_root`: `c` is topologically
  nilpotent in every adic topology whose ideal of definition contains `p`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), §1.3, pp. 5–6.
* F. Wagner, *q-Hodge filtrations, Habiro cohomology, and ku*, PhD thesis, §2.2, item 2.11, p. 31.
-/

public section

open Polynomial AdjoinRoot

namespace TauCeti

variable (B : Type*) [CommRing B] {l m n : ℕ}

/-- The transition exponent `e` from `m` to `n`, for `m ∣ n ≠ 0`, satisfies `n / gcd(n, e) = m`:
the power `ζ ^ e` of a primitive `n`-th root of unity `ζ` has order `m`. -/
theorem div_gcd_cyclotomicTransitionExponent (h : m ∣ n) (hn : n ≠ 0) :
    n / n.gcd (cyclotomicTransitionExponent m n).val = m :=
  ((isPrimitiveRoot_complexCompatibleRoot hn).pow_div_gcd _ (Nat.gcd_ne_zero_left hn)).unique
    (isCompatiblePrimitiveRoots_complexCompatibleRoot.pow_cyclotomicTransitionExponent h hn ▸
      isPrimitiveRoot_complexCompatibleRoot (ne_zero_of_dvd_ne_zero hn h))

/-- The transition `B[X]/Φ_m →ₐ[B] B[X]/Φ_n` for `m ∣ n`: it sends the root `ζ_m` to `ζ_n ^ e`, for
the transition exponent `e = cyclotomicTransitionExponent m n`. -/
noncomputable def cyclotomicTransition (h : m ∣ n) :
    AdjoinRoot (cyclotomic m B) →ₐ[B] AdjoinRoot (cyclotomic n B) :=
  liftAlgHom (cyclotomic m B) (Algebra.ofId B _)
    (root (cyclotomic n B) ^ (cyclotomicTransitionExponent m n).val) <| by
      rcases eq_or_ne n 0 with rfl | hn
      · have := subsingleton_adjoinRoot_cyclotomic_zero B
        exact Subsingleton.elim _ _
      have h' := aeval_pow_cyclotomic_div_gcd_eq_zero (R := B) (ζ := root (cyclotomic n B))
        (by rw [aeval_eq, mk_self]) (cyclotomicTransitionExponent m n).val
      rw [div_gcd_cyclotomicTransitionExponent h hn] at h'
      exact h'

/-- The transition sends the root `ζ_m` to `ζ_n ^ e`. -/
@[simp] theorem cyclotomicTransition_root (h : m ∣ n) :
    cyclotomicTransition B h (root (cyclotomic m B)) =
      root (cyclotomic n B) ^ (cyclotomicTransitionExponent m n).val := by
  rw [cyclotomicTransition, liftAlgHom_root]

/-- The transition is the identity on coefficients. -/
@[simp] theorem cyclotomicTransition_of (h : m ∣ n) (b : B) :
    cyclotomicTransition B h (of (cyclotomic m B) b) = of (cyclotomic n B) b := by
  rw [← AdjoinRoot.algebraMap_eq, ← AdjoinRoot.algebraMap_eq, AlgHom.commutes]

/-- The transition from an order to itself is the identity. -/
@[simp] theorem cyclotomicTransition_refl (m : ℕ) :
    cyclotomicTransition B (dvd_refl m) = AlgHom.id B _ := by
  rcases eq_or_ne m 0 with rfl | hm
  · have := subsingleton_adjoinRoot_cyclotomic_zero B
    exact AlgHom.ext fun _ ↦ Subsingleton.elim _ _
  refine algHom_ext ?_
  rw [cyclotomicTransition_root, cyclotomicTransitionExponent_self hm, ZMod.val_one_eq_one_mod,
    ← pow_eq_pow_mod 1 (root_adjoinRoot_cyclotomic_pow_eq_one B m), pow_one, AlgHom.id_apply]

/-- **Transitions compose.** For `l ∣ m ∣ n`, the transition from `l` to `n` is the transition
from `m` to `n` after the transition from `l` to `m`. -/
@[simp] theorem cyclotomicTransition_comp_cyclotomicTransition (h₁ : l ∣ m) (h₂ : m ∣ n) :
    (cyclotomicTransition B h₂).comp (cyclotomicTransition B h₁) =
      cyclotomicTransition B (h₁.trans h₂) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := subsingleton_adjoinRoot_cyclotomic_zero B
    exact AlgHom.ext fun _ ↦ Subsingleton.elim _ _
  have : NeZero n := ⟨hn⟩
  -- Both sides send `ζ_l` to a power of `ζ_n`, with exponents congruent modulo `n`.
  have hmod : (cyclotomicTransitionExponent m n).val * (cyclotomicTransitionExponent l m).val % n =
      (cyclotomicTransitionExponent l n).val % n := by
    rw [← cyclotomicTransitionExponent_mul_cyclotomicTransitionExponent h₁ h₂, ZMod.val_mul,
      ZMod.val_natCast, Nat.mod_mod, Nat.mul_mod_mod]
  have h1 := root_adjoinRoot_cyclotomic_pow_eq_one B n
  refine algHom_ext ?_
  simp only [AlgHom.comp_apply, cyclotomicTransition_root, map_pow, ← pow_mul]
  rw [pow_eq_pow_mod _ h1, hmod, ← pow_eq_pow_mod _ h1]

/-- **Transitions compose**, applied to an element. -/
@[simp] theorem cyclotomicTransition_cyclotomicTransition (h₁ : l ∣ m) (h₂ : m ∣ n)
    (x : AdjoinRoot (cyclotomic l B)) :
    cyclotomicTransition B h₂ (cyclotomicTransition B h₁ x) =
      cyclotomicTransition B (h₁.trans h₂) x := by
  rw [← cyclotomicTransition_comp_cyclotomicTransition B h₁ h₂, AlgHom.comp_apply]

variable {B}

/-- The transitions commute with every change of coefficients `f : B →+* C`. -/
theorem map_cyclotomicTransition {C : Type*} [CommRing C] (f : B →+* C) (h : m ∣ n)
    (x : AdjoinRoot (cyclotomic m B)) :
    map f (cyclotomic n B) (cyclotomic n C) (map_cyclotomic n f).symm.dvd
        (cyclotomicTransition B h x) =
      cyclotomicTransition C h (map f (cyclotomic m B) (cyclotomic m C)
        (map_cyclotomic m f).symm.dvd x) := by
  have key : (map f (cyclotomic n B) (cyclotomic n C) (map_cyclotomic n f).symm.dvd).comp
      (cyclotomicTransition B h : AdjoinRoot (cyclotomic m B) →+* AdjoinRoot (cyclotomic n B)) =
      (cyclotomicTransition C h : AdjoinRoot (cyclotomic m C) →+* AdjoinRoot (cyclotomic n C)).comp
        (map f (cyclotomic m B) (cyclotomic m C) (map_cyclotomic m f).symm.dvd) := by
    refine ringHom_ext (RingHom.ext fun b ↦ ?_) ?_
    · simp
    · simp
  exact RingHom.congr_fun key x

/-- The transitions are compatible with realizing the roots by a compatible system `ζ` of
primitive roots of unity: for `m ∣ n`, realizing the image of `x` at `ζ n` is realizing `x` at
`ζ m`. -/
theorem lift_cyclotomicTransition {R : Type*} [CommRing R] (f : B →+* R) {ζ : ℕ → R}
    (hζ : IsCompatiblePrimitiveRoots ζ) (h : m ∣ n)
    (hm' : (cyclotomic m B).eval₂ f (ζ m) = 0) (hn' : (cyclotomic n B).eval₂ f (ζ n) = 0)
    (x : AdjoinRoot (cyclotomic m B)) :
    lift f (ζ n) hn' (cyclotomicTransition B h x) = lift f (ζ m) hm' x := by
  -- At `n = 0` the hypothesis `hn'` says `1 = 0` in `R`.
  rcases eq_or_ne n 0 with rfl | hn
  · have : Subsingleton R := subsingleton_of_zero_eq_one (by simpa using hn'.symm)
    exact Subsingleton.elim _ _
  have key : (lift f (ζ n) hn').comp
      (cyclotomicTransition B h : AdjoinRoot (cyclotomic m B) →+* AdjoinRoot (cyclotomic n B)) =
      lift f (ζ m) hm' := by
    refine ringHom_ext (RingHom.ext fun b ↦ ?_) ?_
    · simp
    · simp [hζ.pow_cyclotomicTransitionExponent h hn]
  exact RingHom.congr_fun key x

/-- Over `ℤ` the transitions to an order `n ≠ 0` are injective. -/
theorem cyclotomicTransition_injective (h : m ∣ n) (hn : n ≠ 0) :
    Function.Injective (cyclotomicTransition ℤ h) := by
  have hm := ne_zero_of_dvd_ne_zero hn h
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  have hm' :=
    (isPrimitiveRoot_complexCompatibleRoot hm).eval₂_cyclotomic (S := ℤ) (Int.castRingHom ℂ)
  have hn' :=
    (isPrimitiveRoot_complexCompatibleRoot hn).eval₂_cyclotomic (S := ℤ) (Int.castRingHom ℂ)
  refine Function.Injective.of_comp (f := lift (Int.castRingHom ℂ) (complexCompatibleRoot n) hn') ?_
  have hcomp : lift (Int.castRingHom ℂ) (complexCompatibleRoot n) hn' ∘ cyclotomicTransition ℤ h =
      lift (Int.castRingHom ℂ) (complexCompatibleRoot m) hm' :=
    funext <| lift_cyclotomicTransition _ isCompatiblePrimitiveRoots_complexCompatibleRoot h hm' hn'
  rw [hcomp]
  exact lift_adjoinRoot_cyclotomic_injective hm'

section RootDifference

variable {p : ℕ}

/-- Over `ℤ`, for a prime `p` and `m ≠ 0` with `k = v_p(m)`, the root `ζ_{p m}` of `ℤ[X]/Φ_{p m}`
and the image of the root `ζ_m` are `α β` and `α ^ p β` for a primitive `p ^ (k + 1)`-th root of
unity `α`. -/
private theorem exists_root_eq_mul_and_cyclotomicTransition_root_eq (hp : p.Prime) (hm : m ≠ 0) :
    ∃ α β : AdjoinRoot (cyclotomic (p * m) ℤ), IsPrimitiveRoot α (p ^ (m.factorization p + 1)) ∧
      root (cyclotomic (p * m) ℤ) = α * β ∧
      cyclotomicTransition ℤ (dvd_mul_left m p) (root (cyclotomic m ℤ)) = α ^ p * β := by
  have hpm : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm
  have : NeZero (p * m) := ⟨hpm⟩
  have hζ := isCompatiblePrimitiveRoots_complexCompatibleRoot
  have hev :=
    (isPrimitiveRoot_complexCompatibleRoot hpm).eval₂_cyclotomic (S := ℤ) (Int.castRingHom ℂ)
  have hinj := lift_adjoinRoot_cyclotomic_injective hev
  have hpow {d : ℕ} (hd : d ∣ p * m) : lift (Int.castRingHom ℂ) (complexCompatibleRoot (p * m)) hev
      (root _ ^ (cyclotomicTransitionExponent d (p * m)).val) = complexCompatibleRoot d := by
    rw [map_pow, lift_root, hζ.pow_cyclotomicTransitionExponent hd hpm]
  -- Split `m = p ^ k * m'` and `p * m = p ^ (k + 1) * m'` with `p ∤ m'`.
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self m p
  have hsplit' : p ^ (m.factorization p + 1) * ordCompl[p] m = p * m := by
    rw [pow_succ', mul_assoc, hsplit]
  have hcop := Nat.coprime_ordCompl hp hm
  have hq : p ^ (m.factorization p + 1) ∣ p * m := hsplit' ▸ dvd_mul_right _ _
  have hm' : ordCompl[p] m ∣ p * m := hsplit' ▸ dvd_mul_left _ _
  -- Take `α = ζ_{p m} ^ e` and `β = ζ_{p m} ^ e'` for the exponents of `p ^ (k + 1)` and `m'`. The
  -- identities hold after the injective realization at the compatible roots, where they are
  -- `ζ_{p m} = ζ_{p ^ (k + 1)} ζ_{m'}` and `ζ_m = ζ_{p ^ (k + 1)} ^ p ζ_{m'}`.
  refine ⟨root _ ^ (cyclotomicTransitionExponent (p ^ (m.factorization p + 1)) (p * m)).val,
    root _ ^ (cyclotomicTransitionExponent (ordCompl[p] m) (p * m)).val,
    IsPrimitiveRoot.of_map_of_injective ?_ hinj, hinj ?_, hinj ?_⟩
  · rw [hpow hq]
    exact isPrimitiveRoot_complexCompatibleRoot (pow_ne_zero _ hp.ne_zero)
  · rw [map_mul, hpow hq, hpow hm', lift_root, ← hζ.map_mul_of_coprime (hcop.pow_left _), hsplit']
  · rw [cyclotomicTransition_root, hpow (dvd_mul_left m p), map_mul, map_pow, hpow hq, hpow hm',
      hζ.apply_prime_pow_succ_pow hp, ← hζ.map_mul_of_coprime (hcop.pow_left _), hsplit]

/-- The case `B = ℤ` of `associated_root_sub_cyclotomicTransition_root_pow_totient`. -/
private theorem associated_root_sub_cyclotomicTransition_root_pow_totient_int (hp : p.Prime)
    (m : ℕ) :
    Associated ((root (cyclotomic (p * m) ℤ) -
        cyclotomicTransition ℤ (dvd_mul_left m p) (root (cyclotomic m ℤ))) ^
          (p ^ (m.factorization p + 1)).totient) (p : AdjoinRoot (cyclotomic (p * m) ℤ)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have : Subsingleton (AdjoinRoot (cyclotomic (p * 0) ℤ)) := by
      rw [mul_zero]
      exact subsingleton_adjoinRoot_cyclotomic_zero ℤ
    exact ⟨1, Subsingleton.elim _ _⟩
  have : Fact p.Prime := ⟨hp⟩
  have hpm : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm
  have : IsDomain (AdjoinRoot (cyclotomic (p * m) ℤ)) :=
    isDomain_of_prime (cyclotomic.irreducible (Nat.pos_of_ne_zero hpm)).prime
  obtain ⟨α, β, hα, hroot, htrans⟩ := exists_root_eq_mul_and_cyclotomicTransition_root_eq hp hm
  -- The difference is the unit `ζ_{p m}` times `1 - α ^ (p - 1)`, and `α ^ (p - 1)` is again a
  -- primitive `p ^ (k + 1)`-th root of unity in the domain `ℤ[X]/Φ_{p m}`.
  have hc : root (cyclotomic (p * m) ℤ) -
      cyclotomicTransition ℤ (dvd_mul_left m p) (root (cyclotomic m ℤ)) =
        root (cyclotomic (p * m) ℤ) * (1 - α ^ (p - 1)) := by
    have hαp : α ^ p = α * α ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
    rw [htrans, hroot, hαp]
    ring
  have hunit : IsUnit (root (cyclotomic (p * m) ℤ)) :=
    IsUnit.of_pow_eq_one (root_adjoinRoot_cyclotomic_pow_eq_one ℤ (p * m)) hpm
  have hprim : IsPrimitiveRoot (α ^ (p - 1)) (p ^ (m.factorization p + 1)) :=
    hα.pow_of_coprime _
      (((Nat.coprime_self_sub_left hp.one_le).mpr (Nat.coprime_one_left p)).pow_right _)
  rw [hc, mul_pow, ← neg_sub]
  exact (associated_unit_mul_left _ _ (hunit.pow _)).trans
    ((Associated.refl _).neg_left.pow_pow.trans hprim.associated_sub_one_pow_totient_prime_pow)

variable (B)

/-- **The root difference of a prime edge.** For a prime `p` and `k = v_p(m)`, the difference
`c = ζ_{p m} - ζ_m` in `B[X]/Φ_{p m}`, where `ζ_m` stands for its image under the transition, has
`c ^ φ(p ^ (k + 1))` associated to `p`. -/
theorem associated_root_sub_cyclotomicTransition_root_pow_totient (hp : p.Prime) (m : ℕ) :
    Associated ((root (cyclotomic (p * m) B) -
        cyclotomicTransition B (dvd_mul_left m p) (root (cyclotomic m B))) ^
          (p ^ (m.factorization p + 1)).totient) (p : AdjoinRoot (cyclotomic (p * m) B)) := by
  simpa using (associated_root_sub_cyclotomicTransition_root_pow_totient_int hp m).map
    (map (Int.castRingHom B) (cyclotomic (p * m) ℤ) (cyclotomic (p * m) B)
      (map_cyclotomic _ _).symm.dvd)

/-- The root difference `ζ_n - ζ_m` of a prime edge `n = p * m` lies in the radical of `(p)`. -/
theorem root_sub_cyclotomicTransition_root_mem_radical (hp : p.Prime) (h : n = p * m) :
    root (cyclotomic n B) -
        cyclotomicTransition B (Dvd.intro_left p h.symm) (root (cyclotomic m B)) ∈
      (Ideal.span {(p : AdjoinRoot (cyclotomic n B))}).radical := by
  subst h
  exact ⟨_, Ideal.mem_span_singleton.mpr
    (associated_root_sub_cyclotomicTransition_root_pow_totient B hp m).symm.dvd⟩

/-- The root difference `ζ_n - ζ_m` for `n = p ^ k * m` lies in the radical of `(p)`: it is the sum
of the root differences of the `k` prime edges between `m` and `n`. -/
theorem root_sub_cyclotomicTransition_root_mem_radical_of_eq_pow_mul (hp : p.Prime) {k : ℕ}
    (h : n = p ^ k * m) :
    root (cyclotomic n B) -
        cyclotomicTransition B (Dvd.intro_left (p ^ k) h.symm) (root (cyclotomic m B)) ∈
      (Ideal.span {(p : AdjoinRoot (cyclotomic n B))}).radical := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = m := by simpa using h
    simp only [cyclotomicTransition_refl, AlgHom.id_apply, sub_self, zero_mem]
  | succ k ih =>
    have h' : n = p * (p ^ k * m) := by rw [h, pow_succ', mul_assoc]
    -- Split the difference at the order `p ^ k * m`, and transport the first part to order `n`.
    obtain ⟨j, hj⟩ := ih rfl
    have h₂ : cyclotomicTransition B (Dvd.intro_left p h'.symm) (root (cyclotomic (p ^ k * m) B) -
        cyclotomicTransition B (dvd_mul_left m _) (root (cyclotomic m B))) ∈
          (Ideal.span {(p : AdjoinRoot (cyclotomic n B))}).radical := by
      refine ⟨j, Ideal.mem_span_singleton.mpr ?_⟩
      simpa using map_dvd (cyclotomicTransition B (Dvd.intro_left p h'.symm))
        (Ideal.mem_span_singleton.mp hj)
    rw [map_sub, cyclotomicTransition_cyclotomicTransition] at h₂
    simpa using add_mem (root_sub_cyclotomicTransition_root_mem_radical B hp h') h₂

/-- The root difference `ζ_{p m} - ζ_m` of a prime edge is topologically nilpotent for every adic
topology on `B[X]/Φ_{p m}` whose ideal of definition contains `p`. -/
theorem isTopologicallyNilpotent_root_sub_cyclotomicTransition_root (hp : p.Prime) (m : ℕ)
    [TopologicalSpace (AdjoinRoot (cyclotomic (p * m) B))]
    {I : Ideal (AdjoinRoot (cyclotomic (p * m) B))} (hI : IsAdic I)
    (hpI : (p : AdjoinRoot (cyclotomic (p * m) B)) ∈ I) :
    IsTopologicallyNilpotent (root (cyclotomic (p * m) B) -
      cyclotomicTransition B (dvd_mul_left m p) (root (cyclotomic m B))) :=
  hI.isTopologicallyNilpotent_iff_mem_radical.mpr ⟨_,
    I.mem_of_dvd (associated_root_sub_cyclotomicTransition_root_pow_totient B hp m).symm.dvd hpI⟩

end RootDifference

end TauCeti
