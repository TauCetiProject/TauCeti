/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.Ideal.Pointwise
import TauCeti.Algebra.Polynomial.Module.Regular
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Derivations vanish over the invariants away from the inertia

Let a finite group `G` act on a commutative ring `B`, let `S` be a subring of `B` that contains the
invariant elements and is fixed elementwise by a subgroup `I` of `G`, and let `φ : S → L` be a ring
map to a domain whose kernel lies in a prime `Q` of `B`. If every `g ∉ I` moves some element of `S`
off itself modulo `Q`, then every derivation `δ : S → L` that vanishes on the invariant elements is
zero (`Derivation.eq_zero_of_forall_exists_smul_sub_notMem`). The derivation may be taken over any
base ring, and no hypothesis on the residue fields or on the characteristic is needed. The ring `S`
is given as an algebra with injective structure map `S → B`.

For `S = B` and `I = 1` the hypothesis says that `Q` has trivial inertia group
(`Derivation.eq_zero_of_inertia_eq_bot`). For `L` the residue field of `Q` this is the vanishing of
the derivations of `B` over its invariants into the residue field at `Q`, the infinitesimal form of
the unramifiedness of `B` at `Q` over the invariants.

The proof is the orbit polynomial argument, run over polynomial rings. Suppose first that `c ∈ S`
has `c - c' ∉ Q` for each of its conjugates `c' ≠ c`. The orbit polynomial `p = ∏ (X - c')`, over
the distinct conjugates (Mathlib's `prodXSubSMul`), has invariant coefficients, so applying `δ` to
`p (c) = 0` gives `φ (p' (c)) δ c = 0` with `p' (c) = ∏_{c' ≠ c} (c - c') ∉ Q`, so `δ c = 0`. A
single such element need not exist near a given `b₀ : S` when the residue field is small, but one
exists in `S[t]`: for elements `b γ : S` moved off themselves modulo `Q` by `γ ∉ I`, the polynomial
`c = b₀ + ∑ γ, b γ t ^ (k γ)` with distinct exponents `k γ ≥ 1` is fixed by `I`, and for `γ ∉ I`
its displacement `c - γ • c` has the coefficient `b γ - γ • b γ` at `t ^ (k γ)`. The derivation
extends coefficientwise to `S[t]` (Mathlib's `Derivation.mapCoeffs`), and polynomials with
coefficients in a domain act injectively on polynomials (McCoy's theorem,
`PolynomialModule.isSMulRegular_iff`). The constant coefficient of `δ c = 0` is `δ b₀ = 0`.

## Main results

* `Derivation.eq_zero_of_forall_exists_smul_sub_notMem`: a derivation into a domain, defined on a
  ring between the invariants of `G` and the elements fixed by a subgroup `I`, and vanishing on the
  invariants, is zero when every `g ∉ I` acts nontrivially modulo `Q`.
* `Derivation.eq_zero_of_inertia_eq_bot`: a derivation into a domain, vanishing on the invariant
  elements, is zero when the kernel of `B → L` lies in an ideal with trivial inertia group.

## References

* D. J. Benson, *Polynomial Invariants of Finite Groups*, Cambridge University Press (1993),
  § 5.4 and the second proof of Theorem 7.2.1, where the triviality of the inertia groups at the
  primes of height one makes the different trivial.
* [Stacks Project, Group actions and integral closure](https://stacks.math.columbia.edu/tag/0BRE)
  for the orbit polynomial.
-/

public section

open Polynomial

namespace Derivation

variable {R S B L G : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing B] [Algebra S B]
  [CommRing L] [Algebra S L] [Module R L] [Group G] [MulSemiringAction G B]

/-- The derivative at `x` of the orbit polynomial `prodXSubSMul G A x` is the product of the
displacements `x - x'` over the conjugates `x' ≠ x`, each taken once. -/
private theorem eval_derivative_prodXSubSMul {A : Type*} [CommRing A] [MulSemiringAction G A]
    [Fintype G] (x : A) [Fintype (G ⧸ MulAction.stabilizer G x)]
    [DecidableEq (G ⧸ MulAction.stabilizer G x)] :
    (prodXSubSMul G A x).derivative.eval x =
      ∏ q ∈ Finset.univ.erase ((1 : G) : G ⧸ MulAction.stabilizer G x),
        (x - MulAction.ofQuotientStabilizer G x q) := by
  have hfac : prodXSubSMul G A x = (X - C x) *
      ∏ q ∈ Finset.univ.erase ((1 : G) : G ⧸ MulAction.stabilizer G x),
        (X - C (MulAction.ofQuotientStabilizer G x q)) := by
    have h := Finset.mul_prod_erase Finset.univ
      (fun q ↦ X - C (MulAction.ofQuotientStabilizer G x q)) (Finset.mem_univ ((1 : G) : G ⧸ _))
    rw [MulAction.ofQuotientStabilizer_mk, one_smul] at h
    rw [h, prodXSubSMul]
    congr!
  rw [hfac, derivative_mul]
  simp [eval_prod]

/-- The orbit polynomial step. Let `c` be a polynomial over `S` whose conjugates `γ • c ≠ c` over
`B` all differ from `c` modulo the prime `Q`. Then a derivation vanishing on the invariant elements
kills `c` once extended coefficientwise to polynomials: the orbit polynomial of `c` has invariant
coefficients and its derivative at `c` is the product of the displacements `c - c'` over the
conjugates `c' ≠ c`, which acts injectively. -/
private theorem mapCoeffs_eq_zero_of_forall_map_sub_smul_ne_zero [Finite G] [IsDomain L]
    [FaithfulSMul S B] (hS : ∀ b : B, (∀ g : G, g • b = b) → b ∈ (algebraMap S B).range)
    (Q : Ideal B) [Q.IsPrime] (hL : ∀ s : S, algebraMap S L s = 0 → algebraMap S B s ∈ Q)
    (δ : Derivation R S L)
    (hδ : ∀ s : S, (∀ g : G, g • algebraMap S B s = algebraMap S B s) → δ s = 0) {c : S[X]}
    (hc : ∀ γ : G, γ • c.map (algebraMap S B) ≠ c.map (algebraMap S B) →
      (c.map (algebraMap S B) - γ • c.map (algebraMap S B)).map (Ideal.Quotient.mk Q) ≠ 0) :
    δ.mapCoeffs c = 0 := by
  classical
  cases nonempty_fintype G
  let f := mapRingHom (algebraMap S B)
  have hf : Function.Injective f := map_injective _ (FaithfulSMul.algebraMap_injective S B)
  set x : B[X] := c.map (algebraMap S B)
  have hx : f c = x := rfl
  -- The orbit polynomial of `x` has coefficients invariant under `G`, so it comes from `S[t]`.
  obtain ⟨p, hp⟩ : prodXSubSMul G B[X] x ∈ lifts f := by
    refine (lifts_iff_coeff_lifts _).2 fun n ↦ (mem_lifts _).1 ?_
    refine (lifts_iff_coeff_lifts _).2 fun m ↦ hS _ fun g ↦ ?_
    rw [← AddMonoidAlgebra.coeff_smul_apply, prodXSubSMul.coeff]
  rw [coe_mapRingHom] at hp
  have hpc : p.eval c = 0 := hf <| by
    rw [map_zero, ← eval_map_apply, hp, hx, prodXSubSMul.eval]
  have hcoeff : δ.mapCoeffs.mapCoeffs p = 0 := by
    ext n m
    rw [mapCoeffs_apply, mapCoeffs_apply]
    refine hδ _ fun g ↦ ?_
    have h : algebraMap S B ((p.coeff n).coeff m) = ((prodXSubSMul G B[X] x).coeff n).coeff m := by
      rw [← hp, coeff_map, coe_mapRingHom, coeff_map]
    rw [h, ← AddMonoidAlgebra.coeff_smul_apply, prodXSubSMul.coeff]
  have h := δ.mapCoeffs.apply_eval_eq c p
  rw [hpc, map_zero, hcoeff, map_zero, zero_add] at h
  -- The derivative at `x` is the product of the displacements, which is nonzero modulo `Q`.
  have hprod : (f (p.derivative.eval c)).map (Ideal.Quotient.mk Q) ≠ 0 := by
    rw [← eval_map_apply, ← derivative_map, hp, hx, eval_derivative_prodXSubSMul,
      Polynomial.map_prod]
    refine Finset.prod_ne_zero_iff.2 fun q hq ↦ ?_
    induction q using QuotientGroup.induction_on with | H γ =>
    refine hc γ fun hγ ↦ Finset.ne_of_mem_erase hq ?_
    exact MulAction.injective_ofQuotientStabilizer G x (hγ.trans (one_smul G x).symm)
  obtain ⟨i, hi⟩ : ∃ i, algebraMap S L ((p.derivative.eval c).coeff i) ≠ 0 := by
    by_contra! h
    refine hprod ?_
    ext i
    rw [coeff_map, coe_mapRingHom, coeff_map, coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hL _ (h i))
  have hreg : IsSMulRegular (PolynomialModule S L) (p.derivative.eval c) :=
    PolynomialModule.isSMulRegular_iff.2 fun m hm ↦ by simpa [Algebra.smul_def, hi] using hm i
  exact hreg (h.symm.trans (smul_zero _).symm)

/-- **Derivations vanish over the invariants away from the inertia.** Let a finite group `G` act on
`B`, and let `S ⊆ B` be a ring containing the invariant elements of `B` and fixed elementwise by a
subgroup `I` of `G`. Let `Q` be a prime of `B` such that every `g ∉ I` moves some element of `S` off
itself modulo `Q`, and let `S → L` be a ring map to a domain whose kernel lies in `Q`. Then every
derivation `δ : S → L`, over any base, that vanishes on the invariant elements is zero. The subgroup
`I` need not be normal. -/
theorem eq_zero_of_forall_exists_smul_sub_notMem [Finite G] [IsDomain L] [FaithfulSMul S B]
    (hS : ∀ b : B, (∀ g : G, g • b = b) → b ∈ (algebraMap S B).range) (I : Subgroup G)
    (hI : ∀ g ∈ I, ∀ s : S, g • algebraMap S B s = algebraMap S B s) (Q : Ideal B) [Q.IsPrime]
    (hQ : ∀ g ∉ I, ∃ s : S, g • algebraMap S B s - algebraMap S B s ∉ Q)
    (hL : ∀ s : S, algebraMap S L s = 0 → algebraMap S B s ∈ Q) (δ : Derivation R S L)
    (hδ : ∀ s : S, (∀ g : G, g • algebraMap S B s = algebraMap S B s) → δ s = 0) : δ = 0 := by
  classical
  cases nonempty_fintype G
  choose! b hb using hQ
  ext b₀
  -- The polynomial `b₀ + ∑ γ, b γ t ^ (k γ)` with distinct exponents `k γ ≥ 1`.
  let k : G → ℕ := fun γ ↦ Fintype.equivFin G γ + 1
  let c : S[X] := C b₀ + ∑ γ, monomial (k γ) (b γ)
  have hck (γ : G) : c.coeff (k γ) = b γ := by
    simp [c, k, coeff_monomial, Finsupp.single_apply, Fin.val_inj]
  have hc (γ : G) (hγ : γ • c.map (algebraMap S B) ≠ c.map (algebraMap S B)) :
      (c.map (algebraMap S B) - γ • c.map (algebraMap S B)).map (Ideal.Quotient.mk Q) ≠ 0 := by
    have hγI : γ ∉ I := fun h ↦ hγ <| by
      ext n
      rw [AddMonoidAlgebra.coeff_smul_apply, coeff_map, hI γ h]
    refine fun h ↦ hb γ hγI ?_
    rw [← neg_sub, Q.neg_mem_iff, ← Ideal.Quotient.eq_zero_iff_mem]
    simpa [hck] using congr(($h).coeff (k γ))
  have h := congr(($(mapCoeffs_eq_zero_of_forall_map_sub_smul_ne_zero hS Q hL δ hδ hc)).coeff 0)
  simpa [c, coeff_monomial] using h

/-- **Derivations over the invariants vanish at an ideal with trivial inertia.** Let a finite group
`G` act on `B`, let `B → L` be a ring map to a domain whose kernel lies in an ideal `Q` with trivial
inertia group, and let `δ : B → L` be a derivation, over any base, vanishing on the invariant
elements of `B`. Then `δ = 0`. No hypothesis on the residue fields is needed. -/
theorem eq_zero_of_inertia_eq_bot [Algebra R B] [Algebra B L] [IsDomain L] [Finite G] (Q : Ideal B)
    (hQ : Q.inertia G = ⊥) (hL : ∀ x, algebraMap B L x = 0 → x ∈ Q) (δ : Derivation R B L)
    (hδ : ∀ b : B, (∀ g : G, g • b = b) → δ b = 0) : δ = 0 := by
  -- The kernel of `B → L` is a prime with trivial inertia.
  have := RingHom.ker_isPrime (algebraMap B L)
  refine eq_zero_of_forall_exists_smul_sub_notMem (fun b _ ↦ ⟨b, rfl⟩) (⊥ : Subgroup G)
    (fun g hg s ↦ by rw [Subgroup.mem_bot.1 hg, one_smul]) (RingHom.ker (algebraMap B L))
    (fun g hg ↦ ?_) (fun _ h ↦ h) δ hδ
  by_contra! h
  exact hg (hQ ▸ Ideal.mem_inertia.2 fun x ↦ hL _ (h x))

end Derivation
