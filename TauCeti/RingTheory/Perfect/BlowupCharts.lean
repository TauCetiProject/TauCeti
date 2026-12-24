/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Perfect
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Perfect.Colimit
import TauCeti.RingTheory.Perfect.TensorProduct
import TauCeti.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic.Algebraize
import Mathlib.Tactic.LinearCombination

/-!
# Exactness of perfected divisibility charts

Let `S` be a perfect ring with `p = 0` and `f`, `g` elements of a perfect `S`-algebra `B`. The
projective line over `B` has the two affine charts of the closed subscheme `f V = g U`; perfecting
their coordinate rings gives perfect `B`-algebras `B₁`, in which `g ∣ f`, and `B₂`, in which
`f ∣ g`, glued along a perfected Laurent chart `B₀`. Because `H⁰(ℙ¹, 𝒪) = B` and
`H¹(ℙ¹, 𝒪) = 0` already at the level of Laurent polynomials, the sequence
`B → B₁ × B₂ → B₀ → 0` is exact. Its first map stays injective after tensoring with any perfect
`S`-algebra, which is checked on points in fields. The almost descent argument uses these charts
to make two elements comparable for divisibility.

* `TauCeti.perfectRing_tensor`: the tensor product of two perfect algebras over a perfect base is
  perfect.
* `TauCeti.exists_perfect_blowup_charts`: the perfected charts and their exact sequence.

## Provenance

Adapted from `New.Variety.exists_perfect_blowup_charts` and its algebraic lemmas in
`src/Lib/General/Algebra/PerfectAlgebras.lean` of `leanprover-community/riemann-hypothesis`
at `bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits ObjectProperty TensorProduct AlgHom Polynomial Fact Ideal Quotient
  Function NeZero Algebra.TensorProduct CharP

namespace TauCeti

variable {p : ℕ} {S : Type u} [CommRing S] [Fact p.Prime]

open LaurentPolynomial hiding C

/-- `H⁰(ℙ¹, 𝒪) = k`: if `P(T) = Q(T⁻¹)` as Laurent polynomials over the commutative semiring `k`,
then `P` and `Q` are the same constant. -/
private theorem eq_C_of_toLaurent_eq {k : Type u} [CommSemiring k] (P Q : k[X])
    (hPQ : P.toLaurent = invert Q.toLaurent) :
    ∃ c : k, P = Polynomial.C c ∧ Q = Polynomial.C c := by
  -- `trunc` cuts off the negative powers of `T`: it returns `P` on the left side, and of the right
  -- side, with `Q` written as a sum of monomials, only the constant term of `Q` remains.
  have hP : P = .C (Q.coeff 0) := by
    rw [Q.as_sum_range] at hPQ
    simpa using congrArg trunc hPQ
  -- So `Q(T⁻¹) = P(T)` is that constant, and `Q ↦ Q(T⁻¹)` is injective.
  have hQ : Q = .C (Q.coeff 0) := by
    rw [← toLaurent_inj, ← invert.injective.eq_iff, ← hPQ, hP]
    simp
  exact ⟨Q.coeff 0, hP, hQ⟩

/-- Every Laurent polynomial over S is a polynomial in T plus a polynomial in T⁻¹ without
constant term: the map (P, Q) ↦ P(T) + T⁻¹ Q(T⁻¹) from S[X] × S[X] to S[T, T⁻¹] is surjective,
that is, H¹(ℙ¹, 𝒪) = 0. -/
private theorem surjective_toLaurent_add_invert :
    Surjective fun ((P, Q) : S[X] × S[X]) ↦ P.toLaurent + invert (X * Q).toLaurent := by
  intro f
  induction f using LaurentPolynomial.induction_on' with
  | add u v hu hv =>
    obtain ⟨⟨P₁, Q₁⟩, rfl⟩ := hu
    obtain ⟨⟨P₂, Q₂⟩, rfl⟩ := hv
    exact ⟨(P₁ + P₂, Q₁ + Q₂), by simp [mul_add, add_add_add_comm]⟩
  | C_mul_T n a =>
    -- it remains to treat the monomials `a Tⁿ` and `a T⁻⁽ⁿ⁺¹⁾`
    obtain n | n := n
    · exact ⟨(monomial n a, 0), by simp⟩
    · exact ⟨(0, monomial n a), by simp [Int.negSucc_eq]⟩

section CharPBase

variable (hp : (p : S) = 0)
include hp

omit [Fact p.Prime] in
/-- If `p = 0` in `S`, then `p = 0` in every `S`-algebra `B`. -/
private theorem natCast_eq_zero_of_algebra (B : Type u) [Semiring B] [Algebra S B] :
    (p : B) = 0 := by
  rw [← map_natCast (algebraMap S B), hp, map_zero]

/-- For a prime `p` with `p = 0` in the commutative ring `S` and any `S`-algebra `Q`, there is a
perfection of `Q`: a perfect `S`-algebra `c` with an `S`-algebra map `ι : Q →ₐ[S] c.obj` such
that (a) every `S`-algebra map from `Q` to a perfect `S`-algebra factors through `ι`;
(b) `ι q₁ = ι q₂` implies `q₁ ^ p ^ n = q₂ ^ p ^ n` for some `n`; and (c) every `y` in `c` has
some power `y ^ p ^ n` in the image of `ι`. -/
private theorem exists_perfection (Q : Type u) [CommRing Q] [Algebra S Q] :
    ∃ (c : PerfectAlgCat p S) (ι : Q →ₐ[S] c.obj),
      (∀ {d : PerfectAlgCat p S} (φ : Q →ₐ[S] d.obj),
        ∃ ψ : c.obj →ₐ[S] d.obj, ψ.comp ι = φ) ∧
      (∀ q₁ q₂ : Q, ι q₁ = ι q₂ → ∃ n : ℕ, q₁ ^ p ^ n = q₂ ^ p ^ n) ∧
      ∀ y : c.obj, ∃ (n : ℕ) (q : Q), ι q = y ^ p ^ n := by
  have hQ : (p : Q) = 0 := natCast_eq_zero_of_algebra hp Q
  algebraize [(ColimitPerfection.of Q p hQ).comp (algebraMap S Q)]
  let ι : Q →ₐ[S] ColimitPerfection Q p hQ :=
    { toRingHom := ColimitPerfection.of Q p hQ
      commutes' := fun _ ↦ rfl }
  refine ⟨⟨.of S (ColimitPerfection Q p hQ), inferInstance⟩, ι, ?_, ?_, fun y ↦ ?_⟩
  · -- (a) Every map from `Q` to a perfect ring lifts along `ColimitPerfection.of`.
    intro d φ
    refine ⟨{ toRingHom := ColimitPerfection.lift hQ φ.toRingHom, commutes' := fun s ↦ ?_ },
      AlgHom.ext fun q ↦ ColimitPerfection.lift_of _ q⟩
    exact (ColimitPerfection.lift_of _ (algebraMap S Q s)).trans (φ.commutes s)
  · -- (b) Two elements of `Q` have the same image iff an iterate of Frobenius identifies them.
    intro q₁ q₂ (hq : ColimitPerfection.of Q p hQ q₁ = ColimitPerfection.of Q p hQ q₂)
    rw [← ColimitPerfection.mk_zero_eq_of] at hq
    exact ColimitPerfection.mk_eq_mk_iff.1 hq
  · -- (c) Every element of the colimit perfection has a `p ^ n`-th power in the image of `Q`.
    obtain ⟨n, q, rfl⟩ := ColimitPerfection.exists_eq_mk y
    exact ⟨n, q, (ColimitPerfection.mk_pow_pow n _).symm⟩

/-- For a prime `p` (fixed by the class `Fact p.Prime`) with `p = 0` in the commutative ring `S`, an
`S`-algebra `B` and an element `t ∈ B`, there is a perfection of `B/t`: a perfect `S`-algebra `c`
(one on which x ↦ x^p is bijective) with an `S`-algebra map `e : B → c` such that (a) every
`S`-algebra map `φ` from `B` to a perfect `S`-algebra with `φ t = 0` factors as `ψ ∘ e`; (b)
`e r = e s` implies `t ∣ r^{p^n} − s^{p^n}` for some `n`; (c) `e t = 0`; (d) every `y` in `c` has
some power `y^{p^n}` in the image of `e`. -/
private theorem exists_perfection_quotient (B : Type u) [CommRing B] [Algebra S B] (t : B) :
    ∃ (c : PerfectAlgCat p S) (e : B →ₐ[S] c.obj),
      (∀ {d : PerfectAlgCat p S} (φ : B →ₐ[S] d.obj), φ t = 0 →
        ∃ ψ : c.obj →ₐ[S] d.obj, ψ.comp e = φ) ∧
      (∀ r s : B, e r = e s → ∃ n : ℕ, t ∣ r ^ p ^ n - s ^ p ^ n) ∧
      e t = 0 ∧
      ∀ y : c.obj, ∃ (n : ℕ) (r : B), e r = y ^ p ^ n := by
  let Q : Type u := B ⧸ span ({t} : Set B)
  let π : B →ₐ[S] Q := Ideal.Quotient.mkₐ S (span {t})
  have h_ker (r : B) : π r = 0 ↔ t ∣ r := Ideal.Quotient.eq_zero_iff_dvd t r
  obtain ⟨c, ι, h_lift, h_eq, h_pow⟩ := exists_perfection hp Q
  refine ⟨c, ι.comp π, fun φ hφ ↦ ?_, fun r s hrs ↦ ?_, ?_, fun y ↦ ?_⟩
  · -- (a) A map killing `t` descends to `Q` and then lifts along `ι`.
    let φ' : Q →ₐ[S] _ := liftₐ (span {t}) φ fun r hr ↦
      ((Ideal.span_singleton_le_iff_mem (RingHom.ker φ.toRingHom)).2 hφ) hr
    obtain ⟨ψ, hψ⟩ := h_lift φ'
    exact ⟨ψ, by rw [← AlgHom.comp_assoc, hψ]; exact AlgHom.ext fun _ ↦ rfl⟩
  · -- (b) Apply `h_eq` in `Q = B / (t)`.
    obtain ⟨n, hn⟩ := h_eq (π r) (π s) hrs
    exact ⟨n, (h_ker _).1 (by simp [hn])⟩
  · simp [(h_ker t).2 dvd_rfl]
  · obtain ⟨n, q, hq⟩ := h_pow y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨n, r, hq⟩

/-- The tensor product of two perfect algebras is perfect when the base is perfect and `p = 0`. -/
theorem perfectRing_tensor [PerfectRing S p] (B D : PerfectAlgCat p S) :
    PerfectRing (B.obj ⊗[S] D.obj) p := by
  have hp_alg (A : Type u) [CommRing A] [Algebra S A] : (p : A) = 0 :=
    natCast_eq_zero_of_algebra hp A
  rcases subsingleton_or_nontrivial (B.obj ⊗[S] D.obj) with h | h
  · exact ⟨Function.bijective_of_subsingleton _⟩
  have : Nontrivial B.obj :=
    (includeLeft : B.obj →ₐ[S] B.obj ⊗[S] D.obj).toRingHom.domain_nontrivial
  have : Nontrivial D.obj :=
    (includeRight : D.obj →ₐ[S] B.obj ⊗[S] D.obj).toRingHom.domain_nontrivial
  have : Nontrivial S := (algebraMap S B.obj).domain_nontrivial
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  have : CharP B.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (hp_alg B.obj)
  have : CharP D.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (hp_alg D.obj)
  exact Algebra.TensorProduct.perfectRing p

/-- Let S be perfect with p = 0 and i a map from a perfect S-algebra B to an S-algebra A. Suppose
that for every field k and every map a : B → k some injective map η from k to a perfect S-algebra
makes η ∘ a factor through i. Then i is injective after tensoring with any perfect S-algebra. -/
private theorem injective_rTensor_of_field_maps_factor [PerfectRing S p]
    (B : PerfectAlgCat p S) {A : Type u} [CommRing A] [Algebra S A] (i : B.obj →ₐ[S] A)
    (h_factor : ∀ (k : Type u) [Field k] [Algebra S k] (a : B.obj →ₐ[S] k),
      ∃ (K : PerfectAlgCat p S) (η : k →ₐ[S] K.obj) (ψ : A →ₐ[S] K.obj),
        Injective η ∧ ψ.comp i = η.comp a)
    (D : PerfectAlgCat p S) : Injective (i.toLinearMap.rTensor D.obj) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  -- `B ⊗ D` is perfect, so reduced; it suffices that `x` lies in every prime `J`.
  have : IsReduced (B.obj ⊗[S] D.obj) := by
    rcases subsingleton_or_nontrivial (B.obj ⊗[S] D.obj) with h | h
    · exact ⟨fun _ _ ↦ Subsingleton.elim _ _⟩
    have : Nontrivial S := (algebraMap S (B.obj ⊗[S] D.obj)).domain_nontrivial
    have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
    let := TauCeti.charP_of_ringHom_of_prime (algebraMap S (B.obj ⊗[S] D.obj)) p
    let := perfectRing_tensor hp B D
    exact TauCeti.isReduced_of_perfectRing (B.obj ⊗[S] D.obj) p
  refine IsNilpotent.eq_zero (nilpotent_iff_mem_prime.2 fun J _ ↦ ?_)
  let φ := IsScalarTower.toAlgHom S (B.obj ⊗[S] D.obj) J.ResidueField
  obtain ⟨K, η, ψ, h_inj, hψ⟩ := h_factor _ (φ.comp includeLeft)
  -- `η ∘ φ` factors through `A ⊗ D`, so it kills `x`.
  have factor (u : B.obj ⊗[S] D.obj) : η (φ u) =
      productMap ψ (η.comp (φ.comp includeRight)) (i.toLinearMap.rTensor D.obj u) := by
    induction u with
    | tmul b d =>
      have hb : ψ (i b) = η (φ (b ⊗ₜ 1)) := AlgHom.congr_fun hψ b
      simp [hb, ← map_mul]
    | add u v hu hv => simp [hu, hv]
  simpa [φ] using show φ x = 0 from h_inj (by simp [factor, hx])

end CharPBase

/-- The relation f = g T in terms of T⁻¹: (g - f T⁻¹) = -(f - g T) T⁻¹. -/
private theorem invert_toLaurent_C_sub_C_mul_X {R : Type u} [CommRing R] (f g : R) :
    invert (C g - C f * X).toLaurent = -(C f - C g * X).toLaurent * T (-1) := by
  have h_inv : (T 1 * T (-1) : R[T;T⁻¹]) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  simp only [map_sub, map_mul, toLaurent_C, toLaurent_X, invert_C, invert_T]
  linear_combination -LaurentPolynomial.C g * h_inv

/-- If P(T) - Q(T⁻¹) = (f - g T)(U(T) + T⁻¹ V(T⁻¹)), then P - (f - g X) U and Q - (g - f X) V are
the same constant. -/
private theorem exists_C_of_toLaurent_sub_invert_eq {R : Type u} [CommRing R] (f g : R)
    (P Q U V : R[X])
    (h_eq : P.toLaurent - invert Q.toLaurent =
      (C f - C g * X).toLaurent * (U.toLaurent + invert V.toLaurent * T (-1))) :
    ∃ c : R, P - (C f - C g * X) * U = C c ∧ Q - (C g - C f * X) * V = C c := by
  refine eq_C_of_toLaurent_eq _ _ ?_
  calc (P - (C f - C g * X) * U).toLaurent
      = P.toLaurent - (C f - C g * X).toLaurent * U.toLaurent := by rw [map_sub, map_mul]
    _ = invert Q.toLaurent - invert (C g - C f * X).toLaurent * invert V.toLaurent := by
        rw [invert_toLaurent_C_sub_C_mul_X]
        linear_combination h_eq
    _ = invert (Q - (C g - C f * X) * V).toLaurent := by simp only [map_sub, map_mul]

/-- If p = 0 in S, every S-algebra k that is a field maps injectively to a perfect S-algebra. -/
private theorem exists_injective_algHom_perfect (hp : (p : S) = 0) (k : Type u)
    [Field k] [Algebra S k] :
    ∃ (K : PerfectAlgCat p S) (η : k →ₐ[S] K.obj), Injective η := by
  have : CharP k p := (charP_iff_prime_eq_zero Fact.out).2 (natCast_eq_zero_of_algebra hp k)
  algebraize [(PerfectClosure.of k p).comp (algebraMap S k)]
  exact ⟨⟨.of S (PerfectClosure k p), inferInstance⟩,
    { toRingHom := PerfectClosure.of k p, commutes' := fun _ ↦ rfl },
    (PerfectClosure.of k p).injective⟩

omit [Fact p.Prime] in
/-- On a perfect algebra `A`, the map `x ↦ x ^ p ^ n` is bijective for every `n`. -/
private theorem bijective_pow_prime_pow (A : PerfectAlgCat p S) (n : ℕ) :
    Bijective fun x : A.obj ↦ x ^ p ^ n :=
  (A.property.pow _ p n).bijective_frobenius

/-- Let p = 0 in S and B, B₁, B₂, B₀ be perfect S-algebras. Let E₁, E₂ map B[X] to B₁, B₂, let E₀
map B[T, T⁻¹] to B₀, and let j₁, j₂ map B₁, B₂ to B₀ with j₁ (E₁ P) = E₀ (P(T)) and
j₂ (E₂ P) = E₀ (P(T⁻¹)). If every element of B₀ has a p^n-th power in the image of E₀, then
(y, z) ↦ j₁ y - j₂ z maps onto B₀. -/
private theorem surjective_blowup_difference (hp : (p : S) = 0) {B B₁ B₂ B₀ : PerfectAlgCat p S}
    (E₁ : B.obj[X] →ₐ[S] B₁.obj) (E₂ : B.obj[X] →ₐ[S] B₂.obj)
    (E₀ : B.obj[T;T⁻¹] →ₐ[S] B₀.obj) (j₁ : B₁.obj →ₐ[S] B₀.obj) (j₂ : B₂.obj →ₐ[S] B₀.obj)
    (hj₁ : ∀ P : B.obj[X], j₁ (E₁ P) = E₀ P.toLaurent)
    (hj₂ : ∀ P : B.obj[X], j₂ (E₂ P) = E₀ (invert P.toLaurent))
    (h_root : ∀ w : B₀.obj, ∃ (n : ℕ) (r : B.obj[T;T⁻¹]), E₀ r = w ^ p ^ n) :
    Surjective (j₁.toLinearMap.coprod (-j₂.toLinearMap)) := by
  intro w
  -- `w ^ p ^ n` is the image of `P(T) + T⁻¹ Q(T⁻¹)`; take roots of both terms.
  obtain ⟨n, r, hw⟩ := h_root w
  obtain ⟨⟨P, Q⟩, rfl⟩ := surjective_toLaurent_add_invert r
  obtain ⟨y, hy⟩ : ∃ y, y ^ p ^ n = E₁ P := (bijective_pow_prime_pow B₁ n).surjective _
  obtain ⟨z, hz⟩ : ∃ z, z ^ p ^ n = E₂ (X * Q) := (bijective_pow_prime_pow B₂ n).surjective _
  refine ⟨(y, -z), (bijective_pow_prime_pow B₀ n).injective ?_⟩
  calc j₁.toLinearMap.coprod (-j₂.toLinearMap) (y, -z) ^ p ^ n
      = j₁ y ^ p ^ n + j₂ z ^ p ^ n := by
        simp [add_pow_prime_pow_eq out, natCast_eq_zero_of_algebra hp]
    _ = j₁ (E₁ P) + j₂ (E₂ (X * Q)) := by rw [← map_pow, ← map_pow, hy, hz]
    _ = w ^ p ^ n := by rw [hj₁, hj₂, ← hw, map_add]

omit [Fact p.Prime] in
/-- Let B, B₁, B₂, B₀ be perfect S-algebras (x ↦ x^p is bijective on them). Let E₁, E₂ map B[X] to
B₁, B₂, let E₀ map B[T, T⁻¹] to B₀, and let j₁, j₂ satisfy j₁ (E₁ P) = E₀ (P(T)) and j₂ (E₂ P) = E₀
(P(T⁻¹)). Suppose E₁, E₂ kill f - g X, respectively g - f X, every element of B₁, B₂ has a p^n-th
power in the image of E₁, E₂, and elements with the same image under E₀ have p^n-th powers congruent
modulo f - g T. Then y in B₁ and z in B₂ with j₁ y = j₂ z are E₁ r and E₂ r for one constant r in
B. -/
private theorem exists_eq_of_blowup_glue_eq {B B₁ B₂ B₀ : PerfectAlgCat p S} (f g : B.obj)
    (E₁ : B.obj[X] →ₐ[S] B₁.obj) (E₂ : B.obj[X] →ₐ[S] B₂.obj)
    (E₀ : B.obj[T;T⁻¹] →ₐ[S] B₀.obj) (j₁ : B₁.obj →ₐ[S] B₀.obj) (j₂ : B₂.obj →ₐ[S] B₀.obj)
    (hj₁ : ∀ P : B.obj[X], j₁ (E₁ P) = E₀ P.toLaurent)
    (hj₂ : ∀ P : B.obj[X], j₂ (E₂ P) = E₀ (invert P.toLaurent))
    (h_rel₁ : E₁ (C f - C g * X) = 0) (h_rel₂ : E₂ (C g - C f * X) = 0)
    (h_root₁ : ∀ y : B₁.obj, ∃ (n : ℕ) (P : B.obj[X]), E₁ P = y ^ p ^ n)
    (h_root₂ : ∀ z : B₂.obj, ∃ (n : ℕ) (Q : B.obj[X]), E₂ Q = z ^ p ^ n)
    (h_ker₀ : ∀ r s : B.obj[T;T⁻¹], E₀ r = E₀ s →
      ∃ n : ℕ, (C f - C g * X).toLaurent ∣ r ^ p ^ n - s ^ p ^ n)
    {y : B₁.obj} {z : B₂.obj} (hyz : j₁ y = j₂ z) :
    ∃ r : B.obj, E₁ (C r) = y ∧ E₂ (C r) = z := by
  -- Powers of `y` and `z` are images of polynomials, and some powers of these differ in
  -- `B[T, T⁻¹]` by a multiple of `f - g T`.
  obtain ⟨n, P, hP⟩ := h_root₁ y
  obtain ⟨m, Q, hQ⟩ := h_root₂ (z ^ p ^ n)
  have h_same : E₀ (P.toLaurent ^ p ^ m) = E₀ (invert Q.toLaurent) := by
    simp [← hj₁, ← hj₂, hP, hQ, hyz]
  obtain ⟨N, W, hW⟩ := h_ker₀ _ _ h_same
  obtain ⟨⟨U, V⟩, rfl⟩ := surjective_toLaurent_add_invert W
  -- As `(f - g T) T⁻¹ = -(g - f T⁻¹)`, the polynomials corrected by multiples of the relations
  -- agree as Laurent polynomials, so both are one constant `c`. Its root maps to `(y, z)`.
  have h_diff : ((P ^ p ^ m) ^ p ^ N).toLaurent - invert (Q ^ p ^ N).toLaurent =
      (C f - C g * X).toLaurent * (U.toLaurent + invert V.toLaurent * T (-1)) := by
    simpa using hW
  obtain ⟨c, hPc, hQc⟩ := exists_C_of_toLaurent_sub_invert_eq f g _ _ U V h_diff
  obtain ⟨r, rfl⟩ : ∃ r, r ^ p ^ (n + m + N) = c := (bijective_pow_prime_pow B _).surjective c
  have hy : E₁ (C r) ^ p ^ (n + m + N) = y ^ p ^ (n + m + N) := by
    simpa [hP, h_rel₁, pow_add, pow_mul] using (congrArg E₁ hPc).symm
  have hz : E₂ (C r) ^ p ^ (n + m + N) = z ^ p ^ (n + m + N) := by
    simpa [hQ, h_rel₂, pow_add, pow_mul] using (congrArg E₂ hQc).symm
  exact ⟨r, (bijective_pow_prime_pow B₁ _).injective hy,
    (bijective_pow_prime_pow B₂ _).injective hz⟩

/-- Let p = 0 in S. Suppose maps from B[X] to perfect S-algebras that kill f - g X factor through
E₁ : B[X] → B₁, and those that kill g - f X factor through E₂ : B[X] → B₂. Then every point
a : B → k of B in a field becomes, after some injective map η from k to a perfect S-algebra, a
point that factors through B → B₁ × B₂. -/
private theorem exists_factor_through_blowup_charts (hp : (p : S) = 0) {B B₁ B₂ : PerfectAlgCat p S}
    (f g : B.obj)
    (E₁ : B.obj[X] →ₐ[S] B₁.obj) (E₂ : B.obj[X] →ₐ[S] B₂.obj)
    (h_lift₁ : ∀ {K : PerfectAlgCat p S} (φ : B.obj[X] →ₐ[S] K.obj), φ (C f - C g * X) = 0 →
      ∃ ψ : B₁.obj →ₐ[S] K.obj, ψ.comp E₁ = φ)
    (h_lift₂ : ∀ {K : PerfectAlgCat p S} (φ : B.obj[X] →ₐ[S] K.obj), φ (C g - C f * X) = 0 →
      ∃ ψ : B₂.obj →ₐ[S] K.obj, ψ.comp E₂ = φ)
    (k : Type u) [Field k] [Algebra S k] (a : B.obj →ₐ[S] k) :
    ∃ (K : PerfectAlgCat p S) (η : k →ₐ[S] K.obj) (ψ : (B₁.obj × B₂.obj) →ₐ[S] K.obj),
      Injective η ∧ ψ.comp ((E₁.comp CAlgHom).prod (E₂.comp CAlgHom)) = η.comp a := by
  obtain ⟨K, η, hη⟩ := exists_injective_algHom_perfect hp k
  -- In `k` either `g ∣ f` or `f ∣ g`, so the point `η ∘ a` of `B` lifts to a chart.
  obtain ⟨w, hw | hw⟩ := PreValuationRing.cond (a g) (a f)
  · obtain ⟨ψ, hψ⟩ := h_lift₁ (η.comp (aevalTower a w)) (by simp [← hw])
    exact ⟨K, η, ψ.comp (.fst S _ _), hη,
      AlgHom.ext fun b ↦ by simpa using AlgHom.congr_fun hψ (C b)⟩
  · obtain ⟨ψ, hψ⟩ := h_lift₂ (η.comp (aevalTower a w)) (by simp [← hw])
    exact ⟨K, η, ψ.comp (.snd S _ _), hη,
      AlgHom.ext fun b ↦ by simpa using AlgHom.congr_fun hψ (C b)⟩

/-- The two affine charts of `f V = g U` in the projective line over `B`, perfected.
For `S` perfect with `p = 0` and `f, g` in a perfect `S`-algebra `B`, there are perfect
`S`-algebras B₁ and B₂ under B, and B₀, such that (a) g ∣ f in B₁ and f ∣ g in B₂,
(b) B → B₁ × B₂ → B₀ → 0 is an exact sequence of S-modules, and (c) the first map is injective
after tensoring over S with any perfect S-algebra. -/
theorem exists_perfect_blowup_charts (hp : (p : S) = 0) [PerfectRing S p] (B : PerfectAlgCat p S)
    (f g : B.obj) :
    ∃ (B₁ B₂ B₀ : PerfectAlgCat p S) (i₁ : B.obj →ₐ[S] B₁.obj) (i₂ : B.obj →ₐ[S] B₂.obj)
        (j : (B₁.obj × B₂.obj) →ₗ[S] B₀.obj),
      i₁ g ∣ i₁ f ∧ i₂ f ∣ i₂ g ∧
      Surjective j ∧ Exact (i₁.prod i₂) j ∧
      ∀ D : PerfectAlgCat p S, Injective ((i₁.prod i₂).toLinearMap.rTensor D.obj) := by
  -- The charts are the perfections `B₁` of `B[X] / (f - g X)`, `B₂` of `B[X] / (g - f X)` and `B₀`
  -- of `B[T, T⁻¹] / (f - g T)`, with `j₁ : X ↦ T`, `j₂ : X ↦ T⁻¹` and `j (y, z) = j₁ y - j₂ z`.
  obtain ⟨B₁, E₁, lift₁, -, rel₁, root₁⟩ := exists_perfection_quotient hp _ (C f - C g * X)
  obtain ⟨B₂, E₂, lift₂, -, rel₂, root₂⟩ := exists_perfection_quotient hp _ (C g - C f * X)
  obtain ⟨B₀, E₀, -, ker₀, rel₀, root₀⟩ := exists_perfection_quotient hp _ (C f - C g * X).toLaurent
  obtain ⟨j₁, hj₁'⟩ := lift₁ (E₀.comp { toRingHom := toLaurent, commutes' := by simp }) rel₀
  obtain ⟨j₂, hj₂'⟩ := lift₂
    (E₀.comp { toRingHom := invert.toRingHom.comp toLaurent, commutes' := by simp })
    (show E₀ (invert (C g - C f * X).toLaurent) = 0 by
      simp [invert_toLaurent_C_sub_C_mul_X, rel₀, -map_sub])
  have hj₁ : ∀ P : B.obj[X], j₁ (E₁ P) = E₀ P.toLaurent := AlgHom.congr_fun hj₁'
  have hj₂ : ∀ P : B.obj[X], j₂ (E₂ P) = E₀ (invert P.toLaurent) := AlgHom.congr_fun hj₂'
  let i₁ : B.obj →ₐ[S] B₁.obj := E₁.comp CAlgHom
  let i₂ : B.obj →ₐ[S] B₂.obj := E₂.comp CAlgHom
  let j : (B₁.obj × B₂.obj) →ₗ[S] B₀.obj := j₁.toLinearMap.coprod (-j₂.toLinearMap)
  refine ⟨B₁, B₂, B₀, i₁, i₂, j, ?_, ?_,
    surjective_blowup_difference hp E₁ E₂ E₀ j₁ j₂ hj₁ hj₂ root₀,
    fun ⟨y, z⟩ ↦ ⟨fun hyz ↦ ?_, fun ⟨r, hr⟩ ↦ by simp [← hr, j, i₁, i₂, hj₁, hj₂]⟩,
    injective_rTensor_of_field_maps_factor hp B (i₁.prod i₂)
      (exists_factor_through_blowup_charts hp f g E₁ E₂ lift₁ lift₂)⟩
  · exact ⟨E₁ X, by simpa [i₁, sub_eq_zero] using rel₁⟩
  · exact ⟨E₂ X, by simpa [i₂, sub_eq_zero] using rel₂⟩
  · have h_glue : j₁ y = j₂ z := by simpa [j, add_neg_eq_zero] using hyz
    obtain ⟨r, hy, hz⟩ :=
      exists_eq_of_blowup_glue_eq f g E₁ E₂ E₀ j₁ j₂ hj₁ hj₂ rel₁ rel₂ root₁ root₂ ker₀ h_glue
    exact ⟨r, Prod.ext hy hz⟩

end TauCeti
