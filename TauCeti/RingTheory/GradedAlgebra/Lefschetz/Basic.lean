/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PerfectPairing.Finite
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.RingTheory.GradedAlgebra.PowMul
import TauCeti.Algebra.BigOperators.AlternatingSum
import TauCeti.Algebra.DirectSum.IsCompl
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# Lefschetz decomposition and Hodge–Riemann relations

For a degree-one class `ℓ` and a degree functional `deg` in top degree `r`, the Lefschetz
map for `2 * q ≤ r` is `powMul ℓ q (r - q) h`, where `h : q ≤ r - q`. Its signed
pairing is `form ℓ deg r q`. The Hodge–Riemann relations require positivity only on
`primitive ℓ r q`, including in the middle degree. There the form is independent of
the class by `form_eq_of_two_mul_eq`, although the primitive subspace can vary.

We use multiplicative homogeneous pieces. For the decomposition and signature criterion
we assume that every degree-zero vector is primitive, as holds when `ℓ ^ (r + 1) = 0`.
Poincaré duality means that `(x, y) ↦ deg (x * y)` is a perfect pairing in complementary
degrees. The signature criterion evaluates only products in degree `r`, so any linear
extension of the degree map works.

## Main results

* Under Poincaré duality over a field, `powMul_bijective_of_anisotropic` deduces hard
  Lefschetz from primitive anisotropy, in particular from Hodge–Riemann. Without Poincaré
  duality, `powMul_injective_of_separatingLeft` deduces injectivity of the Lefschetz map from
  left nondegeneracy of the signed form.
* Over a ring of scalars, `isInternal_summand` decomposes each piece up to the middle
  into images of primitive spaces if hard Lefschetz holds in all strictly lower degrees.
  For commutative multiplication, `summand_le_orthogonal` gives pairwise orthogonality.
* Over a division ring, `finrank_primitive_succ_add_finrank` computes the primitive dimension
  in a finite-dimensional piece up to the middle under hard Lefschetz in the preceding degree.
  Under hard Lefschetz in every degree up to the middle, `finrank_sub_eq_of_powMul_bijective`
  equates the dimensions of the pieces of complementary degrees `i` and `r - i`.
* Suppose the scalars form a division ring and left multiplication commutes with scalars.
  Assume the pieces from `a` to `b` have the same finite dimension and the power from
  `a` to `b` is injective. For `a < q ≤ (a + b) / 2`, the complementary
  power to degree `a + b - q` is bijective by `powMul_bijective_of_finrank_le` from
  `TauCeti.RingTheory.GradedAlgebra.PowMul`, and `primitive_eq_bot_of_finrank_le`
  gives vanishing of the primitive space in degree `q` for top degree `a + b`.
* Under Poincaré duality over a field, `powMul_bijective_iff_nondegenerate` identifies
  hard Lefschetz with nondegeneracy of the signed form in each degree up to the middle.
* For commutative multiplication over a linearly ordered field, in finite dimension up to
  the middle degree, `sigPos_sub_sigNeg_restrict_primitive_succ` expresses the primitive
  signature as the sum of two consecutive signatures under hard Lefschetz in the preceding
  degree.
* For commutative multiplication and Poincaré duality over a linearly ordered field,
  `posDef_restrict_primitive_iff_nondegenerate_and_signature` characterizes Hodge–Riemann
  by nondegeneracy and the alternating signature formula up to the middle degree.

The signature is the positive index minus the negative index, using Mathlib's `sigPos`
and `sigNeg` and their additivity in `TauCeti.LinearAlgebra.QuadraticForm.Signature`.

See Adiprasito, Huh and Katz, *Hodge theory for combinatorial geometries*, §7,
Definitions 7.1, 7.3–7.4, Propositions 7.2, 7.5–7.6 and the remark before Proposition 7.6.
The constant-dimension argument fills in the step for `a < q ≤ (a + b) / 2` omitted
from the sketch of Lemma 7.8 for the two-variable truncated polynomial algebra.
-/

public noncomputable section

open Module LinearMap Function

namespace TauCeti.Lefschetz

section Multiplication

variable {K R : Type*} [Semiring K] [Semiring R] [Module K R] [SMulCommClass K R R]
  {A : ℕ → Submodule K R} (ℓ : A 1) {q r : ℕ}

/-- The kernel of multiplication by `ℓ ^ (r - 2 * q + 1)` on degree `q`.
For `2 * q ≤ r` this is the primitive subspace. Above the middle degree, truncated
subtraction gives the kernel of multiplication by `ℓ`. -/
def primitive (r q : ℕ) : Submodule K (A q) :=
  ker ((mulLeft K ((ℓ : R) ^ (r - 2 * q + 1))).domRestrict (A q))

/-- The kernel defining `primitive` uses a map into the ambient algebra. -/
theorem primitive_def (r q : ℕ) :
    primitive ℓ r q = ker ((mulLeft K ((ℓ : R) ^ (r - 2 * q + 1))).domRestrict (A q)) := (rfl)

variable {ℓ} in
/-- Membership in `primitive ℓ r q` means that `ℓ ^ (r - 2 * q + 1)` kills the vector. -/
@[simp] theorem mem_primitive_iff {x : A q} :
    x ∈ primitive ℓ r q ↔ (ℓ : R) ^ (r - 2 * q + 1) * x = 0 := by
  rw [primitive_def, mem_ker, domRestrict_apply, mulLeft_apply]

/-- All degree-zero elements are primitive when the next power vanishes. -/
@[simp] theorem primitive_zero (ht : (ℓ : R) ^ (r + 1) = 0) : primitive ℓ r 0 = ⊤ := by
  ext
  simp [ht]

variable [SetLike.GradedMul A] {ℓ}

/-- If the pieces above the top degree `r` vanish, a product `ℓ ^ n * z` landing above `r`
vanishes. -/
theorem pow_mul_eq_zero_of_eq_bot (hA : ∀ n, r < n → A n = ⊥) {n i : ℕ} {z : R} (hz : z ∈ A i)
    (h : r < n + i) : (ℓ : R) ^ n * z = 0 := by
  have hm := (powMul ℓ i (i + n) (Nat.le_add_right i n) ⟨z, hz⟩).property
  rw [coe_powMul, Nat.add_sub_cancel_left, hA _ (by omega)] at hm
  exact (Submodule.mem_bot K).mp hm

variable (ℓ) in
/-- If the pieces above the top degree `r` vanish, every vector of degree zero is primitive. -/
theorem primitive_zero_eq_top_of_eq_bot (hA : ∀ n, r < n → A n = ⊥) : primitive ℓ r 0 = ⊤ :=
  eq_top_iff.mpr fun x _ ↦
    mem_primitive_iff.mpr (pow_mul_eq_zero_of_eq_bot hA x.property (by omega))

/-- The image of `primitive ℓ r i` in degree `q` under multiplication by `ℓ ^ (q - i)`. -/
def summand (ℓ : A 1) (r q : ℕ) (i : Fin (q + 1)) : Submodule K (A q) :=
  (primitive ℓ r i).map (powMul ℓ i q (Nat.le_of_lt_succ i.isLt))

/-- A Lefschetz summand is the image of a primitive subspace. -/
theorem summand_def (ℓ : A 1) (r q : ℕ) (i : Fin (q + 1)) :
    summand ℓ r q i = (primitive ℓ r i).map (powMul ℓ i q (Nat.le_of_lt_succ i.isLt)) := (rfl)

/-- Membership in a Lefschetz summand amounts to having a primitive preimage. -/
@[simp] theorem mem_summand_iff {i : Fin (q + 1)} {x : A q} :
    x ∈ summand ℓ r q i ↔ ∃ y ∈ primitive ℓ r i,
      powMul ℓ i q (Nat.le_of_lt_succ i.isLt) y = x := by
  rw [summand_def, Submodule.mem_map]

/-- The final summand is `primitive ℓ r q` itself. -/
@[simp] theorem summand_last (ℓ : A 1) (r q : ℕ) :
    summand ℓ r q (Fin.last q) = primitive ℓ r q := by
  simp [summand_def]

/-- All earlier summands are carried forward by multiplication by `ℓ`. -/
theorem summand_castSucc (ℓ : A 1) (r q : ℕ) (i : Fin (q + 1)) :
    summand ℓ r (q + 1) i.castSucc =
      (summand ℓ r q i).map (powMul ℓ q (q + 1) (Nat.le_succ q)) := by
  simp [summand_def, ← Submodule.map_comp]

/-- In positive degrees up to the middle, the primitive space is the kernel of the
power mapping to the degree complementary to the preceding one. -/
theorem primitive_succ_eq_ker_powMul (hq : 2 * (q + 1) ≤ r) :
    primitive ℓ r (q + 1) = ker (powMul ℓ (q + 1) (r - q) (by omega)) := by
  ext x
  rw [mem_primitive_iff, mem_ker, ← Submodule.coe_eq_zero, coe_powMul]
  have hexp : r - q - (q + 1) = r - 2 * (q + 1) + 1 := by omega
  rw [hexp]

end Multiplication

section Decomposition

variable {K R : Type*} [Ring K] [Semiring R] [Module K R] [SMulCommClass K R R]
  {A : ℕ → Submodule K R} [SetLike.GradedMul A] {ℓ : A 1} {r q : ℕ}

/-- Over a ring of scalars, up to the middle degree, hard Lefschetz in degree `q` splits
degree `q + 1` into the multiplication image and the primitive subspace. -/
theorem isCompl_range_powMul_primitive (hq : 2 * (q + 1) ≤ r)
    (hl : Bijective (powMul ℓ q (r - q) (by omega))) :
    IsCompl (range (powMul ℓ q (q + 1) (Nat.le_succ q))) (primitive ℓ r (q + 1)) := by
  let : AddCommGroup R := Module.addCommMonoidToAddCommGroup K
  rw [primitive_succ_eq_ker_powMul hq]
  exact (LinearMap.bijective_comp_iff.mp (by rw [powMul_comp_powMul]; exact hl)).2.1

/-- Over a ring of scalars, the Lefschetz summands give an internal direct sum up to the
middle degree if every degree-zero vector is primitive and hard Lefschetz holds in
strictly lower degrees. -/
theorem isInternal_summand (ht : primitive ℓ r 0 = ⊤) (hq : 2 * q ≤ r)
    (hl : ∀ p (_hp : p < q), Bijective (powMul ℓ p (r - p) (by omega))) :
    DirectSum.IsInternal (summand ℓ r q) := by
  induction q with
  | zero =>
    let : AddCommGroup R := Module.addCommMonoidToAddCommGroup K
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    simp [summand_def, ht]
  | succ q ih =>
    have h := ih (by omega) (fun p hp ↦ hl p (by omega))
    have hprev := hl q (Nat.lt_succ_self q)
    have hi := powMul_succ_injective_of_powMul_injective (by omega) hprev.injective
    apply h.map_of_isCompl_succAbove hi (Fin.last (q + 1))
    · rw [Fin.succAbove_last]
      exact summand_castSucc ℓ r q
    · rw [summand_last]
      exact isCompl_range_powMul_primitive hq hprev

end Decomposition

section Forms

variable {K R : Type*} [CommRing K] [Semiring R] [Algebra K R]
  {A : ℕ → Submodule K R} (ℓ : A 1) (deg : R →ₗ[K] K) {r q : ℕ}

/-- The signed form `(x, y) ↦ (-1)^q * deg (ℓ^(r - 2*q) * (x * y))`.
For `2 * q ≤ r` this is the Hodge–Riemann form. Above the middle degree the power is `1`. -/
def form (r q : ℕ) : LinearMap.BilinForm K (A q) :=
  (-1 : K) ^ q •
    ((LinearMap.mul K R).compr₂ (deg.comp (mulLeft K ((ℓ : R) ^ (r - 2 * q))))).domRestrict₁₂
      (A q) (A q)

/-- The signed form uses the degree functional precomposed with multiplication
by `ℓ ^ (r - 2 * q)` and the sign `(-1) ^ q`. -/
theorem form_def (r q : ℕ) :
    form ℓ deg r q =
      (-1 : K) ^ q •
        ((LinearMap.mul K R).compr₂ (deg.comp (mulLeft K ((ℓ : R) ^ (r - 2 * q))))).domRestrict₁₂
          (A q) (A q) := (rfl)

/-- Evaluation of the signed form. -/
@[simp] theorem form_apply (r q : ℕ) (x y : A q) :
    form ℓ deg r q x y = (-1 : K) ^ q * deg ((ℓ : R) ^ (r - 2 * q) * (x.val * y.val)) := by
  simp only [form_def, LinearMap.smul_apply, smul_eq_mul, domRestrict₁₂_apply, compr₂_apply,
    LinearMap.mul_apply', LinearMap.comp_apply, mulLeft_apply]

variable {ℓ deg} in
/-- In the top degree `r = n + 2 * q`, the degree of `ℓ ^ n * (x * y)` for `x` and `y` of degree `q`
is `(-1) ^ q` times their signed form. -/
theorem deg_pow_mul_mul_eq_neg_one_pow_mul_form {n : ℕ} (hn : n + q + q = r) (x y : A q) :
    deg ((ℓ : R) ^ n * ((x : R) * y)) = (-1) ^ q * form ℓ deg r q x y := by
  rw [form_apply, show r - 2 * q = n by omega, ← mul_assoc ((-1 : K) ^ q), ← mul_pow]
  simp

variable {deg} in
/-- In the middle degree the signed form is independent of the degree-one class. -/
theorem form_eq_of_two_mul_eq (h : 2 * q = r) (ℓ ℓ' : A 1) :
    form ℓ deg r q = form ℓ' deg r q := by
  ext x y
  simp only [form_apply, ← h, Nat.sub_self, pow_zero]

variable [SetLike.GradedMul A]

/-- The signed form evaluates the degree pairing on the Lefschetz image and the
second argument, with the sign determined by the degree. -/
theorem form_eq_neg_one_pow_mul_domRestrict₁₂_powMul (hq : 2 * q ≤ r) (x y : A q) :
    form ℓ deg r q x y = (-1 : K) ^ q *
      ((LinearMap.mul K R).compr₂ deg).domRestrict₁₂ (A (r - q)) (A q)
        (powMul ℓ q (r - q) (by omega) x) y := by
  simp only [form_apply, domRestrict₁₂_apply, compr₂_apply, LinearMap.mul_apply',
    coe_powMul_lefschetz, mul_assoc]

/-- Up to the middle degree, the signed form is the complementary degree pairing
precomposed in the first slot with the Lefschetz map and scaled by `(-1) ^ q`. -/
theorem form_eq_neg_one_pow_smul_domRestrict₁₂_comp_powMul (hq : 2 * q ≤ r) :
    form ℓ deg r q = (-1 : K) ^ q •
      (((LinearMap.mul K R).compr₂ deg).domRestrict₁₂ (A (r - q)) (A q)).comp
        (powMul ℓ q (r - q) (by omega)) := by
  ext x y
  simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply,
    form_eq_neg_one_pow_mul_domRestrict₁₂_powMul ℓ deg hq]

end Forms

section Orthogonality

variable {K R : Type*} [CommRing K] [CommSemiring R] [Algebra K R]
  {A : ℕ → Submodule K R} (ℓ : A 1) (deg : R →ₗ[K] K) {r q : ℕ}

/-- Commutativity makes the signed form symmetric. -/
theorem isSymm_form (r q : ℕ) : (form ℓ deg r q).IsSymm :=
  ⟨fun x y ↦ by rw [form_apply, form_apply, mul_comm x.val]⟩

/-- Over a field in which `2` is invertible, the primitive subspace of a finite-dimensional piece
has a basis that is orthogonal for the signed form. -/
theorem exists_orthogonal_basis_primitive {K R : Type*} [Field K] [NeZero (2 : K)] [CommRing R]
    [Algebra K R] {A : ℕ → Submodule K R} (ℓ : A 1) (deg : R →ₗ[K] K) (r q : ℕ)
    [FiniteDimensional K (A q)] :
    ∃ b : Basis (Fin (finrank K (primitive ℓ r q))) K (primitive ℓ r q),
      Pairwise fun j j' ↦ form ℓ deg r q (b j) (b j') = 0 := by
  let := invertibleOfNonzero (two_ne_zero' K)
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (K := K)
    (V := primitive ℓ r q) (LinearMap.BilinForm.isSymm_iff.mp
      ((isSymm_form ℓ deg r q).restrict (primitive ℓ r q)))
  exact ⟨b, fun j j' h ↦ hb h⟩

variable [SetLike.GradedMul A]

/-- In a common target degree, a power applied to a primitive vector pairs to zero
with every power coming from a strictly lower degree. -/
theorem form_powMul_powMul_eq_zero_of_mem_primitive {a b : ℕ} (hab : a < b) (hbq : b ≤ q)
    (x : A a) {y : A b} (hy : y ∈ primitive ℓ r b) :
    form ℓ deg r q (powMul ℓ a q (hab.le.trans hbq) x) (powMul ℓ b q hbq y) = 0 := by
  have hle : r - 2 * b + 1 ≤ r - 2 * q + (q - a) + (q - b) := by omega
  have hz := pow_mul_eq_zero_of_le hle (mem_primitive_iff.mp hy)
  have hprod : (ℓ : R) ^ (r - 2 * q) * (ℓ.val ^ (q - a) * x.val * (ℓ.val ^ (q - b) * y.val)) =
      (ℓ : R) ^ (r - 2 * q + (q - a) + (q - b)) * y.val * x.val := by ring
  rw [form_apply, coe_powMul, coe_powMul, hprod, hz, zero_mul, map_zero, mul_zero]

/-- The kernel `primitive ℓ r (q + 1)` is orthogonal to the image of multiplication by `ℓ`. -/
theorem primitive_le_orthogonal_range_powMul (r q : ℕ) :
    primitive ℓ r (q + 1) ≤
      (form ℓ deg r (q + 1)).orthogonal (range (powMul ℓ q (q + 1) (Nat.le_succ q))) := by
  intro y hy
  rw [BilinForm.mem_orthogonal_iff]
  simp only [LinearMap.mem_range]
  rintro _ ⟨x, rfl⟩
  simpa only [powMul_refl, LinearMap.id_apply] using
    form_powMul_powMul_eq_zero_of_mem_primitive ℓ deg (Nat.lt_succ_self q) le_rfl x hy

/-- Up to the middle degree, pulling back by multiplication by `ℓ` reverses the sign
of the preceding form. -/
theorem form_powMul_powMul (hq : 2 * (q + 1) ≤ r) (x y : A q) :
    form ℓ deg r (q + 1)
      (powMul ℓ q (q + 1) (Nat.le_succ q) x) (powMul ℓ q (q + 1) (Nat.le_succ q) y) =
      -form ℓ deg r q x y := by
  have he : r - 2 * q = r - 2 * (q + 1) + 2 := by omega
  have hprod : (ℓ : R) ^ (r - 2 * (q + 1)) * (ℓ.val * x.val * (ℓ.val * y.val)) =
      (ℓ : R) ^ (r - 2 * q) * (x.val * y.val) := by
    rw [he]
    ring
  simp only [form_apply, coe_powMul, Nat.add_sub_cancel_left, pow_one, hprod]
  rw [pow_succ (-1 : K)]
  ring

/-- The Lefschetz summands are pairwise orthogonal for the signed form. -/
theorem summand_le_orthogonal {i j : Fin (q + 1)} (hij : i ≠ j) :
    summand ℓ r q j ≤ (form ℓ deg r q).orthogonal (summand ℓ r q i) := by
  intro y hy
  rw [BilinForm.mem_orthogonal_iff]
  intro x hx
  obtain ⟨u, hu, rfl⟩ := mem_summand_iff.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_summand_iff.mp hy
  rcases lt_or_gt_of_ne hij with h | h
  · exact form_powMul_powMul_eq_zero_of_mem_primitive ℓ deg h (Nat.le_of_lt_succ j.isLt) u hv
  · rw [(isSymm_form ℓ deg r q).eq]
    exact form_powMul_powMul_eq_zero_of_mem_primitive ℓ deg h (Nat.le_of_lt_succ i.isLt) v hu

end Orthogonality

section Duality

/-- For `2 * q ≤ r`, primitive anisotropy in degree `q` gives injectivity of the
Lefschetz map in that degree even without Poincaré duality. -/
theorem powMul_injective_of_anisotropic {K R : Type*} [CommRing K] [Semiring R] [Algebra K R]
    {A : ℕ → Submodule K R} [SetLike.GradedMul A]
    {ℓ : A 1} {deg : R →ₗ[K] K} {r q : ℕ} (hq : 2 * q ≤ r)
    (hr : ((form ℓ deg r q).toQuadraticMap.restrict (primitive ℓ r q)).Anisotropic) :
    Injective (powMul ℓ q (r - q) (by omega)) := by
  let : Ring R := Algebra.semiringToRing K
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [← Submodule.coe_eq_zero, coe_powMul_lefschetz] at hx
  have hp : x ∈ primitive ℓ r q :=
    mem_primitive_iff.mpr (pow_mul_eq_zero_of_le (Nat.le_succ _) hx)
  exact (Submodule.mk_eq_zero _ hp).mp (hr ⟨x, hp⟩ (by simp [← mul_assoc, hx]))

/-- For `2 * q ≤ r`, if no nonzero vector of degree `q` is orthogonal to the whole piece for
the signed form, then the Lefschetz map in degree `q` is injective, even without Poincaré
duality. -/
theorem powMul_injective_of_separatingLeft {K R : Type*} [CommRing K] [Semiring R] [Algebra K R]
    {A : ℕ → Submodule K R} [SetLike.GradedMul A]
    {ℓ : A 1} {deg : R →ₗ[K] K} {r q : ℕ} (hq : 2 * q ≤ r)
    (hn : (form ℓ deg r q).SeparatingLeft) :
    Injective (powMul ℓ q (r - q) (by omega)) := by
  let : Ring R := Algebra.semiringToRing K
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine hn x fun y ↦ ?_
  simp [form_eq_neg_one_pow_mul_domRestrict₁₂_powMul ℓ deg hq, hx]

variable {K R : Type*} [Field K] [Semiring R] [Algebra K R]
  {A : ℕ → Submodule K R} [SetLike.GradedMul A]
  {ℓ : A 1} {deg : R →ₗ[K] K} {r q : ℕ}

/-- Under Poincaré duality over a field, hard Lefschetz in degree `q` up to the middle
is equivalent to nondegeneracy of the signed form in that degree. -/
theorem powMul_bijective_iff_nondegenerate (hq : 2 * q ≤ r)
    (hpd : (((LinearMap.mul K R).compr₂ deg).domRestrict₁₂ (A (r - q)) (A q)).IsPerfPair) :
    Bijective (powMul ℓ q (r - q) (by omega)) ↔
      (form ℓ deg r q).Nondegenerate := by
  let : Ring R := Algebra.semiringToRing K
  have := hpd.finiteDimensional_right
  rw [bijective_iff_injective_of_isPerfPair _ hpd, BilinForm.nondegenerate_iff_ker_eq_bot,
    form_eq_neg_one_pow_smul_domRestrict₁₂_comp_powMul ℓ deg hq, ker_smul _ _ (by simp),
    ker_comp_of_ker_eq_bot _
      (ker_eq_bot_of_injective hpd.bijective_left.injective), ker_eq_bot]

/-- Under Poincaré duality over a field, primitive anisotropy in degree `q` implies
hard Lefschetz in degree `q` for `2 * q ≤ r`. -/
theorem powMul_bijective_of_anisotropic (hq : 2 * q ≤ r)
    (hpd : (((LinearMap.mul K R).compr₂ deg).domRestrict₁₂ (A (r - q)) (A q)).IsPerfPair)
    (hr : ((form ℓ deg r q).toQuadraticMap.restrict (primitive ℓ r q)).Anisotropic) :
    Bijective (powMul ℓ q (r - q) (by omega)) :=
  (bijective_iff_injective_of_isPerfPair _ hpd).mpr (powMul_injective_of_anisotropic hq hr)

end Duality

section Dimensions

/-- Suppose multiplication by `ℓ ^ (b - a)` is injective from degree `a` to degree `b`.
For `a < q ≤ (a + b) / 2`, the kernel of multiplication by `ℓ ^ (a + b - 2 * q + 1)`
on `A q` vanishes if `A q` is finite-dimensional of dimension at most that of `A a`. -/
theorem primitive_eq_bot_of_finrank_le {K R : Type*} [DivisionRing K] [Semiring R]
    [Module K R] [SMulCommClass K R R] {A : ℕ → Submodule K R} [SetLike.GradedMul A]
    {ℓ : A 1} {a b q : ℕ} [Module.Finite K (A q)] (ha : a < q) (hq : 2 * q ≤ a + b)
    (hl : Injective (powMul ℓ a b (by omega))) (hd : finrank K (A q) ≤ finrank K (A a)) :
    primitive ℓ (a + b) q = ⊥ := by
  cases q with
  | zero => omega
  | succ q =>
    rw [primitive_succ_eq_ker_powMul hq]
    apply ker_eq_bot_of_injective
    have hbij := powMul_bijective_of_powMul_injective_of_finrank_le ha.le (by omega) hl hd
    rw [← Injective.of_comp_iff' _ hbij, ← LinearMap.coe_comp, powMul_comp_powMul]
    exact powMul_injective_of_powMul_injective (by omega) (by omega) hl

/-- If degree `q + 1` is finite-dimensional and `2 * (q + 1) ≤ r`, hard Lefschetz in degree `q`
makes the primitive dimension in degree `q + 1` the difference of consecutive dimensions. -/
theorem finrank_primitive_succ_add_finrank {K R : Type*} [DivisionRing K] [Semiring R]
    [Module K R] [SMulCommClass K R R] {A : ℕ → Submodule K R} [SetLike.GradedMul A]
    {ℓ : A 1} {r q : ℕ} [Module.Finite K (A (q + 1))] (hq : 2 * (q + 1) ≤ r)
    (hl : Bijective (powMul ℓ q (r - q) (by omega))) :
    finrank K (primitive ℓ r (q + 1)) + finrank K (A q) = finrank K (A (q + 1)) := by
  let : AddCommGroup R := Module.addCommMonoidToAddCommGroup K
  have hi := powMul_succ_injective_of_powMul_injective (by omega) hl.injective
  simpa only [finrank_range_of_inj hi] using
    Submodule.finrank_add_eq_of_isCompl (isCompl_range_powMul_primitive hq hl).symm

/-- Under hard Lefschetz in every degree up to the middle, the pieces of complementary degrees
`i` and `r - i` have the same dimension. -/
theorem finrank_sub_eq_of_powMul_bijective {K R : Type*} [Semiring K] [Semiring R] [Module K R]
    [SMulCommClass K R R] {A : ℕ → Submodule K R} [SetLike.GradedMul A] {ℓ : A 1} {r i : ℕ}
    (hl : ∀ p (hp : 2 * p ≤ r), Bijective (powMul ℓ p (r - p) (by omega))) (hi : i ≤ r) :
    finrank K (A (r - i)) = finrank K (A i) := by
  rcases le_total (2 * i) r with h | h
  · exact (LinearEquiv.ofBijective _ (hl i h)).finrank_eq.symm
  · have := (LinearEquiv.ofBijective _ (hl (r - i) (by omega))).finrank_eq
    rwa [show r - (r - i) = i by omega] at this

variable {K R : Type*} [Semiring K] [AddCommMonoid R] [Module K R]

/-- The signature predicted by Hodge–Riemann in degree `q`, with the dimension in
degree `-1` taken as zero. -/
def expectedSignature (A : ℕ → Submodule K R) (q : ℕ) : ℤ :=
  ∑ p ∈ Finset.range (q + 1), (-1 : ℤ) ^ (q - p) *
    ((finrank K (A p) : ℤ) - if p = 0 then 0 else (finrank K (A (p - 1)) : ℤ))

/-- The alternating sum of first differences of the dimensions. -/
theorem expectedSignature_def (A : ℕ → Submodule K R) (q : ℕ) :
    expectedSignature A q = ∑ p ∈ Finset.range (q + 1), (-1 : ℤ) ^ (q - p) *
      ((finrank K (A p) : ℤ) - if p = 0 then 0 else (finrank K (A (p - 1)) : ℤ)) := (rfl)

/-- The expected signature starts with the dimension of degree zero. -/
@[simp] theorem expectedSignature_zero (A : ℕ → Submodule K R) :
    expectedSignature A 0 = finrank K (A 0) := by simp [expectedSignature_def]

/-- Each step adds the difference of consecutive dimensions and reverses the earlier signs. -/
theorem expectedSignature_succ (A : ℕ → Submodule K R) (q : ℕ) :
    expectedSignature A (q + 1) =
      (finrank K (A (q + 1)) : ℤ) - finrank K (A q) - expectedSignature A q := by
  rw [expectedSignature_def, expectedSignature_def, sum_range_succ_neg_one_pow_sub_mul]
  simp

end Dimensions

section Signature

variable {K R : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [CommRing R] [Algebra K R] {A : ℕ → Submodule K R} [SetLike.GradedMul A] {r q : ℕ}
  {ℓ : A 1} {deg : R →ₗ[K] K}

/-- Over a linearly ordered field with commutative multiplication, suppose degree `q + 1`
is finite-dimensional and at most the middle degree. Under hard Lefschetz in degree `q`,
the signature on the primitive space in degree `q + 1` is the sum of the signatures in
degrees `q + 1` and `q`. -/
theorem sigPos_sub_sigNeg_restrict_primitive_succ [FiniteDimensional K (A (q + 1))]
    (hq : 2 * (q + 1) ≤ r)
    (hl : Bijective (powMul ℓ q (r - q) (by omega))) :
    (sigPos (M := primitive ℓ r (q + 1))
      ((form ℓ deg r (q + 1)).toQuadraticMap.restrict (primitive ℓ r (q + 1))) : ℤ) -
      sigNeg (M := primitive ℓ r (q + 1))
        ((form ℓ deg r (q + 1)).toQuadraticMap.restrict (primitive ℓ r (q + 1))) =
    ((sigPos (form ℓ deg r (q + 1)).toQuadraticMap : ℤ) -
      sigNeg (form ℓ deg r (q + 1)).toQuadraticMap) +
    ((sigPos (form ℓ deg r q).toQuadraticMap : ℤ) - sigNeg (form ℓ deg r q).toQuadraticMap) := by
  let Q := (form ℓ deg r q).toQuadraticMap
  let Q' := (form ℓ deg r (q + 1)).toQuadraticMap
  let f : A q →ₗ[K] A (q + 1) := powMul ℓ q (q + 1) (Nat.le_succ q)
  have hi : Injective f := powMul_succ_injective_of_powMul_injective (by omega) hl.injective
  have := FiniteDimensional.of_injective f hi
  have hc : IsCompl (range f) (primitive ℓ r (q + 1)) := isCompl_range_powMul_primitive hq hl
  have ho : ∀ a ∈ range f, ∀ c ∈ primitive ℓ r (q + 1), QuadraticMap.polar Q' a c = 0 :=
    fun _ ha _ hc' ↦
      (isSymm_form ℓ deg r (q + 1)).isRefl.polar_toQuadraticMap_eq_zero_of_mem_orthogonal ha
        (primitive_le_orthogonal_range_powMul ℓ deg r q hc')
  have he : (Q'.restrict (range f)).comp f.rangeRestrict = -Q := by
    ext x
    simp only [QuadraticMap.comp_apply, QuadraticMap.restrict_apply, rangeRestrict,
      codRestrict_apply, Q', Q, f, BilinMap.toQuadraticMap_apply, neg_apply,
      form_powMul_powMul ℓ deg hq]
  have hp := QuadraticForm.sigPos_eq_add_of_isCompl (K := K) (M := A (q + 1)) Q' hc ho
  have hn := QuadraticForm.sigNeg_eq_add_of_isCompl (K := K) (M := A (q + 1)) Q' hc ho
  have hp' := QuadraticForm.sigPos_comp_of_surjective (K := K) (M := A q) (N := range f)
    (Q'.restrict (range f)) f.surjective_rangeRestrict
  have hn' := QuadraticForm.sigNeg_comp_of_surjective (K := K) (M := A q) (N := range f)
    (Q'.restrict (range f)) f.surjective_rangeRestrict
  rw [hp, hn, ← hp', ← hn', he, sigPos_neg, sigNeg_neg]
  dsimp only [Q, Q']
  omega

/-- Over a linearly ordered field with commutative multiplication, suppose degree `q + 1`
is finite-dimensional and at most the middle degree. Under hard Lefschetz in degree `q`,
primitive positivity in degree `q + 1` is equivalent to the signature recurrence.
Positivity in degree `q` is unnecessary. -/
theorem posDef_restrict_primitive_succ_iff [FiniteDimensional K (A (q + 1))]
    (hq : 2 * (q + 1) ≤ r)
    (hl : Bijective (powMul ℓ q (r - q) (by omega))) :
    ((form ℓ deg r (q + 1)).toQuadraticMap.restrict (primitive ℓ r (q + 1))).PosDef ↔
      (sigPos (form ℓ deg r (q + 1)).toQuadraticMap : ℤ) -
        sigNeg (form ℓ deg r (q + 1)).toQuadraticMap =
      (finrank K (A (q + 1)) : ℤ) - finrank K (A q) -
        ((sigPos (form ℓ deg r q).toQuadraticMap : ℤ) -
          sigNeg (form ℓ deg r q).toQuadraticMap) := by
  have hd := finrank_primitive_succ_add_finrank hq hl
  rw [QuadraticForm.posDef_iff_sigPos_sub_sigNeg_eq_finrank (K := K) (M := primitive ℓ r (q + 1)),
    sigPos_sub_sigNeg_restrict_primitive_succ hq hl]
  omega

/-- **Signature criterion for the Hodge–Riemann relations.** Suppose multiplication is
commutative, the pairings in complementary degrees are perfect and every degree-zero
vector is primitive. Over a linearly ordered field, primitive positivity in all degrees
up to the middle is equivalent to nondegeneracy together with the alternating signature
formula in those degrees. -/
theorem posDef_restrict_primitive_iff_nondegenerate_and_signature
    (ht : primitive ℓ r 0 = ⊤)
    (hpd : ∀ q, 2 * q ≤ r →
      (((LinearMap.mul K R).compr₂ deg).domRestrict₁₂ (A (r - q)) (A q)).IsPerfPair) :
    (∀ q, 2 * q ≤ r →
      ((form ℓ deg r q).toQuadraticMap.restrict (primitive ℓ r q)).PosDef) ↔
    ∀ q, 2 * q ≤ r → (form ℓ deg r q).Nondegenerate ∧
      (sigPos (form ℓ deg r q).toQuadraticMap : ℤ) -
        sigNeg (form ℓ deg r q).toQuadraticMap = expectedSignature A q := by
  have hzero :
      ((form ℓ deg r 0).toQuadraticMap.restrict (primitive ℓ r 0)).PosDef ↔
      (sigPos (form ℓ deg r 0).toQuadraticMap : ℤ) -
        sigNeg (form ℓ deg r 0).toQuadraticMap = expectedSignature A 0 := by
    have := (hpd 0 (by simp)).finiteDimensional_right
    rw [ht, QuadraticMap.posDef_restrict_top, expectedSignature_zero,
      QuadraticForm.posDef_iff_sigPos_sub_sigNeg_eq_finrank]
  constructor
  · intro hr q hq
    have hl (p : ℕ) (hp : 2 * p ≤ r) :=
      powMul_bijective_of_anisotropic hp (hpd p hp) (hr p hp).anisotropic
    refine ⟨(powMul_bijective_iff_nondegenerate hq (hpd q hq)).mp (hl q hq), ?_⟩
    induction q with
    | zero => exact hzero.mp (hr 0 hq)
    | succ q ih =>
      have := (hpd (q + 1) hq).finiteDimensional_right
      have hp : 2 * q ≤ r := by omega
      rw [expectedSignature_succ, ← ih hp]
      exact (posDef_restrict_primitive_succ_iff hq (hl q hp)).mp (hr _ hq)
  · intro hs q hq
    cases q with
    | zero => exact hzero.mpr (hs _ hq).2
    | succ q =>
      have := (hpd (q + 1) hq).finiteDimensional_right
      have hp : 2 * q ≤ r := by omega
      have hl := (powMul_bijective_iff_nondegenerate hp (hpd q hp)).mpr (hs q hp).1
      apply (posDef_restrict_primitive_succ_iff (deg := deg) hq hl).mpr
      rw [(hs _ hq).2, expectedSignature_succ, (hs _ hp).2]

end Signature

end TauCeti.Lefschetz
