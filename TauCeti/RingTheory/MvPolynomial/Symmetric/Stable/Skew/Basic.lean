/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.SelfDual

/-!
# The adjoint of multiplication on the symmetric functions

For a symmetric function `f` the **skewing operator** `f^⊥` on the ring `Λ_R` of symmetric
functions is `f^⊥ g = (⟨f, ·⟩ ⊗ id)(Δ g)`, with `Δ` the comultiplication and `⟨·, ·⟩` the Hall
inner product. Since `Δ` is adjoint to the multiplication
(`TauCeti.SymmetricFunction.hallInner_mul`), `f^⊥` is the adjoint of multiplication by `f`:
`⟨f^⊥ g, h⟩ = ⟨g, f h⟩`, and this property determines it, the Hall inner product being
nondegenerate.

Every property of `f ↦ f^⊥` below is read off this adjointness. It is an algebra homomorphism
from `Λ_R` to the endomorphisms of `Λ_R` (`TauCeti.SymmetricFunction.skew`), whose image commutes
since `Λ_R` is commutative. It lowers degrees by `n` for `f` of degree `n`. It satisfies the
Leibniz rule `f^⊥(g h) = ∑ (f₁^⊥ g)(f₂^⊥ h)` for `Δ f = ∑ f₁ ⊗ f₂`, because `Δ` is
multiplicative. For a primitive `f`, such as a power sum `p_n` with `n ≥ 1`, this makes `f^⊥` a
derivation. For primitive `f` and `p`, moreover, `f^⊥ p = ⟨f, p⟩`, so the commutator of `f^⊥`
with multiplication by `p` is multiplication by the scalar `⟨f, p⟩`. Since the involution `ω` is
a ring automorphism and an isometry, it conjugates `f^⊥` into `(ω f)^⊥`.

## Main definitions

* `TauCeti.SymmetricFunction.skew R`: the algebra homomorphism `f ↦ f^⊥` from `Λ_R` to
  `Module.End R Λ_R`.

## Main results

* `TauCeti.SymmetricFunction.skew_apply`: `f^⊥ g = (⟨f, ·⟩ ⊗ id)(Δ g)`.
* `TauCeti.SymmetricFunction.hallInner_skew`: `⟨f^⊥ g, h⟩ = ⟨g, f h⟩`.
* `TauCeti.SymmetricFunction.eq_skew_iff`: an endomorphism `φ` is `f^⊥` exactly when
  `⟨φ g, h⟩ = ⟨g, f h⟩` for all `g` and `h`.
* `TauCeti.SymmetricFunction.commute_skew`: the operators `f^⊥` commute with each other.
* `TauCeti.SymmetricFunction.skew_of_of_apply_eq_zero`: for `f` of degree `n` and `g` of degree
  `m`, `f^⊥ g` has no component in degrees other than `m - n`.
* `TauCeti.SymmetricFunction.skew_of_of_eq_zero_of_lt`: `f^⊥ g = 0` when `g` has smaller degree
  than `f`.
* `TauCeti.SymmetricFunction.exists_forall_skew_of_eq_zero`: `f^⊥ g = 0` for every `f` of large
  enough degree.
* `TauCeti.SymmetricFunction.skew_of_apply_of_eq_sum`: for `f` of degree `r` and `g` of degree
  `n + r`, `f^⊥ g = ∑_ν ⟨g, f s_ν⟩ s_ν` over the partitions `ν` of `n`.
* `TauCeti.SymmetricFunction.skew_apply_mul`: the Leibniz rule `f^⊥(g h) = ∑ (f₁^⊥ g)(f₂^⊥ h)`.
* `TauCeti.SymmetricFunction.skew_apply_mul_of_isPrimitiveElem`,
  `TauCeti.SymmetricFunction.skew_of_stablePsum_apply_mul`: skewing by a primitive element, such as
  a positive power sum `p_n`, is a derivation.
* `TauCeti.SymmetricFunction.skew_apply_of_isPrimitiveElem`: `f^⊥ p = ε(f) p + ⟨f, p⟩` for a
  primitive `p`.
* `TauCeti.SymmetricFunction.skew_comp_mulLeft_sub_mulLeft_comp_skew`: for primitive `f` and `p`,
  `f^⊥ ∘ p - p ∘ f^⊥` is multiplication by `⟨f, p⟩`.
* `TauCeti.SymmetricFunction.omega_skew_apply`: `ω (f^⊥ g) = (ω f)^⊥ (ω g)`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Example 3: the adjoint `f^⊥` of multiplication by `f`.
* D. Grinberg, V. Reiner, *Hopf algebras in combinatorics*, Definition 2.8.1: skewing operators.
-/

public section

open DirectSum TensorProduct

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R]

/-- The endomorphism `g ↦ (⟨f, ·⟩ ⊗ id)(Δ g)`, before it is bundled in `f`. -/
private noncomputable def skewAux (f : SymmetricFunction R) : Module.End R (SymmetricFunction R) :=
  (TensorProduct.lid R _).toLinearMap ∘ₗ (hallInner R f).rTensor _ ∘ₗ Coalgebra.comul

private theorem hallInner_skewAux (f g h : SymmetricFunction R) :
    hallInner R (skewAux f g) h = hallInner R g (f * h) := by
  rw [hallInner_comm g, hallInner_mul, skewAux, LinearMap.comp_apply, LinearMap.comp_apply]
  induction Coalgebra.comul (R := R) g using TensorProduct.inductionOn with
  | tmul u v =>
    simp [LinearMap.BilinForm.tensorDistrib_tmul, hallInner_comm v h, mul_comm]
  | add t t' ht ht' => rw [map_add, map_add, map_add, LinearMap.add_apply, ht, ht', map_add]

/-- Two endomorphisms of `Λ_R` with the same Hall inner products are equal. -/
private theorem ext_hallInner {φ ψ : Module.End R (SymmetricFunction R)}
    (h : ∀ g k, hallInner R (φ g) k = hallInner R (ψ g) k) : φ = ψ :=
  LinearMap.ext fun g => hallInner_injective (LinearMap.ext (h g))

variable (R) in
/-- **The skewing operators**: the algebra homomorphism sending a symmetric function `f` to the
adjoint `f^⊥` of multiplication by `f`, given by `f^⊥ g = (⟨f, ·⟩ ⊗ id)(Δ g)`
(`TauCeti.SymmetricFunction.skew_apply`) and characterized by `⟨f^⊥ g, h⟩ = ⟨g, f h⟩`
(`TauCeti.SymmetricFunction.hallInner_skew`). -/
noncomputable def skew : SymmetricFunction R →ₐ[R] Module.End R (SymmetricFunction R) where
  toFun := skewAux
  map_one' := ext_hallInner fun g k => by simp [hallInner_skewAux]
  map_mul' f f' := ext_hallInner fun g k => by
    simp only [hallInner_skewAux, mul_apply_eq_comp]
    ring_nf
  map_zero' := ext_hallInner fun g k => by simp [hallInner_skewAux]
  map_add' f f' := ext_hallInner fun g k => by simp [hallInner_skewAux, add_mul]
  commutes' r := ext_hallInner fun g k => by
    simp [hallInner_skewAux, Algebra.algebraMap_eq_smul_one]

/-- **The skewing operator of `f` is `g ↦ (⟨f, ·⟩ ⊗ id)(Δ g)`.** -/
theorem skew_apply (f g : SymmetricFunction R) :
    skew R f g = TensorProduct.lid R _ ((hallInner R f).rTensor _ (Coalgebra.comul g)) :=
  (rfl)

/-- **The skewing operator of `f` is the adjoint of multiplication by `f`**:
`⟨f^⊥ g, h⟩ = ⟨g, f h⟩`. -/
@[simp]
theorem hallInner_skew (f g h : SymmetricFunction R) :
    hallInner R (skew R f g) h = hallInner R g (f * h) :=
  hallInner_skewAux f g h

/-- **Adjointness determines the skewing operator**: an endomorphism `φ` of `Λ_R` is `f^⊥` exactly
when `⟨φ g, h⟩ = ⟨g, f h⟩` for all `g` and `h`. -/
theorem eq_skew_iff {f : SymmetricFunction R} {φ : Module.End R (SymmetricFunction R)} :
    φ = skew R f ↔ ∀ g h, hallInner R (φ g) h = hallInner R g (f * h) := by
  refine ⟨fun hφ g h => hφ ▸ hallInner_skew f g h, fun hφ => ext_hallInner fun g k => ?_⟩
  rw [hφ, hallInner_skew]

/-- **The skewing operators commute with each other.** -/
theorem commute_skew (f g : SymmetricFunction R) : Commute (skew R f) (skew R g) :=
  (Commute.all f g).map (skew R)

/-- **Skewing by a function of degree `n` lowers degrees by `n`**: for `f` of degree `n` and `g` of
degree `m`, the component of `f^⊥ g` in degree `k` vanishes unless `k + n = m`. In particular
`f^⊥ g = 0` when `m < n`. -/
theorem skew_of_of_apply_eq_zero {n m k : ℕ} (f : stableSymmetricSubmodule R n)
    (g : stableSymmetricSubmodule R m) (h : k + n ≠ m) :
    skew R (of _ n f) (of _ m g) k = 0 := by
  refine (stableSchurBasis R k).ext_elem fun μ => ?_
  rw [map_zero, Finsupp.zero_apply, ← hallInner_of_stableSchur_right, hallInner_skew, of_mul_of,
    hallInner_of_of_of_ne (by omega)]

/-- **Skewing by a function of larger degree vanishes**: for `f` of degree `n` and `g` of degree
`m < n`, `f^⊥ g = 0`. -/
theorem skew_of_of_eq_zero_of_lt {n m : ℕ} (h : m < n) (f : stableSymmetricSubmodule R n)
    (g : stableSymmetricSubmodule R m) : skew R (of _ n f) (of _ m g) = 0 :=
  DFinsupp.ext fun k => skew_of_of_apply_eq_zero f g (by omega)

/-- **Skewing by functions of large degree vanishes**: every symmetric function `g` has an `N`,
one past its largest degree, such that `f^⊥ g = 0` for every `f` of degree `n ≥ N`. -/
theorem exists_forall_skew_of_eq_zero (g : SymmetricFunction R) :
    ∃ N, ∀ n, N ≤ n → ∀ f : stableSymmetricSubmodule R n, skew R (of _ n f) g = 0 := by
  induction g using DirectSum.induction_on with
  | zero => exact ⟨0, fun n _ f => map_zero _⟩
  | of m g => exact ⟨m + 1, fun n hn f => skew_of_of_eq_zero_of_lt (by omega) f g⟩
  | add g g' hg hg' =>
    obtain ⟨N, hN⟩ := hg
    obtain ⟨N', hN'⟩ := hg'
    exact ⟨max N N', fun n hn f => by
      rw [map_add, hN n (le_of_max_le_left hn), hN' n (le_of_max_le_right hn), add_zero]⟩

/-- **Skewing a homogeneous symmetric function, in Schur coordinates**: for `f` of degree `r` and
`g` of degree `m = n + r`, `f^⊥ g = ∑_ν ⟨g, f s_ν⟩ s_ν`, the sum running over the partitions `ν`
of `n`. -/
theorem skew_of_apply_of_eq_sum {n r m : ℕ} (f : stableSymmetricSubmodule R r)
    (g : stableSymmetricSubmodule R m) (h : n + r = m) :
    skew R (of _ r f) (of _ m g) =
      ∑ ν : n.Partition, hallInner R (of _ m g) (of _ r f * of _ n (stableSchur R ν)) •
        of _ n (stableSchur R ν) := by
  refine hallInner_injective ((schurBasis R).ext fun ⟨k, κ⟩ => ?_)
  simp only [schurBasis_apply, hallInner_skew, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  by_cases hk : n = k
  · subst hk
    simp [Finsupp.single_apply]
  · simp [of_mul_of, hallInner_of_of_of_ne hk, hallInner_of_of_of_ne (by omega : m ≠ r + k)]

/-- Pairing with `g ⊗ h` turns multiplication by `a ⊗ b` into skewing by `a` and `b`:
`⟨g ⊗ h, (a ⊗ b) t⟩ = ⟨a^⊥ g ⊗ b^⊥ h, t⟩`. -/
private theorem tmul_hallInner_tmul_mul (a b g h : SymmetricFunction R)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    (hallInner R).tmul (hallInner R) (g ⊗ₜ h) ((a ⊗ₜ b) * t) =
      (hallInner R).tmul (hallInner R) (skew R a g ⊗ₜ skew R b h) t := by
  induction t using TensorProduct.inductionOn with
  | tmul c d =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.BilinForm.tensorDistrib_tmul,
      LinearMap.BilinForm.tensorDistrib_tmul, hallInner_skew, hallInner_skew]
  | add t t' ht ht' => rw [mul_add, map_add, map_add, ht, ht']

/-- **The Leibniz rule for skewing operators**: `f^⊥(g h) = ∑ (f₁^⊥ g)(f₂^⊥ h)` for any
representation `Δ f = ∑ f₁ ⊗ f₂` of the coproduct of `f`. -/
theorem skew_apply_mul {ι : Type*} {f : SymmetricFunction R} (𝓡 : Coalgebra.Repr R f ι)
    (g h : SymmetricFunction R) :
    skew R f (g * h) = ∑ i ∈ 𝓡.index, skew R (𝓡.left i) g * skew R (𝓡.right i) h := by
  refine hallInner_injective (LinearMap.ext fun k => ?_)
  rw [hallInner_skew, hallInner_mul, Bialgebra.comul_mul, ← 𝓡.eq, Finset.sum_mul, map_sum,
    map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tmul_hallInner_tmul_mul, ← hallInner_mul]

/-- **Skewing by a primitive element is a derivation**: if `f` is primitive, that is
`ε(f) = 0` and `Δ f = 1 ⊗ f + f ⊗ 1`, then `f^⊥(g h) = (f^⊥ g) h + g (f^⊥ h)`. -/
theorem skew_apply_mul_of_isPrimitiveElem {f : SymmetricFunction R}
    (hf : Bialgebra.IsPrimitiveElem R f) (g h : SymmetricFunction R) :
    skew R f (g * h) = skew R f g * h + g * skew R f h := by
  let 𝓡 : Coalgebra.Repr R f (Fin 2) :=
    { index := Finset.univ
      left := ![1, f]
      right := ![f, 1]
      eq := by simp [Fin.sum_univ_two, hf.comul_eq_tmul_add_tmul] }
  rw [skew_apply_mul 𝓡, Fin.sum_univ_two, add_comm]
  simp [𝓡]

/-- **Skewing by a positive power sum is a derivation**: `p_n^⊥(g h) = (p_n^⊥ g) h + g (p_n^⊥ h)`
for `n ≠ 0`. -/
theorem skew_of_stablePsum_apply_mul {n : ℕ} (hn : n ≠ 0) (g h : SymmetricFunction R) :
    skew R (of _ n (stablePsum R hn)) (g * h) =
      skew R (of _ n (stablePsum R hn)) g * h + g * skew R (of _ n (stablePsum R hn)) h :=
  skew_apply_mul_of_isPrimitiveElem (isPrimitiveElem_of_stablePsum R hn) g h

/-- **Skewing a primitive element**: if `p` is primitive, then `f^⊥ p = ε(f) p + ⟨f, p⟩`, since
`⟨p, f k⟩ = ⟨f ⊗ k, 1 ⊗ p + p ⊗ 1⟩ = ε(f) ⟨k, p⟩ + ⟨f, p⟩ ε(k)`. -/
theorem skew_apply_of_isPrimitiveElem (f : SymmetricFunction R) {p : SymmetricFunction R}
    (hp : Bialgebra.IsPrimitiveElem R p) :
    skew R f p = Coalgebra.counit (R := R) f • p + hallInner R f p • 1 := by
  refine hallInner_injective (LinearMap.ext fun k => ?_)
  rw [hallInner_skew, hallInner_comm, hallInner_mul, hp.comul_eq_tmul_add_tmul]
  simp only [map_add, LinearMap.BilinForm.tensorDistrib_tmul, hallInner_one_left,
    hallInner_one_right, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hallInner_comm k p]
  ring

/-- **The commutator of skewing and multiplication by primitive elements**: for primitive `f` and
`p`, `f^⊥ ∘ p - p ∘ f^⊥` is multiplication by the scalar `⟨f, p⟩`, where `p` stands for
multiplication by `p`. -/
theorem skew_comp_mulLeft_sub_mulLeft_comp_skew {f p : SymmetricFunction R}
    (hf : Bialgebra.IsPrimitiveElem R f) (hp : Bialgebra.IsPrimitiveElem R p) :
    skew R f ∘ₗ LinearMap.mulLeft R p - LinearMap.mulLeft R p ∘ₗ skew R f =
      hallInner R f p • LinearMap.id := by
  ext g
  simp [skew_apply_mul_of_isPrimitiveElem hf, skew_apply_of_isPrimitiveElem f hp,
    hf.counit_eq_zero]

/-- **`ω` conjugates skewing operators**: `ω (f^⊥ g) = (ω f)^⊥ (ω g)` for all symmetric functions
`f` and `g`. -/
theorem omega_skew_apply (f g : SymmetricFunction R) :
    omega R (skew R f g) = skew R (omega R f) (omega R g) := by
  refine hallInner_injective (LinearMap.ext fun h => ?_)
  calc hallInner R (omega R (skew R f g)) h
      = hallInner R g (f * omega R h) := by
        rw [← hallInner_omega_omega, omega_omega, hallInner_skew]
    _ = hallInner R (skew R (omega R f) (omega R g)) h := by
        rw [hallInner_skew, ← hallInner_omega_omega, map_mul, omega_omega]

end TauCeti.SymmetricFunction
