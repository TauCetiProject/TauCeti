/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HopfAlgebra
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis
import TauCeti.Algebra.HopfAlgebra.Basic
import TauCeti.RingTheory.MvPolynomial.Expand

/-!
# The Adams operations on the symmetric functions

For `n ≠ 0`, the substitution `x_i ↦ x_iⁿ` of `MvPolynomial.expand n` sends a symmetric polynomial
of degree `k` to a symmetric polynomial of degree `n k`, and commutes with setting the last
variable to zero because `0ⁿ = 0`. Applied to the members of a compatible family it therefore
gives a map from the symmetric functions of degree `k` to those of degree `n k`, and over all
degrees an algebra endomorphism `ψ_n` of the ring `Λ_R` of symmetric functions, the **Adams
operation**. It is the operation `f ↦ f(x₀ⁿ, x₁ⁿ, …)` computed in every finite alphabet.

The Adams operations form a monoid under composition, `ψ_1 = id` and `ψ_n ∘ ψ_m = ψ_(nm)`, they
send the power sum `p_m` to `p_(nm)`, and they commute with changing the coefficients. Since
`x_i ↦ x_iⁿ` respects the splitting of an alphabet into two, `ψ_n` is a morphism of bialgebras, and
hence commutes with the antipode.
Over `ℤ`, Frobenius modulo a prime `p` gives the congruence `ψ_p f ≡ f^p` modulo `p Λ`, and the
involution `ω` commutes with `ψ_n` up to the sign `(-1)^((n - 1) k)` on the symmetric functions of
degree `k`.

## Main definitions

* `TauCeti.stableSymmetricAdams R n k`: the Adams operation `ψ_n` from the symmetric functions of
  degree `k` to those of degree `n * k`.
* `TauCeti.SymmetricFunction.adams R n`: the Adams operation `ψ_n`, an algebra endomorphism of
  `Λ_R`.
* `TauCeti.SymmetricFunction.adamsBialgHom R n`: `ψ_n` as a morphism of bialgebras.

## Main results

* `TauCeti.SymmetricFunction.specialization_adams`: in `d` variables, `ψ_n` is `expand n`.
* `TauCeti.SymmetricFunction.adams_of`: `ψ_n` multiplies the degree by `n`.
* `TauCeti.SymmetricFunction.adams_one`, `TauCeti.SymmetricFunction.adams_adams`: `ψ_1 = id` and
  `ψ_n ∘ ψ_m = ψ_(nm)`.
* `TauCeti.SymmetricFunction.adams_of_stablePsum`: `ψ_n(p_m) = p_(nm)`.
* `TauCeti.SymmetricFunction.map_adams`: `ψ_n` commutes with changing the coefficients.
* `TauCeti.SymmetricFunction.comul_adams`, `TauCeti.SymmetricFunction.counit_adams`,
  `TauCeti.SymmetricFunction.antipode_adams`: `ψ_n` commutes with the comultiplication, the counit
  and the antipode, so it is a morphism of Hopf algebras.
* `TauCeti.SymmetricFunction.natCast_dvd_adams_sub_pow`: over `ℤ`, `ψ_p f - f^p` lies in `p Λ`
  for a prime `p`.
* `TauCeti.SymmetricFunction.omega_adams_of`: `ω(ψ_n f) = (-1)^((n - 1) k) ψ_n(ω f)` for `f` of
  degree `k`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8: the plethysm `p_n ∘ f`, which is `f(x₀ⁿ, x₁ⁿ, …)`, and the involution `ω` on it.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, Exercises 2.9.9
  and 2.9.10: the Frobenius endomorphisms `f ↦ f(x₀ⁿ, x₁ⁿ, …)` of `Λ`, their composition, their
  values on the power sums, their compatibility with the Hopf structure, and the congruence
  `ψ_p f ≡ f^p` modulo `p`.
-/

public section

namespace TauCeti

open _root_.MvPolynomial DirectSum

section CommSemiring

variable {R : Type*} [CommSemiring R]

variable (n : ℕ) [NeZero n] {k : ℕ}

/-- **Setting the last variable to zero commutes with `MvPolynomial.expand n`** for `n ≠ 0`, since
`0 ^ n = 0`.

Not a `simp` lemma, for the reason recorded at `TauCeti.aeval_snoc_zero_stableSymmetricProj`. -/
theorem aeval_snoc_zero_expand {d : ℕ} (p : MvPolynomial (Fin (d + 1)) R) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (expand n p) =
      expand n (aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) p) := by
  rw [aeval_expand, expand_aeval]
  congr 2
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [NeZero.ne n]

variable (R) in
/-- The compatible family of the expansions `x_i ↦ x_iⁿ` of the members of a compatible family. -/
private noncomputable def stableSymmetricAdamsAux (x : stableSymmetricSubmodule R k) :
    stableSymmetricSubmodule R (n * k) :=
  ⟨fun d => ⟨expand n (stableSymmetricProj R k d x : MvPolynomial (Fin d) R),
      expand_mem_symmetricHomogeneousSubmodule n (Subtype.prop _)⟩,
    mem_stableSymmetricSubmodule.mpr fun d => by
      rw [aeval_snoc_zero_expand, aeval_snoc_zero_stableSymmetricProj]⟩

private theorem coe_stableSymmetricProj_stableSymmetricAdamsAux (d : ℕ)
    (x : stableSymmetricSubmodule R k) :
    (stableSymmetricProj R (n * k) d (stableSymmetricAdamsAux R n x) : MvPolynomial (Fin d) R) =
      expand n (stableSymmetricProj R k d x : MvPolynomial (Fin d) R) := by
  rw [stableSymmetricAdamsAux, stableSymmetricProj_mk]

variable (R k) in
/-- **The Adams operation `ψ_n` on the symmetric functions of degree `k`**, for `n ≠ 0`: the linear
map to the symmetric functions of degree `n * k` applying the substitution `x_i ↦ x_iⁿ` of
`MvPolynomial.expand n` to the member of a compatible family in each finite alphabet. -/
noncomputable def stableSymmetricAdams :
    stableSymmetricSubmodule R k →ₗ[R] stableSymmetricSubmodule R (n * k) where
  toFun := stableSymmetricAdamsAux R n
  map_add' x y := stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [coe_stableSymmetricProj_stableSymmetricAdamsAux]
  map_smul' r x := stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [coe_stableSymmetricProj_stableSymmetricAdamsAux]

/-- **The Adams operation is computed in each finite alphabet** by `MvPolynomial.expand n`. -/
@[simp]
theorem coe_stableSymmetricProj_stableSymmetricAdams (d : ℕ) (x : stableSymmetricSubmodule R k) :
    (stableSymmetricProj R (n * k) d (stableSymmetricAdams R n k x) : MvPolynomial (Fin d) R) =
      expand n (stableSymmetricProj R k d x : MvPolynomial (Fin d) R) :=
  coe_stableSymmetricProj_stableSymmetricAdamsAux n d x

/-- **`ψ_n(p_m) = p_(nm)`** on the symmetric functions of degree `m`. -/
@[simp]
theorem stableSymmetricAdams_stablePsum {m : ℕ} (hm : m ≠ 0) :
    stableSymmetricAdams R n m (stablePsum R hm) = stablePsum R (mul_ne_zero (NeZero.ne n) hm) :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [psum, map_sum, ← pow_mul]

/-- **The Adams operation commutes with changing the coefficients.** -/
@[simp]
theorem stableSymmetricMap_stableSymmetricAdams {S : Type*} [CommSemiring S] (f : R →+* S)
    (x : stableSymmetricSubmodule R k) :
    stableSymmetricMap f (n * k) (stableSymmetricAdams R n k x) =
      stableSymmetricAdams S n k (stableSymmetricMap f k x) :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

namespace SymmetricFunction

variable (R) in
/-- The linear map underlying the Adams operation on `Λ_R`, the direct sum of the degreewise
Adams operations. -/
private noncomputable def adamsLinearMap : SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  toModule R ℕ _ fun k =>
    (lof R ℕ (fun k => stableSymmetricSubmodule R k) (n * k)).comp (stableSymmetricAdams R n k)

private theorem adamsLinearMap_of (x : stableSymmetricSubmodule R k) :
    adamsLinearMap R n (of _ k x) = of _ (n * k) (stableSymmetricAdams R n k x) := by
  rw [← lof_eq_of R, adamsLinearMap, toModule_lof, LinearMap.comp_apply, lof_eq_of]

private theorem specialization_adamsLinearMap (d : ℕ) (x : SymmetricFunction R) :
    specialization R d (adamsLinearMap R n x) = expand n (specialization R d x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k x => simp [adamsLinearMap_of, specialization_of]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable (R) in
/-- **The Adams operation `ψ_n`** on the symmetric functions, for `n ≠ 0`: the algebra
endomorphism of `Λ_R` acting in every finite alphabet by the substitution `x_i ↦ x_iⁿ`, so that
`ψ_n f = f(x₀ⁿ, x₁ⁿ, …)`. It sends the symmetric functions of degree `k` to those of degree `n * k`
by `TauCeti.stableSymmetricAdams`. -/
noncomputable def adams : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  AlgHom.ofLinearMap (adamsLinearMap R n)
    (ext_specialization fun d => by simp [specialization_adamsLinearMap])
    fun x y => ext_specialization fun d => by simp [specialization_adamsLinearMap]

/-- **The Adams operation is computed in each finite alphabet**: in `d` variables, `ψ_n` is the
substitution `x_i ↦ x_iⁿ`. -/
@[simp]
theorem specialization_adams (d : ℕ) (x : SymmetricFunction R) :
    specialization R d (adams R n x) = expand n (specialization R d x) :=
  specialization_adamsLinearMap n d x

/-- **The Adams operation `ψ_n` multiplies the degree by `n`**: on the symmetric functions of degree
`k` it is `TauCeti.stableSymmetricAdams`, with values of degree `n * k`. -/
@[simp]
theorem adams_of (x : stableSymmetricSubmodule R k) :
    adams R n (of _ k x) = of _ (n * k) (stableSymmetricAdams R n k x) :=
  adamsLinearMap_of n x

variable (R) in
/-- **`ψ_1` is the identity.** -/
@[simp]
theorem adams_one : adams R 1 = AlgHom.id R (SymmetricFunction R) :=
  AlgHom.ext fun x => ext_specialization fun d => by simp

/-- **`ψ_n ∘ ψ_m = ψ_(nm)`.** -/
@[simp]
theorem adams_adams (m : ℕ) [NeZero m] (x : SymmetricFunction R) :
    adams R n (adams R m x) = adams R (n * m) x :=
  ext_specialization fun d => by simp [expand_mul]

/-- **`ψ_n ∘ ψ_m = ψ_(nm)`**, as algebra homomorphisms. -/
theorem adams_comp_adams (m : ℕ) [NeZero m] : (adams R n).comp (adams R m) = adams R (n * m) :=
  AlgHom.ext (adams_adams n m)

/-- **`ψ_n(p_m) = p_(nm)`** for `m ≠ 0`. -/
theorem adams_of_stablePsum {m : ℕ} (hm : m ≠ 0) :
    adams R n (of _ m (stablePsum R hm)) =
      of _ (n * m) (stablePsum R (mul_ne_zero (NeZero.ne n) hm)) := by
  rw [adams_of, stableSymmetricAdams_stablePsum]

/-- **The Adams operation commutes with changing the coefficients.** -/
@[simp]
theorem map_adams {S : Type*} [CommSemiring S] (f : R →+* S) (x : SymmetricFunction R) :
    map f (adams R n x) = adams S n (map f x) :=
  ext_specialization fun d => by simp

end SymmetricFunction

end CommSemiring

namespace SymmetricFunction

section Bialgebra

variable (R : Type*) [CommRing R] (n : ℕ) [NeZero n]

/-- **The Adams operation commutes with the comultiplication**:
`Δ(ψ_n f) = (ψ_n ⊗ ψ_n)(Δ f)`. -/
theorem comul_adams (x : SymmetricFunction R) :
    Coalgebra.comul (R := R) (adams R n x) =
      Algebra.TensorProduct.map (adams R n) (adams R n) (Coalgebra.comul (R := R) x) := by
  have h (d e : ℕ) : (splitSpecialization R d e).comp
      (Algebra.TensorProduct.map (adams R n) (adams R n)) =
        (expand n).comp (splitSpecialization R d e) :=
    Algebra.TensorProduct.ext' fun x y => by simp
  refine ext_splitSpecialization R fun d => ?_
  rw [← AlgHom.comp_apply, h, AlgHom.comp_apply, splitSpecialization_comul,
    splitSpecialization_comul, specialization_adams, rename_expand]

/-- **The Adams operation commutes with the counit.** -/
@[simp]
theorem counit_adams (x : SymmetricFunction R) :
    Coalgebra.counit (R := R) (adams R n x) = Coalgebra.counit (R := R) x := by
  refine C_injective (Fin 0) R ?_
  rw [C_counit, C_counit, specialization_adams, eq_C_of_isEmpty (specialization R 0 x), expand_C]

/-- **The Adams operation `ψ_n` as a morphism of bialgebras.** -/
noncomputable def adamsBialgHom : SymmetricFunction R →ₐc[R] SymmetricFunction R :=
  BialgHom.ofAlgHom (adams R n) (AlgHom.ext fun x => counit_adams R n x)
    (AlgHom.ext fun x => (comul_adams R n x).symm)

/-- The bialgebra morphism `TauCeti.SymmetricFunction.adamsBialgHom` is the Adams operation. -/
@[simp]
theorem adamsBialgHom_apply (x : SymmetricFunction R) : adamsBialgHom R n x = adams R n x :=
  (rfl)

/-- **The Adams operation commutes with the antipode**: `S(ψ_n f) = ψ_n(S f)`, so `ψ_n` is a
morphism of Hopf algebras. -/
@[simp]
theorem antipode_adams (x : SymmetricFunction R) :
    HopfAlgebra.antipode R (adams R n x) = adams R n (HopfAlgebra.antipode R x) := by
  rw [← adamsBialgHom_apply, ← adamsBialgHom_apply, BialgHomClass.map_antipode]

end Bialgebra

section Frobenius

/-- **The Adams operation lifts Frobenius**: over `ℤ`, `ψ_p f - f^p` lies in `p Λ` for every prime
`p` and every symmetric function `f`. -/
theorem natCast_dvd_adams_sub_pow (p : ℕ) [Fact p.Prime] (x : SymmetricFunction ℤ) :
    (p : SymmetricFunction ℤ) ∣ adams ℤ p x - x ^ p := by
  set y := adams ℤ p x - x ^ p
  -- every monomial coordinate of `y` is a coefficient of `expand p f - f ^ p` in some alphabet
  have h (μ : Σ k : ℕ, k.Partition) : (p : ℤ) ∣ (monomialBasis ℤ).repr y μ := by
    obtain ⟨g, hg⟩ := MvPolynomial.natCast_dvd_expand_sub_pow p
      (specialization ℤ μ.2.parts.card x)
    rw [monomialBasis_repr_eq_coeff_specialization y μ le_rfl, map_sub, map_pow,
      specialization_adams, hg, ← C_eq_natCast, coeff_C_mul]
    exact dvd_mul_right _ _
  choose c hc using h
  refine ⟨∑ μ ∈ ((monomialBasis ℤ).repr y).support, c μ • monomialBasis ℤ μ, ?_⟩
  conv_lhs => rw [← (monomialBasis ℤ).linearCombination_repr y]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hc, mul_smul, natCast_zsmul, nsmul_eq_mul]

end Frobenius

section Omega

variable {R : Type*} [CommRing R] (n : ℕ) {k : ℕ}

variable (R) in
/-- The sign `(-1)^((n - 1) k)` on the symmetric functions of degree `k`, the discrepancy between
`ω ∘ ψ_n` and `ψ_n ∘ ω`. -/
private noncomputable def adamsSign : SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  toModule R ℕ _ fun k =>
    ((-1 : R) ^ ((n - 1) * k)) • lof R ℕ (fun k => stableSymmetricSubmodule R k) k

private theorem adamsSign_of (x : stableSymmetricSubmodule R k) :
    adamsSign R n (of _ k x) = (-1 : R) ^ ((n - 1) * k) • of _ k x := by
  rw [adamsSign, ← lof_eq_of R, toModule_lof, LinearMap.smul_apply]

private theorem map_adamsSign {S : Type*} [CommRing S] (f : R →+* S) (x : SymmetricFunction R) :
    map f (adamsSign R n x) = adamsSign S n (map f x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k x => simp [adamsSign_of]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable [NeZero n]

/-- The sign relation between `ω ∘ ψ_n` and `ψ_n ∘ ω` is multiplicative in the degrees. -/
private theorem omega_adams_mul {f g : SymmetricFunction R} {k l : ℕ}
    (hf : omega R (adams R n f) = (-1) ^ ((n - 1) * k) * adams R n (omega R f))
    (hg : omega R (adams R n g) = (-1) ^ ((n - 1) * l) * adams R n (omega R g)) :
    omega R (adams R n (f * g)) = (-1) ^ ((n - 1) * (k + l)) * adams R n (omega R (f * g)) := by
  rw [map_mul, map_mul, hf, hg, map_mul, map_mul, mul_add, pow_add]
  ring

/-- `ω(ψ_n p_m) = (-1)^((n - 1) m) ψ_n(ω p_m)`, from `ω(p_j) = (-1)^(j + 1) p_j`. -/
private theorem omega_adams_of_stablePsum {m : ℕ} (hm : m ≠ 0) :
    omega R (adams R n (of _ m (stablePsum R hm))) =
      (-1) ^ ((n - 1) * m) * adams R n (omega R (of _ m (stablePsum R hm))) := by
  rw [adams_of_stablePsum, omega_of_stablePsum, omega_of_stablePsum, map_mul,
    adams_of_stablePsum, map_pow, map_neg, map_one, ← mul_assoc, ← pow_add]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  congr 2
  rw [Nat.add_sub_cancel]
  ring

/-- `ω(ψ_n p_μ) = (-1)^((n - 1) m) ψ_n(ω p_μ)` for a partition `μ` of `m`. -/
private theorem omega_adams_of_stablePsumPart {m : ℕ} (μ : m.Partition) :
    omega R (adams R n (of _ m (stablePsumPart R μ))) =
      (-1) ^ ((n - 1) * m) * adams R n (omega R (of _ m (stablePsumPart R μ))) := by
  have key (s : Multiset ℕ) (hs : ∀ i ∈ s, 0 < i) :
      omega R (adams R n (s.pmap (fun i hi => of _ i
          (stablePsum R (Nat.pos_iff_ne_zero.mp hi))) hs).prod) =
        (-1) ^ ((n - 1) * s.sum) * adams R n (omega R (s.pmap (fun i hi => of _ i
          (stablePsum R (Nat.pos_iff_ne_zero.mp hi))) hs).prod) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.pmap_cons, Multiset.prod_cons, Multiset.sum_cons]
      exact omega_adams_mul n (omega_adams_of_stablePsum n _)
        (ih fun i hi => hs i (Multiset.mem_cons_of_mem hi))
  have h := key μ.parts fun _ hi => μ.parts_pos hi
  rwa [μ.parts_sum, ← of_stablePsumPart] at h

/-- To compare `ω ∘ ψ_n` with `ψ_n ∘ ω` twisted by the degree sign, it suffices to compare them on
a basis. -/
private theorem omega_adams_eq_of_basis {ι : Type*} (b : Module.Basis ι R (SymmetricFunction R))
    (h : ∀ i, omega R (adams R n (b i)) = adams R n (omega R (adamsSign R n (b i))))
    (x : SymmetricFunction R) :
    omega R (adams R n x) = adams R n (omega R (adamsSign R n x)) := by
  have hb : (omega R).toLinearMap ∘ₗ (adams R n).toLinearMap =
      (adams R n).toLinearMap ∘ₗ (omega R).toLinearMap ∘ₗ adamsSign R n :=
    b.ext fun i => h i
  exact LinearMap.congr_fun hb x

/-- Over `ℚ`, `ω ∘ ψ_n` is `ψ_n ∘ ω` after the degree sign, checked on the power-sum basis. -/
private theorem omega_adams_eq_rat (x : SymmetricFunction ℚ) :
    omega ℚ (adams ℚ n x) = adams ℚ n (omega ℚ (adamsSign ℚ n x)) :=
  omega_adams_eq_of_basis n (psumPartBasis ℚ) (fun μ => by
    simp only [psumPartBasis_apply, adamsSign_of, Algebra.smul_def, map_mul, map_pow, map_neg,
      map_one]
    exact omega_adams_of_stablePsumPart n μ.2) x

/-- Over `ℤ`, `ω ∘ ψ_n` is `ψ_n ∘ ω` after the degree sign, since changing the coefficients to `ℚ`
is injective. -/
private theorem omega_adams_eq_int (x : SymmetricFunction ℤ) :
    omega ℤ (adams ℤ n x) = adams ℤ n (omega ℤ (adamsSign ℤ n x)) := by
  refine map_injective (Int.castRingHom ℚ) (RingHom.injective_int _) ?_
  simp only [map_omega, map_adams, map_adamsSign]
  exact omega_adams_eq_rat n _

/-- `ω ∘ ψ_n` is `ψ_n ∘ ω` after the degree sign, checked on the Schur basis, which comes from
`ℤ`. -/
private theorem omega_adams_eq_aux (x : SymmetricFunction R) :
    omega R (adams R n x) = adams R n (omega R (adamsSign R n x)) :=
  omega_adams_eq_of_basis n (schurBasis R) (fun μ => by
    have hμ : schurBasis R μ = map (Int.castRingHom R) (schurBasis ℤ μ) := by
      simp [schurBasis_apply]
    rw [hμ, ← map_adams, ← map_omega, omega_adams_eq_int, ← map_adamsSign, ← map_omega,
      map_adams]) x

/-- **`ω` commutes with the Adams operation `ψ_n` up to a sign**:
`ω(ψ_n f) = (-1)^((n - 1) k) ψ_n(ω f)` for `f` of degree `k`. -/
theorem omega_adams_of (x : stableSymmetricSubmodule R k) :
    omega R (adams R n (of _ k x)) = (-1) ^ ((n - 1) * k) * adams R n (omega R (of _ k x)) := by
  simp only [omega_adams_eq_aux, adamsSign_of, Algebra.smul_def, map_mul, map_pow, map_neg,
    map_one]

end Omega

end SymmetricFunction

end TauCeti
