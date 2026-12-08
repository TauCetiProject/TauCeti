/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.DividedPowerAlgebra.Init

/-!
# Divided-power derivations of the divided power algebra

Let `M` be a module over a commutative semiring `R` and let `P` be a module over the divided power
algebra `Γ_R(M) = DividedPowerAlgebra R M`. A derivation `D : Γ_R(M) → P` is compatible with the
divided powers when `D (γₙ₊₁(m)) = γₙ(m) • D (γ₁(m))` for all `n` and `m`, the rule obtained by
differentiating `mⁿ⁺¹ / (n + 1)!`. Such a derivation is determined by the linear map
`f = D ∘ γ₁ : M → P`, and this file shows that every linear map arises:

* `DividedPowerAlgebra.dpDerivation f` is the derivation with `γₙ₊₁(m) ↦ γₙ(m) • f m`, and
  `DividedPowerAlgebra.eq_dpDerivation_iff` characterizes it by these values;
* `DividedPowerAlgebra.derivation_ext`: any derivation out of `Γ_R(M)` is determined by its values
  on all the `γₙ(m)`;
* `DividedPowerAlgebra.dpDifferential R M : Γ_R(M) → Γ_R(M) ⊗[R] M`, with
  `γₙ₊₁(m) ↦ γₙ(m) ⊗ₜ m`, is the universal one: `LinearMap.liftBaseChange_compDer_dpDifferential`
  writes `dpDerivation f` as its composite with the `Γ_R(M)`-linear extension of `f`, and
  `LinearMap.compDer_dpDifferential_injective` says this extension is unique;
* `DividedPowerAlgebra.dpDerivation_map_mul`: if `f` kills the image of a linear map
  `g : K → M`, then `dpDerivation f` is linear over the image of `Γ_R(K)`.

Composing `dpDifferential` with the quotient map `L → L ⧸ R ∙ (1, …, 1)` for `L = R^σ` gives the
differential `d γᵣ(xᵢ) = γᵣ₋₁(xᵢ) dxᵢ` of Deligne's relative divided-power forms on a simplex,
from degree zero to degree one; by `LinearMap.compDer_dpDifferential` and
`dpDerivation_map_mul` it is linear over the divided powers of
the coordinate sum `t = ∑ xᵢ`.

The construction differentiates the polynomial presentation of `Γ_R(M)` with
`MvPolynomial.mkDerivation` and checks that the result respects the defining relations
`DividedPowerAlgebra.Rel`.

## References

* [P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), (5.1.6.1)–(5.1.6.3)]
* The ambient `DividedPowerAlgebra`, its presentation and generators `dp` are the Mathlib
  formalization by Antoine Chambert-Loir and María Inés de Frutos-Fernández.
-/

public section

noncomputable section

open TensorProduct

namespace DividedPowerAlgebra

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {P : Type*} [AddCommMonoid P] [Module (DividedPowerAlgebra R M) P] [Module R P]

/-- The values of the divided-power derivation on the generators `X (n, m)` of the polynomial
presentation: `0` on `X (0, m)` and `dp R n m • f m` on `X (n + 1, m)`. -/
private def dpDerivationGen (f : M →ₗ[R] P) : ℕ × M → P
  | (0, _) => 0
  | (n + 1, m) => dp R n m • f m

/-- The polynomial ring of the presentation acts on a `DividedPowerAlgebra R M`-module through
the quotient map. -/
private abbrev polyModule : Module (MvPolynomial (ℕ × M) R) P :=
  Module.compHom P (RingCon.mk' (ringCon R M))

/-- The derivation of the polynomial presentation with the values `dpDerivationGen f` on the
generators, as a linear map. -/
private def dpDerivationPoly (f : M →ₗ[R] P) : MvPolynomial (ℕ × M) R →ₗ[R] P :=
  letI := polyModule (R := R) (M := M) (P := P)
  MvPolynomial.mkDerivationₗ R (dpDerivationGen f)

private theorem dpDerivationPoly_X (f : M →ₗ[R] P) (n : ℕ) (m : M) :
    dpDerivationPoly f (MvPolynomial.X (n, m)) = dpDerivationGen f (n, m) :=
  letI := polyModule (R := R) (M := M) (P := P)
  MvPolynomial.mkDerivationₗ_X _ _

private theorem dpDerivationPoly_C (f : M →ₗ[R] P) (a : R) :
    dpDerivationPoly f (MvPolynomial.C a) = 0 :=
  letI := polyModule (R := R) (M := M) (P := P)
  MvPolynomial.mkDerivationₗ_C _ _

private theorem dpDerivationPoly_X_zero (f : M →ₗ[R] P) (m : M) :
    dpDerivationPoly f (MvPolynomial.X (0, m)) = 0 :=
  dpDerivationPoly_X f 0 m

private theorem dpDerivationPoly_X_succ (f : M →ₗ[R] P) (n : ℕ) (m : M) :
    dpDerivationPoly f (MvPolynomial.X (n + 1, m)) = dp R n m • f m :=
  dpDerivationPoly_X f (n + 1) m

/-- Derivations out of the divided power algebra are determined by their values on the divided
powers `dp R n m`. -/
@[ext]
theorem derivation_ext {D₁ D₂ : Derivation R (DividedPowerAlgebra R M) P}
    (h : ∀ n m, D₁ (dp R n m) = D₂ (dp R n m)) : D₁ = D₂ := by
  ext x
  induction x using DividedPowerAlgebra.induction_on with
  | C a => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | dp x n m hx => rw [Derivation.leibniz, Derivation.leibniz, hx, h]

variable [IsScalarTower R (DividedPowerAlgebra R M) P]

private theorem polyModule_isScalarTower :
    letI := polyModule (R := R) (M := M) (P := P)
    IsScalarTower R (MvPolynomial (ℕ × M) R) P :=
  letI := polyModule (R := R) (M := M) (P := P)
  -- The action of `p` is, by definition of `Module.compHom`, that of its class in the quotient.
  ⟨fun r p x ↦ (congrArg (· • x) (RingCon.coe_smul (c := ringCon R M) r p)).trans
    (smul_assoc r (p : DividedPowerAlgebra R M) x)⟩

private theorem dpDerivationPoly_mul (f : M →ₗ[R] P) (p q : MvPolynomial (ℕ × M) R) :
    dpDerivationPoly f (p * q) =
      (p : DividedPowerAlgebra R M) • dpDerivationPoly f q +
        (q : DividedPowerAlgebra R M) • dpDerivationPoly f p :=
  letI := polyModule (R := R) (M := M) (P := P)
  haveI := polyModule_isScalarTower (R := R) (M := M) (P := P)
  (MvPolynomial.mkDerivation R (dpDerivationGen f)).leibniz p q

/-- Pascal's rule in the form needed for the product relation
`dp R (j + 1) a * dp R (k + 1) a = (j + k + 2).choose (j + 1) • dp R (j + k + 2) a`. -/
private theorem choose_add_choose_eq_choose (j k : ℕ) :
    (j + k + 1).choose (j + 1) + (j + k + 1).choose (k + 1) = (j + k + 1 + 1).choose (j + 1) := by
  rw [Nat.choose_succ_succ' (j + k + 1) j, add_comm, show j + k + 1 = j + (k + 1) by omega,
    Nat.choose_symm_add]

private theorem dpDerivationPoly_rel_smul (f : M →ₗ[R] P) (r : R) (n : ℕ) (a : M) :
    dpDerivationPoly f (MvPolynomial.X (n, r • a)) =
      dpDerivationPoly f (r ^ n • MvPolynomial.X (n, a)) := by
  cases n with
  | zero => simp [dpDerivationPoly_X_zero]
  | succ n =>
    simp only [dpDerivationPoly_X_succ, map_smul, dp_smul, smul_assoc, smul_comm _ r, smul_smul,
      pow_succ']

private theorem dpDerivationPoly_rel_mul (f : M →ₗ[R] P) (j k : ℕ) (a : M) :
    dpDerivationPoly f (MvPolynomial.X (j, a) * MvPolynomial.X (k, a)) =
      dpDerivationPoly f ((j + k).choose j • MvPolynomial.X (j + k, a)) := by
  rw [dpDerivationPoly_mul, map_nsmul]
  simp only [← dp_def]
  cases j with
  | zero => cases k <;> simp [dpDerivationPoly_X_zero, dpDerivationPoly_X_succ, dp_zero]
  | succ j =>
    cases k with
    | zero => simp [dpDerivationPoly_X_zero, dpDerivationPoly_X_succ, dp_zero]
    | succ k =>
      simp only [dpDerivationPoly_X_succ, smul_smul, dp_mul, smul_assoc,
        show j + 1 + k = j + k + 1 by omega, show k + 1 + j = j + k + 1 by omega,
        show j + 1 + (k + 1) = j + k + 1 + 1 by omega, ← add_nsmul,
        choose_add_choose_eq_choose]

private theorem dpDerivationPoly_rel_add (f : M →ₗ[R] P) (n : ℕ) (a b : M) :
    dpDerivationPoly f (MvPolynomial.X (n, a + b)) =
      dpDerivationPoly f (∑ k ∈ Finset.antidiagonal n,
        MvPolynomial.X (k.1, a) * MvPolynomial.X (k.2, b)) := by
  rw [map_sum]
  simp only [dpDerivationPoly_mul, ← dp_def, Finset.sum_add_distrib]
  cases n with
  | zero => simp [dpDerivationPoly_X_zero]
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ]
    simp only [dpDerivationPoly_X_zero, dpDerivationPoly_X_succ, smul_zero, zero_add, map_add,
      smul_add, dp_add, Finset.sum_smul, smul_smul, mul_comm (dp R _ b)]
    exact add_comm _ _

/-- The derivation of the polynomial presentation respects each defining relation of the divided
power algebra. -/
private theorem dpDerivationPoly_eq_of_rel (f : M →ₗ[R] P) {p q : MvPolynomial (ℕ × M) R}
    (h : Rel R M p q) : dpDerivationPoly f p = dpDerivationPoly f q := by
  induction h with
  | rfl_zero => rfl
  | zero => rw [dpDerivationPoly_X_zero, ← MvPolynomial.C_1, dpDerivationPoly_C]
  | smul => exact dpDerivationPoly_rel_smul f _ _ _
  | mul => exact dpDerivationPoly_rel_mul f _ _ _
  | add => exact dpDerivationPoly_rel_add f _ _ _

/-- The ring congruence identifying two polynomials when they have the same class and the same
derivative. -/
private def dpDerivationCon (f : M →ₗ[R] P) : RingCon (MvPolynomial (ℕ × M) R) where
  r p q := (p : DividedPowerAlgebra R M) = q ∧ dpDerivationPoly f p = dpDerivationPoly f q
  iseqv :=
    ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h h' ↦ ⟨h.1.trans h'.1, h.2.trans h'.2⟩⟩
  add' h h' := ⟨by simp [h.1, h'.1], by simp [h.2, h'.2]⟩
  mul' h h' := ⟨by simp [h.1, h'.1], by simp [dpDerivationPoly_mul, h.1, h.2, h'.1, h'.2]⟩

private theorem dpDerivationPoly_eq_of_ringCon (f : M →ₗ[R] P) {p q : MvPolynomial (ℕ × M) R}
    (h : ringCon R M p q) : dpDerivationPoly f p = dpDerivationPoly f q :=
  (RingCon.ringConGen_le.mpr (fun _ _ h ↦ ⟨RingCon.eq _ |>.mpr (RingCon.le_ringConGen _ _ h),
    dpDerivationPoly_eq_of_rel f h⟩) : ringCon R M ≤ dpDerivationCon f) h |>.2

/-- Every element of the divided power algebra is the class of a polynomial. -/
private theorem exists_coe_eq (x : DividedPowerAlgebra R M) :
    ∃ p : MvPolynomial (ℕ × M) R, (p : DividedPowerAlgebra R M) = x := by
  simpa [RingCon.coe_mk'] using RingCon.mk'_surjective (ringCon R M) x

/-- The divided-power derivation as a function, descended from the polynomial presentation. -/
private def dpDerivationFun (f : M →ₗ[R] P) (x : DividedPowerAlgebra R M) : P :=
  Quotient.liftOn' x (dpDerivationPoly f) fun _ _ h ↦ dpDerivationPoly_eq_of_ringCon f h

private theorem dpDerivationFun_coe (f : M →ₗ[R] P) (p : MvPolynomial (ℕ × M) R) :
    dpDerivationFun f (p : DividedPowerAlgebra R M) = dpDerivationPoly f p :=
  Quotient.liftOn'_mk'' _ _ p

/-- The *divided-power derivation* of `DividedPowerAlgebra R M` with values in a module `P`
along a linear map `f : M →ₗ[R] P`: the `R`-derivation `D` with
`D (dp R (n + 1) m) = dp R n m • f m` for all `n` and `m`, hence `D (dp R 0 m) = 0` and
`D (dp R 1 m) = f m`. -/
def dpDerivation (f : M →ₗ[R] P) : Derivation R (DividedPowerAlgebra R M) P where
  toFun := dpDerivationFun f
  map_add' x y := by
    obtain ⟨p, rfl⟩ := exists_coe_eq x
    obtain ⟨q, rfl⟩ := exists_coe_eq y
    rw [← RingCon.coe_add, dpDerivationFun_coe, dpDerivationFun_coe, dpDerivationFun_coe, map_add]
  map_smul' r x := by
    obtain ⟨p, rfl⟩ := exists_coe_eq x
    rw [← RingCon.coe_smul, dpDerivationFun_coe, dpDerivationFun_coe, map_smul, RingHom.id_apply]
  map_one_eq_zero' := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, ← RingCon.coe_one, ← MvPolynomial.C_1,
      dpDerivationFun_coe, dpDerivationPoly_C]
  leibniz' x y := by
    obtain ⟨p, rfl⟩ := exists_coe_eq x
    obtain ⟨q, rfl⟩ := exists_coe_eq y
    rw [LinearMap.coe_mk, AddHom.coe_mk, ← RingCon.coe_mul, dpDerivationFun_coe,
      dpDerivationFun_coe, dpDerivationFun_coe, dpDerivationPoly_mul]

private theorem dpDerivation_coe (f : M →ₗ[R] P) (p : MvPolynomial (ℕ × M) R) :
    dpDerivation f (p : DividedPowerAlgebra R M) = dpDerivationPoly f p :=
  dpDerivationFun_coe f p

@[simp]
theorem dpDerivation_dp_succ (f : M →ₗ[R] P) (n : ℕ) (m : M) :
    dpDerivation f (dp R (n + 1) m) = dp R n m • f m := by
  rw [dp_def, dpDerivation_coe, dpDerivationPoly_X_succ]

@[simp]
theorem dpDerivation_dp_zero (f : M →ₗ[R] P) (m : M) : dpDerivation f (dp R 0 m) = 0 := by
  rw [dp_def, dpDerivation_coe, dpDerivationPoly_X_zero]

@[simp]
theorem dpDerivation_embed (f : M →ₗ[R] P) (m : M) : dpDerivation f (embed R M m) = f m := by
  rw [embed_def, dpDerivation_dp_succ, dp_zero, one_smul]

/-- A derivation is the divided-power derivation along `f` exactly when it sends every
`dp R (n + 1) m` to `dp R n m • f m`. -/
theorem eq_dpDerivation_iff {D : Derivation R (DividedPowerAlgebra R M) P} {f : M →ₗ[R] P} :
    D = dpDerivation f ↔ ∀ n m, D (dp R (n + 1) m) = dp R n m • f m := by
  refine ⟨fun h n m ↦ by rw [h, dpDerivation_dp_succ], fun h ↦ derivation_ext fun n m ↦ ?_⟩
  cases n with
  | zero => simp [dp_zero]
  | succ n => rw [h, dpDerivation_dp_succ]

/-- A divided-power derivation determines the linear map it is taken along. -/
theorem dpDerivation_injective :
    Function.Injective (dpDerivation : (M →ₗ[R] P) → Derivation R (DividedPowerAlgebra R M) P) :=
  fun f g h ↦ LinearMap.ext fun m ↦ by rw [← dpDerivation_embed f, h, dpDerivation_embed]

@[simp]
theorem dpDerivation_inj {f g : M →ₗ[R] P} : dpDerivation f = dpDerivation g ↔ f = g :=
  dpDerivation_injective.eq_iff

@[simp]
theorem dpDerivation_zero : dpDerivation (0 : M →ₗ[R] P) = 0 :=
  (eq_dpDerivation_iff.mpr fun _ _ ↦ by simp).symm

@[simp]
theorem dpDerivation_add (f g : M →ₗ[R] P) :
    dpDerivation (f + g) = dpDerivation f + dpDerivation g :=
  (eq_dpDerivation_iff.mpr fun _ _ ↦ by simp [smul_add]).symm

@[simp]
theorem dpDerivation_smul (c : R) (f : M →ₗ[R] P) :
    dpDerivation (c • f) = c • dpDerivation f :=
  (eq_dpDerivation_iff.mpr fun _ _ ↦ by simp [smul_comm c]).symm

/-- The divided-power derivation along `f` vanishes on the image of `Γ_R(K)` under a linear map
`g : K →ₗ[R] M` killed by `f`. -/
theorem dpDerivation_map_eq_zero {K : Type*} [AddCommMonoid K] [Module R K] {f : M →ₗ[R] P}
    {g : K →ₗ[R] M} (hfg : f ∘ₗ g = 0) (a : DividedPowerAlgebra R K) :
    dpDerivation f (map R g a) = 0 := by
  induction a using DividedPowerAlgebra.induction_on with
  | C a => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | dp x n k hx =>
    rw [map_mul, Derivation.leibniz, hx, smul_zero, add_zero, map_apply_dp]
    cases n with
    | zero => simp [dp_zero]
    | succ n => rw [dpDerivation_dp_succ, ← LinearMap.comp_apply, hfg, LinearMap.zero_apply,
        smul_zero, smul_zero]

/-- The divided-power derivation along `f` is linear over the image of `Γ_R(K)` under a linear map
`g : K →ₗ[R] M` killed by `f`. -/
theorem dpDerivation_map_mul {K : Type*} [AddCommMonoid K] [Module R K] {f : M →ₗ[R] P}
    {g : K →ₗ[R] M} (hfg : f ∘ₗ g = 0) (a : DividedPowerAlgebra R K)
    (x : DividedPowerAlgebra R M) :
    dpDerivation f (map R g a * x) = map R g a • dpDerivation f x := by
  rw [Derivation.leibniz, dpDerivation_map_eq_zero hfg, smul_zero, add_zero]

variable (R M) in
/-- The universal divided-power derivation `d : Γ_R(M) → Γ_R(M) ⊗[R] M`, with
`d (dp R (n + 1) m) = dp R n m ⊗ₜ m`. -/
def dpDifferential : Derivation R (DividedPowerAlgebra R M) (DividedPowerAlgebra R M ⊗[R] M) :=
  dpDerivation (TensorProduct.mk R (DividedPowerAlgebra R M) M 1)

@[simp]
theorem dpDifferential_dp_succ (n : ℕ) (m : M) :
    dpDifferential R M (dp R (n + 1) m) = dp R n m ⊗ₜ m := by
  rw [dpDifferential, dpDerivation_dp_succ, TensorProduct.mk_apply, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

@[simp]
theorem dpDifferential_dp_zero (m : M) : dpDifferential R M (dp R 0 m) = 0 :=
  dpDerivation_dp_zero _ m

@[simp]
theorem dpDifferential_embed (m : M) : dpDifferential R M (embed R M m) = 1 ⊗ₜ m :=
  dpDerivation_embed _ m

/-- A derivation is the universal divided-power derivation exactly when it sends every
`dp R (n + 1) m` to `dp R n m ⊗ₜ m`. -/
theorem eq_dpDifferential_iff
    {D : Derivation R (DividedPowerAlgebra R M) (DividedPowerAlgebra R M ⊗[R] M)} :
    D = dpDifferential R M ↔ ∀ n m, D (dp R (n + 1) m) = dp R n m ⊗ₜ m := by
  refine ⟨fun h n m ↦ by rw [h, dpDifferential_dp_succ], fun h ↦ derivation_ext fun n m ↦ ?_⟩
  cases n with
  | zero => simp [dp_zero]
  | succ n => rw [h, dpDifferential_dp_succ]

end DividedPowerAlgebra

namespace LinearMap

open DividedPowerAlgebra

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {P : Type*} [AddCommMonoid P] [Module (DividedPowerAlgebra R M) P] [Module R P]
  [IsScalarTower R (DividedPowerAlgebra R M) P]

/-- Post-composing a divided-power derivation with a `Γ_R(M)`-linear map `φ` gives the
divided-power derivation along the composite of `φ` with `f`. -/
@[simp]
theorem compDer_dpDerivation {Q : Type*} [AddCommMonoid Q] [Module (DividedPowerAlgebra R M) Q]
    [Module R Q] [IsScalarTower R (DividedPowerAlgebra R M) Q]
    (φ : P →ₗ[DividedPowerAlgebra R M] Q) (f : M →ₗ[R] P) :
    φ.compDer (dpDerivation f) = dpDerivation (φ.restrictScalars R ∘ₗ f) :=
  eq_dpDerivation_iff.mpr fun n m ↦ by simp

/-- Composing the universal divided-power derivation with a linear map
`l : Γ_R(M) ⊗[R] M → P` gives the divided-power derivation along `m ↦ l (1 ⊗ₜ m)`. -/
theorem compDer_dpDifferential (l : DividedPowerAlgebra R M ⊗[R] M →ₗ[DividedPowerAlgebra R M] P) :
    l.compDer (dpDifferential R M) =
      dpDerivation (l.restrictScalars R ∘ₗ TensorProduct.mk R (DividedPowerAlgebra R M) M 1) :=
  compDer_dpDerivation l _

/-- Every divided-power derivation factors through the universal one: `dpDerivation f` is the
composite of `dpDifferential R M` with the `Γ_R(M)`-linear extension of `f`. -/
theorem liftBaseChange_compDer_dpDifferential (f : M →ₗ[R] P) :
    (f.liftBaseChange (DividedPowerAlgebra R M)).compDer (dpDifferential R M) = dpDerivation f := by
  rw [compDer_dpDifferential]
  congr 1
  ext m
  simp

/-- Linear maps out of `Γ_R(M) ⊗[R] M` are determined by their composite with the universal
divided-power derivation. -/
theorem compDer_dpDifferential_injective :
    Function.Injective fun l : DividedPowerAlgebra R M ⊗[R] M →ₗ[DividedPowerAlgebra R M] P ↦
      l.compDer (dpDifferential R M) := by
  intro l₁ l₂ h
  simp only [compDer_dpDifferential, dpDerivation_inj] at h
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
  simpa using congr(a • $h m)

end LinearMap
