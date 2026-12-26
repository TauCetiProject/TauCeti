/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.TaylorExp
public import TauCeti.RingTheory.PowerSeries.Jet.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Algebra.Hom.Ker
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Formal curves of derivations and their multiplicities

For a derivation `D` in characteristic zero, the formal Taylor expansion
`a ↦ ∑ Dⁿ(a) Xⁿ / n!` is an algebra homomorphism, without a local nilpotence
assumption. Composing with a point `ε : A →ₐ[k] k` gives its formal integral curve.
The kernel of its `N`-jet consists exactly of the elements whose first `N`
derivatives vanish at `ε`.

The expansion solves the flow equation: its formal derivative is the expansion of
`D a`. Applied to a derivation `T` of an algebra `C` over `R⟦X⟧` which lifts `d/dX`, this
gives the horizontal sections of a connection on `C`: a point of `C` over the origin
extends to exactly one section `C → R⟦X⟧` which intertwines `T` with `d/dX`
(`Derivation.existsUnique_algHom_derivative_eq_and_constantCoeff_eq`).

If `D x = 1`, the jet map above is surjective: the centered coordinate `x - ε(x)`
maps to `X`. Consequently the jet ideal has colength exactly `N`. For positive `N`
its radical is the maximal ideal of `ε`, so it is primary. This is the local
multiplicity calculation for a nonsingular direction, including the direction
`∂/∂z₀ + Y ∂/∂Y` on an additive group times a torus; the torus coordinate need
not be killed by any iterate of the derivation.

For finitely many distinct points the combined colength is the sum of the jet
lengths, by the Chinese remainder theorem.

The finite locally nilpotent version is `Derivation.taylorExpPolynomial`;
the divided Leibniz formula is reused from that construction.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*,
  Springer (2000), Chapter 5 and §9.2.3, for directional multiplicities.
-/

public section

open scoped PowerSeries Polynomial

namespace Derivation

section Taylor

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] [Algebra ℚ A]

/-- The formal Taylor expansion of a derivation, with no nilpotence hypothesis. -/
noncomputable def formalTaylor (D : Derivation R A A) : A →ₐ[R] A⟦X⟧ where
  toFun a := PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • D^[n] a
  map_one' := by
    ext n
    cases n <;> simp [Function.iterate_succ_apply, iterate_map_zero]
  map_mul' a b := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      inv_factorial_smul_iterate_apply_mul]
  map_zero' := by ext n; simp [iterate_map_zero]
  map_add' a b := by ext n; simp [iterate_map_add, smul_add]
  commutes' r := by
    ext n
    cases n <;> simp [Function.iterate_succ_apply, iterate_map_zero,
      PowerSeries.algebraMap_apply]

/-- The coefficient of degree `n` is the divided `n`-th derivative. -/
@[simp]
theorem coeff_formalTaylor (D : Derivation R A A) (a : A) (n : ℕ) :
    PowerSeries.coeff n (D.formalTaylor a) = (n.factorial : ℚ)⁻¹ • D^[n] a := by
  simp [formalTaylor]

/-- The formal integral curve starts at the identity. -/
@[simp]
theorem constantCoeff_formalTaylor (D : Derivation R A A) (a : A) :
    PowerSeries.constantCoeff (D.formalTaylor a) = a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalTaylor]
  simp

/-- **The formal Taylor expansion solves the flow equation**: differentiating it in the formal
variable is the same as applying the derivation first. -/
@[simp]
theorem derivative_formalTaylor (D : Derivation R A A) (a : A) :
    PowerSeries.derivative (D.formalTaylor a) = D.formalTaylor (D a) := by
  ext n
  have hn : (n.factorial : ℚ)⁻¹ = ((n + 1).factorial : ℚ)⁻¹ * (n + 1) := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [PowerSeries.coeff_derivative, coeff_formalTaylor, coeff_formalTaylor,
    Function.iterate_succ_apply, hn, mul_smul, smul_mul_assoc]
  norm_cast
  rw [nsmul_eq_mul']

/-- **Naturality of the formal Taylor expansion**: a ring homomorphism intertwining two
derivations carries the Taylor expansion of `a` to that of its image. -/
theorem map_formalTaylor {S B : Type*} [CommSemiring S] [CommRing B] [Algebra S B] [Algebra ℚ B]
    (D : Derivation R A A) (D' : Derivation S B B) (φ : A →+* B) (hφ : ∀ a, D' (φ a) = φ (D a))
    (a : A) : PowerSeries.map φ (D.formalTaylor a) = D'.formalTaylor (φ a) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_formalTaylor, coeff_formalTaylor, map_rat_smul,
    Function.Semiconj.iterate_right (fun a ↦ (hφ a).symm) n a]

/-- The formal Taylor expansion of a coordinate for `D`, an element with `D x = 1`, is the
translate `x + X`. -/
theorem formalTaylor_apply_of_apply_eq_one (D : Derivation R A A) {x : A} (hx : D x = 1) :
    D.formalTaylor x = PowerSeries.C x + PowerSeries.X := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp [hx, PowerSeries.coeff_X]
  · simp [Function.iterate_succ_apply, hx, iterate_map_zero, PowerSeries.coeff_X]

end Taylor

/-- **Taylor's formula for formal power series**: over a `ℚ`-algebra, the constant terms of the
divided iterated derivatives of `f` are the coefficients of `f`. -/
@[simp]
theorem _root_.PowerSeries.map_constantCoeff_formalTaylor_derivative {A : Type*} [CommRing A]
    [Algebra ℚ A] (f : A⟦X⟧) :
    PowerSeries.map PowerSeries.constantCoeff (PowerSeries.derivative.formalTaylor f) = f := by
  ext n
  rw [PowerSeries.coeff_map, coeff_formalTaylor, map_rat_smul,
    PowerSeries.coeff_eq_smul_constantCoeff_of_derivative_eq (G := fun f ↦ f) (fun _ ↦ rfl) f n]

/-- **Formal horizontal sections of a connection on an algebra.** Let `C` be a commutative algebra
over `R⟦X⟧`, for a `ℚ`-algebra `R`, with a derivation `T` lifting `d/dX`: a connection on the family
`Spec C` over the formal disc. Every point `ε` of `C` over the origin extends to exactly one
section `G : C → R⟦X⟧` which is horizontal, that is, which intertwines `T` with `d/dX`. Its
coefficients are given by `PowerSeries.coeff_eq_smul_constantCoeff_of_derivative_eq`. -/
theorem existsUnique_algHom_derivative_eq_and_constantCoeff_eq {S R C : Type*} [CommSemiring S]
    [CommRing R] [Algebra ℚ R] [CommRing C] [Algebra S C] [Algebra R⟦X⟧ C] (T : Derivation S C C)
    (hT : ∀ b : R⟦X⟧, T (algebraMap R⟦X⟧ C b) = algebraMap R⟦X⟧ C (PowerSeries.derivative b))
    (ε : C →+* R) (hε : ε.comp (algebraMap R⟦X⟧ C) = PowerSeries.constantCoeff) :
    ∃! G : C →ₐ[R⟦X⟧] R⟦X⟧, (∀ c, PowerSeries.derivative (G c) = G (T c)) ∧
      ∀ c, PowerSeries.constantCoeff (G c) = ε c := by
  let : Algebra ℚ C := ((algebraMap R⟦X⟧ C).comp (algebraMap ℚ R⟦X⟧)).toAlgebra
  let G₀ : C →+* R⟦X⟧ := (PowerSeries.map ε).comp T.formalTaylor
  have hG₀ (c : C) : G₀ c = PowerSeries.map ε (T.formalTaylor c) := by
    simp only [G₀, RingHom.comp_apply, RingHom.coe_coe]
  -- Taylor's formula for `b`, since `T` lifts `d/dX`.
  have hG₀b (b : R⟦X⟧) : G₀ (algebraMap R⟦X⟧ C b) = algebraMap R⟦X⟧ R⟦X⟧ b := by
    rw [hG₀, ← map_formalTaylor PowerSeries.derivative T (algebraMap R⟦X⟧ C) hT,
      ← RingHom.comp_apply, ← PowerSeries.map_comp, hε,
      PowerSeries.map_constantCoeff_formalTaylor_derivative, Algebra.algebraMap_self_apply]
  let G₁ : C →ₐ[R⟦X⟧] R⟦X⟧ := { G₀ with commutes' := hG₀b }
  have hG₁ (c : C) : G₁ c = PowerSeries.map ε (T.formalTaylor c) := by
    simp only [G₁, AlgHom.coe_mk, hG₀]
  refine ⟨G₁, ⟨fun c ↦ ?_, fun c ↦ ?_⟩, fun G hG ↦ AlgHom.ext fun c ↦ ?_⟩
  · rw [hG₁, hG₁, PowerSeries.derivative_map, derivative_formalTaylor]
  · rw [hG₁, PowerSeries.constantCoeff_map, constantCoeff_formalTaylor]
  · ext n
    rw [PowerSeries.coeff_eq_smul_constantCoeff_of_derivative_eq hG.1, hG.2, hG₁,
      PowerSeries.coeff_map, coeff_formalTaylor, map_rat_smul]

section Point

variable {k A : Type*} [CommRing A] [Field k] [CharZero k] [Algebra k A]
  (D : Derivation k A A) (ε : A →ₐ[k] k)

/-- The formal integral curve of `D` starting at the point `ε`. -/
noncomputable def formalCurve : A →ₐ[k] k⟦X⟧ :=
  letI : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  (PowerSeries.mapAlgHom ε).comp D.formalTaylor

/-- The coefficients of the curve are the derivatives evaluated at its starting point. -/
@[simp]
theorem coeff_formalCurve (a : A) (n : ℕ) :
    PowerSeries.coeff n (D.formalCurve ε a) =
      (n.factorial : k)⁻¹ * ε (D^[n] a) := by
  let : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  have hrat (q : ℚ) : ε (algebraMap ℚ A q) = algebraMap ℚ k q :=
    RingHom.map_rat_algebraMap ε.toRingHom q
  simp [formalCurve, PowerSeries.mapAlgHom_apply, Algebra.smul_def, hrat]

/-- The formal curve starts at `ε`. -/
@[simp]
theorem constantCoeff_formalCurve (a : A) :
    PowerSeries.constantCoeff (D.formalCurve ε a) = ε a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalCurve]
  simp

/-- Differentiating the formal curve corresponds to applying the derivation. -/
@[simp]
theorem derivative_formalCurve (a : A) :
    PowerSeries.derivative (D.formalCurve ε a) = D.formalCurve ε (D a) := by
  simp only [formalCurve, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply,
    PowerSeries.derivative_map, derivative_formalTaylor]

/-- The `N`-jet of the formal integral curve. -/
noncomputable def curveJet (N : ℕ) : A →ₐ[k] AdjoinRoot (Polynomial.X ^ N : k[X]) :=
  (PowerSeries.jet k N).comp (D.formalCurve ε)

/-- A curve jet is the truncation of the formal integral curve. -/
theorem curveJet_apply (N : ℕ) (a : A) :
    D.curveJet ε N a = PowerSeries.jet k N (D.formalCurve ε a) := (rfl)

/-- A curve jet is zero precisely when all derivatives of order below its length vanish. -/
@[simp]
theorem curveJet_eq_zero_iff (N : ℕ) (a : A) :
    D.curveJet ε N a = 0 ↔ ∀ n < N, ε (D^[n] a) = 0 := by
  rw [curveJet_apply, ← map_zero (PowerSeries.jet k N),
    PowerSeries.jet_eq_jet_iff]
  simp [Nat.factorial_ne_zero]

/-- A jet of length zero imposes no condition. -/
@[simp]
theorem ker_curveJet_zero :
    RingHom.ker (D.curveJet ε 0 : A →+* AdjoinRoot (Polynomial.X ^ 0 : k[X])) = ⊤ := by
  ext a
  simp [RingHom.mem_ker, curveJet_eq_zero_iff]

/-- A slice coordinate centered at the point parametrizes its formal curve. -/
theorem formalCurve_apply_of_apply_eq_one {x : A} (hx : D x = 1) (hε : ε x = 0) :
    D.formalCurve ε x = PowerSeries.X := by
  simp [formalCurve, formalTaylor_apply_of_apply_eq_one, PowerSeries.mapAlgHom_apply, hx, hε]

/-- A slice through the point makes every finite jet attainable. -/
theorem curveJet_surjective {x : A} (hx : D x = 1) (N : ℕ) :
    Function.Surjective (D.curveJet ε N) := by
  intro y
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  let y := x - algebraMap k A (ε x)
  have hy : D y = 1 := by simp [y, hx]
  have hεy : ε y = 0 := by simp [y]
  refine ⟨Polynomial.aeval y p, ?_⟩
  have hcomp : (D.curveJet ε N).comp (Polynomial.aeval y) =
      AdjoinRoot.mkₐ (Polynomial.X ^ N : k[X]) := by
    ext
    simp [curveJet_apply, formalCurve_apply_of_apply_eq_one D ε hy hεy]
  exact congrArg (fun f : k[X] →ₐ[k] AdjoinRoot (Polynomial.X ^ N : k[X]) ↦ f p) hcomp

/-- The quotient by the directional jet ideal has dimension exactly its jet length. -/
theorem finrank_quotient_ker_curveJet {x : A} (hx : D x = 1) (N : ℕ) :
    Module.finrank k
      (A ⧸ RingHom.ker (D.curveJet ε N : A →+* AdjoinRoot (Polynomial.X ^ N : k[X]))) = N := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (D.curveJet_surjective ε hx N)
  rw [e.toLinearEquiv.finrank_eq]
  exact (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow N)).finrank.trans (by simp)

/-- For positive jet length, the directional jet ideal is supported at its starting point. -/
theorem radical_ker_curveJet {N : ℕ} (hN : N ≠ 0) :
    (RingHom.ker (D.curveJet ε N : A →+* AdjoinRoot (Polynomial.X ^ N : k[X]))).radical =
      RingHom.ker (ε : A →+* k) := by
  ext a
  constructor
  · rintro ⟨m, hm⟩
    have h := (D.curveJet_eq_zero_iff ε N (a ^ m)).1 hm 0 (Nat.pos_of_ne_zero hN)
    exact (by simpa using h : ε a = 0 ∧ m ≠ 0).1
  · intro ha
    refine ⟨N, ?_⟩
    rw [RingHom.mem_ker, RingHom.coe_coe, curveJet_apply, PowerSeries.jet_eq_zero_iff, map_pow]
    exact pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 (by simpa using ha)) N

/-- Vanishing to any positive finite order along a formal curve defines a primary ideal. -/
theorem isPrimary_ker_curveJet {N : ℕ} (hN : N ≠ 0) :
    (RingHom.ker (D.curveJet ε N : A →+* AdjoinRoot (Polynomial.X ^ N : k[X]))).IsPrimary := by
  apply Ideal.isPrimary_of_isMaximal_radical
  rw [D.radical_ker_curveJet ε hN]
  exact _root_.AlgHom.ker_isMaximal ε

/-- Directional jet ideals at distinct points are coprime, for arbitrary jet lengths. -/
theorem isCoprime_ker_curveJet {η : A →ₐ[k] k} (h : ε ≠ η) (M N : ℕ) :
    IsCoprime (RingHom.ker (D.curveJet ε M : A →+* AdjoinRoot (Polynomial.X ^ M : k[X])))
      (RingHom.ker (D.curveJet η N : A →+* AdjoinRoot (Polynomial.X ^ N : k[X]))) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simpa using (isCoprime_one_left : IsCoprime (1 : Ideal A) _)
  rcases eq_or_ne N 0 with rfl | hN
  · simpa using (isCoprime_one_right : IsCoprime _ (1 : Ideal A))
  apply Ideal.isCoprime_iff_sup_eq.2
  rw [← Ideal.radical_eq_top, Ideal.radical_sup,
    D.radical_ker_curveJet ε hM, D.radical_ker_curveJet η hN,
    (_root_.AlgHom.isCoprime_ker h).sup_eq, Ideal.radical_top]

/-- Independent jet conditions at finitely many distinct points have total colength equal
to the sum of their lengths, provided `D` admits a slice. -/
theorem finrank_quotient_iInf_ker_curveJet {ι : Type*} [Fintype ι]
    (ε : ι → A →ₐ[k] k) (hε : Function.Injective ε) {x : A} (hx : D x = 1) (N : ι → ℕ) :
    Module.finrank k (A ⧸ ⨅ i, RingHom.ker
      (D.curveJet (ε i) (N i) : A →+* AdjoinRoot (Polynomial.X ^ (N i) : k[X]))) = ∑ i, N i := by
  let I := fun i ↦ RingHom.ker
    (D.curveJet (ε i) (N i) : A →+* AdjoinRoot (Polynomial.X ^ (N i) : k[X]))
  let e (i : ι) : (A ⧸ I i) ≃ₐ[k] AdjoinRoot (Polynomial.X ^ N i : k[X]) :=
    Ideal.quotientKerAlgEquivOfSurjective
      (D.curveJet_surjective (ε i) hx (N i))
  have (i : ι) : Module.Finite k (A ⧸ I i) :=
    Module.Finite.equiv (e i).toLinearEquiv.symm
  have hI : Pairwise (Function.onFun IsCoprime I) :=
    fun i j hij ↦ D.isCoprime_ker_curveJet (ε i) (fun h ↦ hij (hε h)) (N i) (N j)
  let E : (A ⧸ ⨅ i, I i) ≃ₐ[k] ∀ i, A ⧸ I i :=
    { Ideal.quotientInfRingEquivPiQuotient I hI with
      map_smul' r a := by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [← Ideal.Quotient.mkₐ_eq_mk k (⨅ i, I i),
          ← _root_.map_smul (Ideal.Quotient.mkₐ k (⨅ i, I i)),
          Ideal.Quotient.mkₐ_eq_mk]
        ext i
        calc
          _ = Ideal.Quotient.mk (I i) (r • a) :=
            Ideal.quotientInfRingEquivPiQuotient_mk_apply hI (r • a) i
          _ = r • Ideal.Quotient.mk (I i) a :=
            _root_.map_smul (Ideal.Quotient.mkₐ k (I i)) r a
          _ = _ := congrArg (r • ·)
            (Ideal.quotientInfRingEquivPiQuotient_mk_apply hI a i).symm }
  rw [E.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ ↦
    D.finrank_quotient_ker_curveJet (ε i) hx (N i)

end Point

end Derivation
