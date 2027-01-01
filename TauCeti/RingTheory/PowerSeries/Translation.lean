/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import TauCeti.RingTheory.PowerSeries.Diagonal
public import TauCeti.RingTheory.PowerSeries.HasseDeriv.Basic
public import TauCeti.RingTheory.PowerSeries.Taylor
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
public import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Convergent translation of formal power series

Over a complete Hausdorff linearly topologized commutative ring, the substitution
`X ↦ X + c` is defined on all formal series whenever `c` is topologically nilpotent.
The topology on the power series ring is coefficientwise. The resulting continuous
algebra map implements `PowerSeries.taylor`, and its inverse is translation by `-c`.

The construction uses Mathlib's `PowerSeries.aeval`, the algebra-homomorphism form of
continuous power-series evaluation. Its polynomial equation and density determine the
translation and give the addition law for successive shifts.

For a ring `B` that is complete and separated for the powers of an ideal `I`, the translation
`PowerSeries.adicTaylorAlgHom I` by an element `c` of the radical of `I` is stated without a
topology on `B`. Its coefficients are finite binomial sums modulo each power of `I`
(`PowerSeries.coeff_adicTaylorAlgHom_sub_sum_mem`), and for the `I`-adic topology it is
`PowerSeries.taylorAlgHom` (`PowerSeries.adicTaylorAlgHom_eq_taylorAlgHom`).

For `B = R⟦w⟧` and `c = w` this is the substitution `F(w, z) ↦ F(w, w + t)`
(`PowerSeries.diagonalTaylor`). It sends `f(z)` to its Taylor expansion
`f(w + t) = ∑ⱼ (Δʲ f)(w) tʲ`, whose coefficients are the Hasse derivatives of `f`
(`PowerSeries.coeff_diagonalTaylor_map_C`). The constant term in `t` is the restriction `F(w, w)` to
the diagonal (`PowerSeries.constantCoeff_diagonalTaylor`).
-/

public section

namespace PowerSeries

open scoped Polynomial PowerSeries.WithPiTopology

variable {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsLinearTopology B B] [CompleteSpace B] [T2Space B]

/-- Continuous translation by a topologically nilpotent constant, sending `X` to `X + C c`. -/
noncomputable def taylorAlgHom {c : B} (hc : HasEval c) : B⟦X⟧ →ₐ[B] B⟦X⟧ :=
  aeval hc.X_add_C

/-- Translation is continuous in the coefficientwise topology. -/
@[fun_prop]
theorem continuous_taylorAlgHom {c : B} (hc : HasEval c) :
    Continuous (taylorAlgHom hc) :=
  continuous_aeval hc.X_add_C

/-- Translation fixes constant series. -/
@[simp]
theorem taylorAlgHom_C {c : B} (hc : HasEval c) (b : B) : taylorAlgHom hc (C b) = C b := by
  simpa only [algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] using
    (taylorAlgHom hc).commutes b

/-- Translation sends the variable to the shifted variable. -/
@[simp]
theorem taylorAlgHom_X {c : B} (hc : HasEval c) : taylorAlgHom hc X = X + C c := by
  rw [taylorAlgHom, coe_aeval, eval₂_X]

/-- On a polynomial, convergent translation is ordinary polynomial Taylor translation. -/
@[simp]
theorem taylorAlgHom_coe {c : B} (hc : HasEval c) (p : B[X]) :
    taylorAlgHom hc (p : B⟦X⟧) = (Polynomial.taylor c p : B⟦X⟧) := by
  have h : (taylorAlgHom hc).comp (Polynomial.coeToPowerSeries.algHom (R := B) B) =
      (Polynomial.coeToPowerSeries.algHom B).comp (Polynomial.taylorAlgHom c) := by
    ext
    simp
  simpa using AlgHom.congr_fun h p

/-- The coefficient of degree `j` after translation is the convergent binomial sum indexed by
the original degrees `i + j`. -/
theorem hasSum_coeff_taylorAlgHom {c : B} (hc : HasEval c) (f : B⟦X⟧) (j : ℕ) :
    HasSum (fun i : ℕ ↦ ((i + j).choose j : B) * coeff (i + j) f * c ^ i)
      (coeff j (taylorAlgHom hc f)) := by
  have h := (hasSum_aeval hc.X_add_C f).map
    (coeff j) (WithPiTopology.continuous_coeff B j)
  have hbinom (i : ℕ) :
      coeff j ((X + C c : B⟦X⟧) ^ i) = c ^ (i - j) * (i.choose j : B) := by
    have hcoe : (((Polynomial.X + Polynomial.C c : B[X]) ^ i : B[X]) : B⟦X⟧) =
        (X + C c) ^ i := by
      simp only [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
    rw [← hcoe, Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow]
  simp only [Function.comp_def, smul_eq_C_mul, coeff_C_mul, hbinom] at h
  have hj : Function.Injective (fun i : ℕ ↦ i + j) := fun _ _ hab ↦ Nat.add_right_cancel hab
  rw [← hj.hasSum_iff] at h
  · refine h.congr_fun fun i ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Nat.add_sub_cancel]
    ac_rfl
  · intro i hi
    have hij : i < j := lt_of_not_ge (fun hle ↦ hi ⟨i - j, Nat.sub_add_cancel hle⟩)
    simp [Nat.choose_eq_zero_of_lt hij]

/-- For an admissible shift, the bundled translation agrees with the coefficient-defined
Taylor translation using the values of the Hasse derivatives. -/
theorem taylorAlgHom_eq_taylor {c : B} (hc : HasEval c) (f : B⟦X⟧) :
    taylorAlgHom hc f = taylor c f := by
  ext j
  rw [coeff_taylor, evalAt_def, ← (hasSum_coeff_taylorAlgHom hc f j).tsum_eq]
  simp only [coeff_hasseDeriv, smul_eq_mul]

/-- The constant coefficient after translation is evaluation at the shift. -/
@[simp]
theorem constantCoeff_taylorAlgHom {c : B} (hc : HasEval c) (f : B⟦X⟧) :
    constantCoeff (taylorAlgHom hc f) = aeval hc f := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact ((hasSum_coeff_taylorAlgHom hc f 0).congr_fun fun i ↦ by
    simp [smul_eq_mul]).unique (hasSum_aeval hc f)

/-- Translation by zero fixes every power series. -/
@[simp]
theorem taylorAlgHom_zero (h₀ : HasEval (0 : B)) :
    taylorAlgHom h₀ = AlgHom.id B B⟦X⟧ := by
  ext f : 1
  rw [taylorAlgHom_eq_taylor, taylor_zero, AlgHom.id_apply]

/-- Successive translations add their shifts. -/
theorem taylorAlgHom_comp {c d : B} (hc : HasEval c) (hd : HasEval d) :
    (taylorAlgHom hd).comp (taylorAlgHom hc) = taylorAlgHom (hd.add hc) := by
  apply DFunLike.coe_injective
  refine (WithPiTopology.denseRange_toPowerSeries B).equalizer
    ((continuous_taylorAlgHom hd).comp (continuous_taylorAlgHom hc))
    (continuous_taylorAlgHom (hd.add hc)) ?_
  funext p
  simpa only [Function.comp_apply, AlgHom.comp_apply, taylorAlgHom_coe] using
    congrArg (fun p : B[X] ↦ (p : B⟦X⟧)) (Polynomial.taylor_taylor p d c)

/-- On each series, successive translations act as translation by the sum of their shifts. -/
@[simp]
theorem taylorAlgHom_taylorAlgHom {c d : B} (hc : HasEval c) (hd : HasEval d) (f : B⟦X⟧) :
    taylorAlgHom hd (taylorAlgHom hc f) = taylorAlgHom (hd.add hc) f :=
  AlgHom.congr_fun (taylorAlgHom_comp hc hd) f

/-- Translation by a topologically nilpotent constant is an algebra automorphism, with inverse
translation by the negative constant. -/
noncomputable def taylorEquiv {c : B} (hc : HasEval c) : B⟦X⟧ ≃ₐ[B] B⟦X⟧ :=
  AlgEquiv.ofAlgHom (taylorAlgHom hc) (taylorAlgHom (IsTopologicallyNilpotent.neg hc))
    (by simpa using taylorAlgHom_comp (IsTopologicallyNilpotent.neg hc) hc)
    (by simpa using taylorAlgHom_comp hc (IsTopologicallyNilpotent.neg hc))

/-- The forward map is continuous Taylor translation. -/
@[simp]
theorem taylorEquiv_apply {c : B} (hc : HasEval c) (f : B⟦X⟧) :
    taylorEquiv hc f = taylorAlgHom hc f := by
  rw [taylorEquiv, AlgEquiv.ofAlgHom_apply]

/-- The inverse translates by the negative shift. -/
@[simp]
theorem taylorEquiv_symm_apply {c : B} (hc : HasEval c) (f : B⟦X⟧) :
    (taylorEquiv hc).symm f = taylorAlgHom (IsTopologicallyNilpotent.neg hc) f := by
  rw [taylorEquiv, AlgEquiv.ofAlgHom_symm_apply]

/-- A continuous coefficient homomorphism commutes with translating the series and the shift. -/
theorem taylorAlgHom_map {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsLinearTopology A A] [CompleteSpace A] [T2Space A]
    {φ : B →+* A} (hφ : Continuous φ) {c : B} (hc : HasEval c) (f : B⟦X⟧) :
    taylorAlgHom (hc.map hφ) (map φ f) = map φ (taylorAlgHom hc f) := by
  have hmap := WithPiTopology.continuous_map hφ
  refine congrFun ((WithPiTopology.denseRange_toPowerSeries B).equalizer
    ((continuous_taylorAlgHom (hc.map hφ)).comp hmap)
    (hmap.comp (continuous_taylorAlgHom hc)) ?_) f
  funext p
  simp only [Function.comp_apply, ← Polynomial.polynomial_map_coe, taylorAlgHom_coe,
    Polynomial.taylor_apply, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C]

/-! ### Translation over an adically complete ring -/

section Adic

variable {B : Type*} [CommRing B] (I : Ideal B) [IsAdicComplete I B] {c : B}

/-- Translation `X ↦ X + C c` of power series over a ring `B` that is complete and separated for
the powers of an ideal `I`, by an element `c` of the radical of `I`. It is `taylorAlgHom` for the
`I`-adic topology. -/
noncomputable def adicTaylorAlgHom (hc : c ∈ I.radical) : B⟦X⟧ →ₐ[B] B⟦X⟧ :=
  letI : WithIdeal B := ⟨I⟩
  haveI hI : IsAdic I := rfl
  haveI : CompleteSpace B := (hI.isAdicComplete_iff.mp ‹_›).1
  haveI : T2Space B := (hI.isAdicComplete_iff.mp ‹_›).2
  taylorAlgHom (hI.isTopologicallyNilpotent_iff_mem_radical.mpr hc)

/-- The instances of the canonical `I`-adic topology, for which adic translation by every admissible
shift is the continuous translation `taylorAlgHom`. -/
private theorem exists_adicTaylorAlgHom_eq_taylorAlgHom :
    ∃ (_ : UniformSpace B) (_ : IsUniformAddGroup B) (_ : IsTopologicalRing B)
      (_ : IsLinearTopology B B) (_ : CompleteSpace B) (_ : T2Space B) (hI : IsAdic I),
      ∀ {c : B} (hc : c ∈ I.radical), adicTaylorAlgHom I hc =
        taylorAlgHom (hI.isTopologicallyNilpotent_iff_mem_radical.mpr hc) := by
  let : WithIdeal B := ⟨I⟩
  have hI : IsAdic I := rfl
  have := (hI.isAdicComplete_iff.mp ‹_›).1
  have := (hI.isAdicComplete_iff.mp ‹_›).2
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hI, fun _ ↦ rfl⟩

/-- For the `I`-adic topology, the coefficient of degree `j` of an adic translate is the convergent
binomial sum indexed by the original degrees `i + j`. -/
theorem hasSum_coeff_adicTaylorAlgHom [TopologicalSpace B] (hI : IsAdic I) (hc : c ∈ I.radical)
    (f : B⟦X⟧) (j : ℕ) :
    HasSum (fun i : ℕ ↦ ((i + j).choose j : B) * coeff (i + j) f * c ^ i)
      (coeff j (adicTaylorAlgHom I hc f)) := by
  obtain ⟨_, _, _, _, _, _, hI', h⟩ := exists_adicTaylorAlgHom_eq_taylorAlgHom I
  obtain rfl := hI.trans hI'.symm
  rw [h hc]
  exact hasSum_coeff_taylorAlgHom _ f j

/-- For the `I`-adic topology, adic translation is the coefficient-defined Taylor translation. -/
theorem adicTaylorAlgHom_eq_taylor [TopologicalSpace B] (hI : IsAdic I) (hc : c ∈ I.radical)
    (f : B⟦X⟧) : adicTaylorAlgHom I hc f = taylor c f := by
  obtain ⟨_, _, _, _, _, _, hI', h⟩ := exists_adicTaylorAlgHom_eq_taylorAlgHom I
  obtain rfl := hI.trans hI'.symm
  rw [h hc, taylorAlgHom_eq_taylor]

/-- For the `I`-adic topology, adic translation is continuous Taylor translation. -/
theorem adicTaylorAlgHom_eq_taylorAlgHom [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsLinearTopology B B] [CompleteSpace B] [T2Space B] (hI : IsAdic I)
    (hc : c ∈ I.radical) : adicTaylorAlgHom I hc =
      taylorAlgHom (hI.isTopologicallyNilpotent_iff_mem_radical.mpr hc) :=
  AlgHom.ext fun f ↦ (adicTaylorAlgHom_eq_taylor I hI hc f).trans (taylorAlgHom_eq_taylor _ f).symm

/-- On a polynomial, adic translation is ordinary polynomial Taylor translation. -/
@[simp]
theorem adicTaylorAlgHom_coe (hc : c ∈ I.radical) (p : B[X]) :
    adicTaylorAlgHom I hc (p : B⟦X⟧) = (Polynomial.taylor c p : B⟦X⟧) := by
  let : WithIdeal B := ⟨I⟩
  rw [adicTaylorAlgHom_eq_taylor I rfl, taylor_coe]

/-- Adic translation fixes constant series. -/
@[simp]
theorem adicTaylorAlgHom_C (hc : c ∈ I.radical) (b : B) :
    adicTaylorAlgHom I hc (C b) = C b :=
  (adicTaylorAlgHom I hc).commutes b

/-- Adic translation sends the variable to the shifted variable. -/
@[simp]
theorem adicTaylorAlgHom_X (hc : c ∈ I.radical) : adicTaylorAlgHom I hc X = X + C c := by
  simpa using adicTaylorAlgHom_coe I hc Polynomial.X

/-- Adic translation by zero fixes every power series. -/
@[simp]
theorem adicTaylorAlgHom_zero (h₀ : (0 : B) ∈ I.radical) :
    adicTaylorAlgHom I h₀ = AlgHom.id B B⟦X⟧ := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := exists_adicTaylorAlgHom_eq_taylorAlgHom I
  rw [h h₀, taylorAlgHom_zero]

/-- **Composition of adic translations.** Translating by `c` and then by `d` is translating by
`d + c`. -/
@[simp]
theorem adicTaylorAlgHom_adicTaylorAlgHom {d : B} (hc : c ∈ I.radical) (hd : d ∈ I.radical)
    (f : B⟦X⟧) : adicTaylorAlgHom I hd (adicTaylorAlgHom I hc f) =
      adicTaylorAlgHom I (add_mem hd hc) f := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := exists_adicTaylorAlgHom_eq_taylorAlgHom I
  rw [h hc, h hd, h (add_mem hd hc), taylorAlgHom_taylorAlgHom]

/-- Translation by an element of the radical of `I` is an algebra automorphism, with inverse
translation by the negative constant. -/
noncomputable def adicTaylorEquiv (hc : c ∈ I.radical) : B⟦X⟧ ≃ₐ[B] B⟦X⟧ :=
  AlgEquiv.ofAlgHom (adicTaylorAlgHom I hc) (adicTaylorAlgHom I (neg_mem hc))
    (AlgHom.ext fun f ↦ by simp [adicTaylorAlgHom_adicTaylorAlgHom])
    (AlgHom.ext fun f ↦ by simp [adicTaylorAlgHom_adicTaylorAlgHom])

/-- The forward map is the translation `adicTaylorAlgHom`. -/
@[simp]
theorem adicTaylorEquiv_apply (hc : c ∈ I.radical) (f : B⟦X⟧) :
    adicTaylorEquiv I hc f = adicTaylorAlgHom I hc f := by
  rw [adicTaylorEquiv, AlgEquiv.ofAlgHom_apply]

/-- The inverse translates by the negative constant. -/
@[simp]
theorem adicTaylorEquiv_symm_apply (hc : c ∈ I.radical) (f : B⟦X⟧) :
    (adicTaylorEquiv I hc).symm f = adicTaylorAlgHom I (neg_mem hc) f := by
  rw [adicTaylorEquiv, AlgEquiv.ofAlgHom_symm_apply]

/-- **The coefficients of an adic translate.** If `c ^ n ∈ I`, then modulo `I ^ k` the coefficient
of degree `j` of the translate by `c` is the binomial sum of its first `n * k` terms. -/
theorem coeff_adicTaylorAlgHom_sub_sum_mem {n : ℕ} (hn : c ^ n ∈ I) (f : B⟦X⟧) (j k : ℕ) :
    coeff j (adicTaylorAlgHom I ⟨n, hn⟩ f) -
      ∑ i ∈ Finset.range (n * k), ((i + j).choose j : B) * coeff (i + j) f * c ^ i ∈ I ^ k := by
  let : WithIdeal B := ⟨I⟩
  have hI : IsAdic I := rfl
  -- The tail of the convergent sum lies in the closed ideal `I ^ k`.
  refine (hI.isClosed_pow k).mem_of_tendsto
    ((hasSum_nat_add_iff' (n * k)).mpr (hasSum_coeff_adicTaylorAlgHom I hI ⟨n, hn⟩ f j))
    (.of_forall fun s ↦ sum_mem fun i _ ↦ Ideal.mul_mem_left _ _ ?_)
  rw [pow_add, pow_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hn k)

/-- **Naturality of adic translation.** A ring homomorphism `φ` between adically complete rings
that carries some power of `I` into `J`, that is, a continuous one, commutes with translating the
series and the shift. -/
theorem map_adicTaylorAlgHom {A : Type*} [CommRing A] {J : Ideal A} [IsAdicComplete J A]
    {φ : B →+* A} {k : ℕ} (hφ : I ^ k ≤ J.comap φ) (hc : c ∈ I.radical) (f : B⟦X⟧) :
    map φ (adicTaylorAlgHom I hc f) = adicTaylorAlgHom J (c := φ c)
      (hc.elim fun n hn ↦ ⟨n * k, by
        rw [← map_pow, pow_mul]; exact hφ (Ideal.pow_mem_pow hn k)⟩) (map φ f) := by
  obtain ⟨_, _, _, _, _, _, hI, h⟩ := exists_adicTaylorAlgHom_eq_taylorAlgHom I
  obtain ⟨_, _, _, _, _, _, hJ, h'⟩ := exists_adicTaylorAlgHom_eq_taylorAlgHom J
  have hφ' : Continuous φ := (hI.continuous_iff_exists_pos_pow_map_le hJ).mpr
    ⟨k + 1, k.succ_pos, Ideal.map_le_iff_le_comap.mpr
      ((Ideal.pow_le_pow_right k.le_succ).trans hφ)⟩
  rw [h hc]
  exact (taylorAlgHom_map hφ' _ f).symm.trans congr($((h' _).symm) _)

end Adic

/-! ### Taylor expansion along the diagonal -/

section Diagonal

/-- The variable is in the radical of the ideal it generates. -/
theorem X_mem_radical_span_X {R : Type*} [CommSemiring R] :
    (X : R⟦X⟧) ∈ (Ideal.span {(X : R⟦X⟧)}).radical :=
  Ideal.le_radical (Ideal.mem_span_singleton_self X)

variable {R : Type*} [CommRing R]

-- `PowerSeries.adicTaylorEquiv` is linear for the algebra structure of the constants in `z`, not
-- for the one on coefficients.
attribute [-instance] algebraPowerSeries MvPowerSeries.algebraMvPowerSeries in
/-- **Taylor expansion along the diagonal.** For power series `F(w, z)` in `z` with coefficients in
`R⟦w⟧`, this is the ring automorphism `F(w, z) ↦ F(w, w + t)` of `R⟦w⟧⟦t⟧`, the translation
`PowerSeries.adicTaylorEquiv` of `z` by the element `w` of the coefficient ring. The series `f(z)`
with constant coefficients is sent to its Taylor expansion at `w`
(`PowerSeries.coeff_diagonalTaylor_map_C`).

It is stated as a ring automorphism because `R⟦X⟧⟦X⟧` has two structures of an algebra over `R⟦X⟧`:
the constants in `z`, over which the translation is linear (`PowerSeries.diagonalTaylor_C`), and the
action on coefficients induced from `R → R⟦X⟧`, over which it is not. -/
noncomputable def diagonalTaylor : R⟦X⟧⟦X⟧ ≃+* R⟦X⟧⟦X⟧ :=
  (adicTaylorEquiv (Ideal.span {(X : R⟦X⟧)}) X_mem_radical_span_X).toRingEquiv

/-- The diagonal Taylor expansion is the adic translation by the variable of the coefficient
ring. -/
theorem diagonalTaylor_apply (F : R⟦X⟧⟦X⟧) : diagonalTaylor F =
    adicTaylorAlgHom (Ideal.span {(X : R⟦X⟧)}) X_mem_radical_span_X F :=
  adicTaylorEquiv_apply _ _ F

/-- The inverse of the diagonal Taylor expansion is the adic translation by the negative of the
variable of the coefficient ring. -/
theorem diagonalTaylor_symm_apply (F : R⟦X⟧⟦X⟧) : diagonalTaylor.symm F =
    adicTaylorAlgHom (Ideal.span {(X : R⟦X⟧)}) (neg_mem X_mem_radical_span_X) F :=
  adicTaylorEquiv_symm_apply _ _ F

/-- The diagonal Taylor expansion fixes the functions of `w`. -/
@[simp]
theorem diagonalTaylor_C (f : R⟦X⟧) : diagonalTaylor (C f) = C f := by
  rw [diagonalTaylor_apply, adicTaylorAlgHom_C]

/-- The diagonal Taylor expansion sends `z` to `t + w`. -/
@[simp]
theorem diagonalTaylor_X : diagonalTaylor (X : R⟦X⟧⟦X⟧) = X + C X := by
  rw [diagonalTaylor_apply, adicTaylorAlgHom_X]

/-- The inverse of the diagonal Taylor expansion fixes the functions of `w`. -/
@[simp]
theorem diagonalTaylor_symm_C (f : R⟦X⟧) : diagonalTaylor.symm (C f) = C f := by
  rw [RingEquiv.symm_apply_eq, diagonalTaylor_C]

/-- The inverse of the diagonal Taylor expansion sends `t` to `z - w`. -/
@[simp]
theorem diagonalTaylor_symm_X : diagonalTaylor.symm (X : R⟦X⟧⟦X⟧) = X - C X := by
  rw [RingEquiv.symm_apply_eq, map_sub, diagonalTaylor_X, diagonalTaylor_C, add_sub_cancel_right]

/-- **The Taylor expansion** `f(w + t) = ∑ⱼ (Δʲ f)(w) tʲ`, with `Δʲ` the Hasse derivatives. -/
@[simp]
theorem coeff_diagonalTaylor_map_C (f : R⟦X⟧) (j : ℕ) :
    coeff j (diagonalTaylor (map (C : R →+* R⟦X⟧) f)) = hasseDeriv j f := by
  ext i
  have h := coeff_adicTaylorAlgHom_sub_sum_mem (n := 1) (Ideal.span {(X : R⟦X⟧)})
    (c := (X : R⟦X⟧)) (by rw [pow_one]; exact Ideal.mem_span_singleton_self X)
    (map (C : R →+* R⟦X⟧) f) j (i + 1)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  have h := h i (Nat.lt_succ_self i)
  rw [map_sub, sub_eq_zero] at h
  rw [diagonalTaylor_apply, h, coeff_hasseDeriv, map_sum,
    Finset.sum_eq_single_of_mem i (by simp) fun k _ hki ↦ ?_]
  · rw [coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, coeff_map, ← map_natCast C,
      ← map_mul, coeff_C, ite_eq_left rfl]
  · rw [coeff_mul_X_pow', coeff_map, ← map_natCast C, ← map_mul, coeff_C]
    split_ifs <;> first | rfl | omega

/-- The constant coefficient of `F(w, w + t)` is the restriction `F(w, w)` to the diagonal. -/
@[simp]
theorem constantCoeff_diagonalTaylor (F : R⟦X⟧⟦X⟧) :
    constantCoeff (diagonalTaylor F) = restrictDiagonal F := by
  have h : (constantCoeff (R := R⟦X⟧)).comp diagonalTaylor.toRingHom = restrictDiagonal :=
    ringHom_ext_of_mem (I := Ideal.span {(X : R⟦X⟧)}) (by ext1 f; simp)
      (by simp) (by simp)
  simpa using congr($h F)

/-- **Naturality.** The diagonal Taylor expansion commutes with base change of the coefficients. -/
theorem map_diagonalTaylor {S : Type*} [CommRing S] (f : R →+* S) (F : R⟦X⟧⟦X⟧) :
    map (map f) (diagonalTaylor F) = diagonalTaylor (map (map f) F) := by
  have hf : Ideal.span {(X : R⟦X⟧)} ^ 1 ≤ (Ideal.span {(X : S⟦X⟧)}).comap (map f) := by
    simp
  rw [diagonalTaylor_apply, diagonalTaylor_apply, map_adicTaylorAlgHom _ hf]
  simp only [map_X]

end Diagonal

end PowerSeries
