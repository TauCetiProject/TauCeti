/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Module.Rescale
public import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Finite Laurent windows as modules over finite jets

For a module `V` over a ring `R`, the finite-jet module `latticeQuotient R V a b` is the quotient
`U_a(V) / (U_a(V) ∩ U_b(V))` of module-valued Laurent series, which is `U_a(V) / U_b(V)` when
`a ≤ b` and is zero when `b ≤ a`; it keeps the coefficients in degrees `a ≤ n < b`. The
power-series action on it is `TauCeti.HahnModule.latticeQuotientPowerSeriesModule` from
`TauCeti.RingTheory.LaurentSeries.Module.Lattice`, and `Xⁿ` kills it when `b ≤ a + n`. This file
records what that action depends on and how it transforms.

* **Finite jets.** If `b ≤ a + n`, the action factors through `R⟦X⟧ ⧸ (Xⁿ)`: series congruent
  modulo `Xⁿ` act equally, and a series acts as its truncation `trunc n p`. Since `X` is
  central, `(Xⁿ)` is a two-sided ideal over any semiring, and the window `[-m, 1)`, that is
  `U₋ₘ(V) / U₁(V)`, is a module over `R⟦X⟧ ⧸ (X ^ (m + 1))`. The jet must be taken modulo
  `X ^ (m + 1)`, not `X ^ m`, because the window keeps the degree-`0` coefficient. For scalar
  coefficients, `V = R`, this window is `X⁻ᵐ R⟦X⟧ / X R⟦X⟧`.
* **Rescaling.** For a commutative ring `R` and a unit `u`, `X ↦ u X` preserves every lattice
  and induces `latticeQuotientRescale V u`, from `TauCeti.RingTheory.LaurentSeries.Module.Rescale`.
  This equivalence multiplies the coefficient in degree `k` by `uᵏ`, is semilinear along
  `PowerSeries.rescale u`, and is multiplicative in `u`.
* **Expansion, for scalar coefficients.** For `V = R`, the substitution `X ↦ Xᵈ` is the
  exponent embedding along multiplication by `d`; over any semiring it is `expandHahn d`, and it
  sends the lattice at `a` into the lattice at `d a`. Over any ring it therefore sends the window
  `[a, b)` of `R⸨X⸩` to the window `[d a, b')` whenever `b' ≤ d b`, inducing
  `latticeQuotientExpand`, which keeps the coordinate in degree `j` at degree `d j` when
  `d j < b'`, discards the higher ones, and has zero coordinates in degrees not divisible by `d`.
  Commutativity is used only where it is genuinely needed: for the comparison with
  `LaurentSeries.expand`, for semilinearity along `PowerSeries.expand d`, and for the exchange
  with rescaling.

## Main results

* `TauCeti.HahnModule.isTorsionBySet_latticeQuotient`,
  `TauCeti.HahnModule.smul_latticeQuotient_eq_of_sub_mem`,
  `TauCeti.HahnModule.trunc_smul_latticeQuotient`: the action depends only on the finite jet.
* `TauCeti.HahnModule.latticeQuotientJetModule`: the windows `[-m, 1)` as modules over
  `R⟦X⟧ ⧸ (X ^ (m + 1))`.
* `TauCeti.HahnModule.latticeQuotientExpand`: expansion on scalar windows, its coordinates
  (`TauCeti.HahnModule.latticeQuotientEquiv_expand_mul`,
  `TauCeti.HahnModule.latticeQuotientEquiv_expand_of_not_dvd`), and its compatibility with the
  power-series action and with rescaling.
-/

public noncomputable section

open PowerSeries HahnSeries
open scoped LaurentSeries PowerSeries

namespace TauCeti.HahnModule

open _root_.HahnModule

section TwoSided

variable {R : Type*} [Semiring R]

/-- Since `X` is central in `R⟦X⟧`, the ideal `(Xⁿ)` is two-sided over any semiring. -/
instance isTwoSided_span_X_pow (n : ℕ) : (Ideal.span {(X : R⟦X⟧) ^ n}).IsTwoSided :=
  ⟨fun b ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    exact Ideal.mem_span_singleton'.mpr
      ⟨c * b, by rw [mul_assoc, (commute_X_pow b n).eq, mul_assoc]⟩⟩

end TwoSided

section Jet

variable (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]

/-- The window `[a, b)` is killed by the ideal `(Xⁿ)` whenever `b ≤ a + n`. -/
theorem isTorsionBySet_latticeQuotient {a b : ℤ} {n : ℕ} (h : b ≤ a + n) :
    Module.IsTorsionBySet R⟦X⟧ (latticeQuotient R V a b) (Ideal.span {(X : R⟦X⟧) ^ n}) := by
  rw [← Ideal.submodule_span_eq, Module.isTorsionBySet_span_singleton_iff]
  intro x
  exact X_pow_smul_latticeQuotient_eq_zero R V a b n h x

variable {R V}

/-- **The action depends only on the finite jet.** Series congruent modulo `Xⁿ` act equally on
the window `[a, b)` when `b ≤ a + n`. -/
theorem smul_latticeQuotient_eq_of_sub_mem {a b : ℤ} {n : ℕ} (h : b ≤ a + n) {p p' : R⟦X⟧}
    (hp : p - p' ∈ Ideal.span {(X : R⟦X⟧) ^ n}) (x : latticeQuotient R V a b) :
    p • x = p' • x := by
  rw [← sub_eq_zero, ← sub_smul]
  exact @isTorsionBySet_latticeQuotient R V _ _ _ a b n h x ⟨p - p', hp⟩

/-- On the window `[a, b)` with `b ≤ a + n`, a power series acts as its truncation below `Xⁿ`. -/
theorem trunc_smul_latticeQuotient {a b : ℤ} {n : ℕ} (h : b ≤ a + n) (p : R⟦X⟧)
    (x : latticeQuotient R V a b) : (trunc n p : R⟦X⟧) • x = p • x := by
  obtain ⟨c, hc⟩ := PowerSeries.X_pow_dvd_sub_trunc n p
  exact (smul_latticeQuotient_eq_of_sub_mem h
    (Ideal.mem_span_singleton'.mpr ⟨c, (commute_X_pow c n).eq.trans hc.symm⟩) x).symm

end Jet

section JetModule

variable (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]

/-- **Principal parts as modules over finite jets.** The window `[-m, 1)`, that is
`U₋ₘ(V) / U₁(V)` with the degree-`0` coefficient kept, is a module over the jets
`R⟦X⟧ ⧸ (X ^ (m + 1))`. For `V = R` this window is `X⁻ᵐ R⟦X⟧ / X R⟦X⟧`. -/
instance latticeQuotientJetModule (m : ℕ) :
    Module (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ (m + 1)}) (latticeQuotient R V (-m) 1) :=
  (isTorsionBySet_latticeQuotient R V (by push_cast; omega)).module

variable {R V}

/-- The jet action is computed on any representative power series. -/
@[simp]
theorem jet_smul_latticeQuotient (m : ℕ) (p : R⟦X⟧) (x : latticeQuotient R V (-m) 1) :
    (Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ (m + 1)}) p) • x = p • x :=
  (rfl)

end JetModule

/-! ### Expansion -/

section Expand

variable {R : Type*} [Semiring R]

/-- Expansion `X ↦ Xᵈ` on scalar Laurent series, read in the Hahn module: the exponent embedding
along multiplication by `d`, conjugated by the comparison with Hahn series. Neither the embedding
nor the conjugation uses commutativity. -/
def _root_.HahnModule.expandHahn (d : ℕ+) : HahnModule ℤ R R →ₗ[R] HahnModule ℤ R R :=
  (ofLinearEquiv R).conjRingEquiv (HahnSeries.embDomainLinearMap (Int.mulOrderEmbedding d))

/-- Read as a Hahn series, expansion is the exponent embedding along multiplication by `d`. -/
theorem _root_.HahnModule.of_symm_expandHahn_eq_embDomain (d : ℕ+) (f : HahnModule ℤ R R) :
    (of R).symm (expandHahn d f) =
      HahnSeries.embDomain (Int.mulOrderEmbedding d) ((of R).symm f) := by
  rw [expandHahn]
  simp

/-- The coefficient of an expanded series in degree `d k` is its coefficient in degree `k`. -/
theorem _root_.HahnModule.coeff_of_symm_expandHahn_mul (d : ℕ+) (f : HahnModule ℤ R R) (k : ℤ) :
    ((of R).symm (expandHahn d f)).coeff ((d : ℤ) * k) = ((of R).symm f).coeff k := by
  rw [of_symm_expandHahn_eq_embDomain, ← Int.mulOrderEmbedding_apply, HahnSeries.embDomain_coeff]

/-- The coefficients of an expanded series vanish in degrees not divisible by `d`. -/
theorem _root_.HahnModule.coeff_of_symm_expandHahn_of_not_dvd (d : ℕ+) (f : HahnModule ℤ R R)
    {k : ℤ} (hk : ¬ (d : ℤ) ∣ k) : ((of R).symm (expandHahn d f)).coeff k = 0 := by
  rw [of_symm_expandHahn_eq_embDomain]
  exact HahnSeries.embDomain_of_notMem_range fun ⟨j, hj⟩ ↦ hk ⟨j, by simp [← hj]⟩

/-- Expansion sends the lattice at `a` into the lattice at `d a`. -/
theorem _root_.HahnModule.expandHahn_mem_lattice (d : ℕ+) {a : ℤ} {f : HahnModule ℤ R R}
    (hf : f ∈ lattice R R a) : expandHahn d f ∈ lattice R R ((d : ℤ) * a) := by
  rw [mem_lattice_iff] at hf ⊢
  intro n hn
  by_cases hd : (d : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hd
    rw [coeff_of_symm_expandHahn_mul]
    exact hf k (lt_of_mul_lt_mul_left hn (by exact_mod_cast d.pos.le))
  · exact coeff_of_symm_expandHahn_of_not_dvd d f hd

end Expand

section ExpandComm

variable {R : Type*} [CommSemiring R]

@[simp]
theorem _root_.HahnModule.of_symm_expandHahn (d : ℕ+) (f : HahnModule ℤ R R) :
    (of R).symm (expandHahn d f) = _root_.LaurentSeries.expand R d ((of R).symm f) := by
  rw [of_symm_expandHahn_eq_embDomain, _root_.LaurentSeries.expand_apply]

@[simp]
theorem _root_.HahnModule.expandHahn_of (d : ℕ+) (F : R⸨X⸩) :
    expandHahn d (of R F) = of R (_root_.LaurentSeries.expand R d F) := by
  apply (of R).symm.injective
  rw [of_symm_expandHahn, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end ExpandComm

section Window

variable {R : Type*} [Ring R]

/-- The map induced by expansion `X ↦ Xᵈ` from the window `[a, b)` to the window `[d a, b')`,
for `b' ≤ d b`. -/
def latticeQuotientExpand (d : ℕ+) (a : ℤ) {b b' : ℤ} (hb : b' ≤ (d : ℤ) * b) :
    latticeQuotient R R a b →ₗ[R] latticeQuotient R R ((d : ℤ) * a) b' :=
  Submodule.mapQ _ _ ((expandHahn d).restrict fun _ hf ↦ expandHahn_mem_lattice d hf)
    fun _ hf ↦ lattice_antitone R R hb (expandHahn_mem_lattice d hf)

@[simp]
theorem latticeQuotientExpand_mk (d : ℕ+) {a b b' : ℤ} (hb : b' ≤ (d : ℤ) * b)
    (f : lattice R R a) :
    latticeQuotientExpand d a hb (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨expandHahn d f, expandHahn_mem_lattice d f.property⟩ :=
  (rfl)

/-- The coordinate of an expanded window in degree `d j` is the coordinate of the original window
in degree `j`. -/
@[simp]
theorem latticeQuotientEquiv_expand_mul (d : ℕ+) {a b b' : ℤ} (hb : b' ≤ (d : ℤ) * b)
    (x : latticeQuotient R R a b) {j : ℤ} (hj : (d : ℤ) * j ∈ Finset.Ico ((d : ℤ) * a) b') :
    latticeQuotientEquiv R R _ b' (latticeQuotientExpand d a hb x) ⟨(d : ℤ) * j, hj⟩ =
      latticeQuotientEquiv R R a b x ⟨j, Finset.mem_Ico.mpr
        ⟨le_of_mul_le_mul_left (Finset.mem_Ico.mp hj).1 (by exact_mod_cast d.pos),
          lt_of_mul_lt_mul_left ((Finset.mem_Ico.mp hj).2.trans_le hb) (by positivity)⟩⟩ := by
  induction x using Submodule.Quotient.induction_on with
  | _ f =>
    rw [latticeQuotientExpand_mk, latticeQuotientEquiv_mk, latticeQuotientEquiv_mk,
      coeff_of_symm_expandHahn_mul]

/-- The coordinates of an expanded window vanish in degrees not divisible by `d`. -/
@[simp]
theorem latticeQuotientEquiv_expand_of_not_dvd (d : ℕ+) {a b b' : ℤ} (hb : b' ≤ (d : ℤ) * b)
    (x : latticeQuotient R R a b) (k : Finset.Ico ((d : ℤ) * a) b') (hk : ¬ (d : ℤ) ∣ k) :
    latticeQuotientEquiv R R _ b' (latticeQuotientExpand d a hb x) k = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ f =>
    rw [latticeQuotientExpand_mk, latticeQuotientEquiv_mk,
      coeff_of_symm_expandHahn_of_not_dvd d _ hk]

end Window

section WindowComm

variable {R : Type*} [CommRing R]

/-- Expansion is semilinear for the jet action, along `PowerSeries.expand d`. -/
@[simp]
theorem latticeQuotientExpand_smul (d : ℕ+) {a b b' : ℤ} (hb : b' ≤ (d : ℤ) * b) (p : R⟦X⟧)
    (x : latticeQuotient R R a b) :
    latticeQuotientExpand d a hb (p • x) =
      PowerSeries.expand (d : ℕ) d.ne_zero p • latticeQuotientExpand d a hb x := by
  induction x using Submodule.Quotient.induction_on with
  | _ f =>
    rw [smul_latticeQuotient_mk, latticeQuotientExpand_mk, latticeQuotientExpand_mk,
      smul_latticeQuotient_mk]
    congr 2
    apply (of R).symm.injective
    rw [of_symm_expandHahn, of_symm_powerSeries_smul, of_symm_powerSeries_smul,
      of_symm_expandHahn, map_mul, _root_.LaurentSeries.expand_coe]

/-- Expansion and rescaling commute up to the matching unit: expanding after rescaling by `uᵈ`
is rescaling by `u` after expanding. -/
theorem latticeQuotientExpand_rescale (d : ℕ+) {a b b' : ℤ} (hb : b' ≤ (d : ℤ) * b) (u : Rˣ)
    (x : latticeQuotient R R a b) :
    latticeQuotientExpand d a hb (latticeQuotientRescale R (u ^ (d : ℕ)) a b x) =
      latticeQuotientRescale R u _ _ (latticeQuotientExpand d a hb x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ f =>
    rw [latticeQuotientRescale_mk, latticeQuotientExpand_mk, latticeQuotientExpand_mk,
      latticeQuotientRescale_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    dsimp only
    obtain ⟨F, hF⟩ := (of R).surjective f.val
    rw [← hF, rescale_of, expandHahn_of, expandHahn_of, rescale_of,
      TauCeti.LaurentSeries.rescale_expand]

end WindowComm

end TauCeti.HahnModule
