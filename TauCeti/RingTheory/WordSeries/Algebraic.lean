/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Polynomial
public import TauCeti.RingTheory.WordSeries.ProperSystem
import Mathlib.Basic.Finite.Sum

/-!
# Algebraic series in noncommuting letters

A word series over a commutative semiring is *algebraic* when it is the sum of its constant term and
a component of the solution of a proper algebraic system with finitely many unknowns. Only the
number of unknowns is finite; the alphabet is arbitrary, but an algebraic series only involves
letters of a system that defines it, so finitely many.

The algebraic series form a subalgebra that contains the polynomials, and over a commutative ring
this subalgebra is closed under inverses. For sums, products and inverses, an unknown is adjoined to
the systems of the given series, with a right side that has no constant term and no term `c z`. Let
`f` and `g` have constant terms `a` and `b` and proper parts `z_f` and `z_g`, with right sides `p_f`
and `p_g`. The right side of the new unknown is `p_f + p_g` for the sum and
`a p_g + b p_f + p_f z_g` for the product. Inverses are solutions `h` of linear equations
`h = g + f h` with `a = 0`; the right side of the new unknown `z`, whose value is the proper part of
`h`, is `p_g + b p_f + p_f z`.

A ring homomorphism between the coefficients sends algebraic series to algebraic series. A language
is an *algebraic support* over `R` when it is the support of an algebraic series over `R`. If the
coefficients of an algebraic series are `0` or `1`, the characteristic series of its support is
algebraic, also over every commutative semiring that receives a homomorphism from the
coefficients.

## Main definitions

* `TauCeti.WordSeries.IsAlgebraicSeries`: algebraic word series.
* `TauCeti.WordSeries.algebraicSubalgebra`: the subalgebra of algebraic series.
* `Language.IsAlgebraicSupport`: the supports of algebraic series.

## Main results

* `TauCeti.WordSeries.IsSolution.isAlgebraicSeries`: the components of the solution of a proper
  system with finitely many unknowns are algebraic, whatever the universe of the unknowns.
* `TauCeti.WordSeries.isAlgebraicSeries_congr`: whether a series is algebraic only depends on its
  coefficients at the nonempty words.
* `TauCeti.WordSeries.IsAlgebraicSeries.add`, `TauCeti.WordSeries.IsAlgebraicSeries.mul` and
  `TauCeti.WordSeries.IsAlgebraicSeries.inverse`: the closure properties.
* `TauCeti.WordSeries.IsAlgebraicSeries.of_eq_add_mul`: the solution of a linear equation
  `f = h + g f` with algebraic coefficients, where `g` has no constant term, is algebraic.
* `TauCeti.WordSeries.isAlgebraicSeries_ofFreeAlgebra`: polynomials are algebraic.
* `TauCeti.WordSeries.IsAlgebraicSeries.map`: algebraic series under a change of coefficients.
* `TauCeti.WordSeries.IsAlgebraicSeries.ofLanguage_support`: the characteristic series of the
  support of an algebraic series with coefficients `0` and `1`.
* `TauCeti.WordSeries.IsAlgebraicSeries.exists_finset`,
  `Language.IsAlgebraicSupport.exists_finset`: algebraic series and algebraic supports only involve
  finitely many letters.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Definition 6.6.4; the supports of algebraic series are its algebraic languages.
* A. Salomaa, M. Soittola, *Automata-Theoretic Aspects of Formal Power Series*, Springer, 1978,
  Chapter IV.
* The definition and the reduction to unknowns in `Type` are adapted from the Axiom formalization of
  Stanley's book, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0): `IsAlgebraicNC` in
  `EnumerativeCombinatorics/Definitions.lean` and `isAlgebraicNC_of_isAlgSystemSolution` in
  `EnumerativeCombinatorics/NoncommutativeSeries/Hadamard.lean`. The adjunction of an unknown
  follows the proof of `isAlgebraicNC_of_sub_eq_sum_smul` in the latter file. Algebraic supports are
  `IsAlgebraicLanguage` in the former file.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

open scoped Ring

variable {R ι κ κ' : Type*}

section CommSemiring

variable [CommSemiring R] {f g : WordSeries ι R}

/-- A word series is algebraic when it is the sum of its constant term and a component of the
solution of a proper algebraic system with finitely many unknowns. The unknowns are taken in `Type`;
by `TauCeti.WordSeries.IsSolution.isAlgebraicSeries` this is no restriction. -/
def IsAlgebraicSeries (f : WordSeries ι R) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (p : κ → FreeAlgebra R (ι ⊕ κ)) (r : κ → WordSeries ι R) (k : κ),
    IsProperSystem p ∧ IsSolution p r ∧ C (constantCoeff f) + r k = f

theorem isAlgebraicSeries_def : IsAlgebraicSeries f ↔
    ∃ (κ : Type) (_ : Finite κ) (p : κ → FreeAlgebra R (ι ⊕ κ)) (r : κ → WordSeries ι R) (k : κ),
      IsProperSystem p ∧ IsSolution p r ∧ C (constantCoeff f) + r k = f := .rfl

/-- The values at the family `s` of the polynomials that may be the right side of an equation of a
proper system. A family of series without constant terms solves a proper system if and only if its
members are such values. -/
private def properValues (s : κ → WordSeries ι R) : Submodule R (WordSeries ι R) :=
  (LinearMap.ker (affinePart (R := R)).toLinearMap).map (substSystem s).toLinearMap

private theorem mem_properValues {s : κ → WordSeries ι R} :
    f ∈ properValues s ↔ ∃ q, affinePart q = 0 ∧ substSystem s q = f := by
  simp [properValues]

/-- The values at a subfamily are values at the whole family. -/
private theorem properValues_comp_le (s : κ' → WordSeries ι R) (e : κ → κ') :
    properValues (s ∘ e) ≤ properValues s := by
  intro f hf
  obtain ⟨q, hq, rfl⟩ := mem_properValues.1 hf
  exact mem_properValues.2
    ⟨FreeAlgebra.lift R (FreeAlgebra.ι R ∘ Sum.map id e) q, by simp [hq], by simp⟩

private theorem mul_mem_properValues {s : κ → WordSeries ι R} (hf : f ∈ properValues s) (k : κ) :
    f * s k ∈ properValues s := by
  obtain ⟨q, hq, rfl⟩ := mem_properValues.1 hf
  exact mem_properValues.2 ⟨q * FreeAlgebra.ι R (.inr k), by simp [hq], by simp⟩

private theorem IsSolution.mem_properValues {p : κ → FreeAlgebra R (ι ⊕ κ)}
    {r : κ → WordSeries ι R} (hr : IsSolution p r) (hp : IsProperSystem p) (k : κ) :
    r k ∈ properValues r :=
  WordSeries.mem_properValues.2
    ⟨p k, isProperSystem_iff_affinePart_eq_zero.1 hp k, (hr.eq_substSystem k).symm⟩

/-- The members of a finite family without constant terms that solves a proper system are
algebraic. -/
private theorem isAlgebraicSeries_of_forall_mem_properValues [Finite κ] {s : κ → WordSeries ι R}
    (hs₀ : ∀ k, constantCoeff (s k) = 0) (hs : ∀ k, s k ∈ properValues s) (k : κ) :
    IsAlgebraicSeries (s k) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have h (m : Fin n) : (s ∘ e.symm) m ∈ properValues (s ∘ e.symm) := by
    refine properValues_comp_le (s ∘ e.symm) e ?_
    simpa [Function.comp_assoc] using hs (e.symm m)
  choose p hp hps using fun m => mem_properValues.1 (h m)
  exact ⟨Fin n, inferInstance, p, s ∘ e.symm, e k, isProperSystem_iff_affinePart_eq_zero.2 hp,
    ⟨fun m => hs₀ _, fun m => (hps m).symm⟩, by simp [hs₀]⟩

/-- Adjoining an unknown: let `s` be a finite family without constant terms that solves a proper
system, and let `f` be a series without constant term. If `f` satisfies an equation of a proper
system in the unknowns of `s` and one more unknown, which takes the value `f`, then `f` is
algebraic. -/
private theorem isAlgebraicSeries_of_mem_properValues_elim [Finite κ] {s : κ → WordSeries ι R}
    (hs₀ : ∀ k, constantCoeff (s k) = 0) (hs : ∀ k, s k ∈ properValues s)
    (hf₀ : constantCoeff f = 0) (hf : f ∈ properValues fun o : Option κ => o.elim f s) :
    IsAlgebraicSeries f :=
  isAlgebraicSeries_of_forall_mem_properValues (s := fun o : Option κ => o.elim f s)
    (Option.rec hf₀ hs₀) (Option.rec hf fun k => properValues_comp_le _ some (hs k)) none

/-- Let `s` be a finite family without constant terms that solves a proper system. The values at `s`
of the right sides of proper systems are algebraic. -/
private theorem isAlgebraicSeries_of_mem_properValues [Finite κ] {s : κ → WordSeries ι R}
    (hs₀ : ∀ k, constantCoeff (s k) = 0) (hs : ∀ k, s k ∈ properValues s)
    (hf : f ∈ properValues s) : IsAlgebraicSeries f := by
  refine isAlgebraicSeries_of_mem_properValues_elim hs₀ hs ?_ (properValues_comp_le _ some hf)
  obtain ⟨q, hq, rfl⟩ := mem_properValues.1 hf
  rw [constantCoeff_substSystem hs₀, ← fst_affinePart, hq, TrivSqZeroExt.fst_zero]

/-- The components of the solution of a proper system with finitely many unknowns are algebraic,
whatever the universe of the unknowns. -/
theorem IsSolution.isAlgebraicSeries [Finite κ] {p : κ → FreeAlgebra R (ι ⊕ κ)}
    {r : κ → WordSeries ι R} (hr : IsSolution p r) (hp : IsProperSystem p) (k : κ) :
    IsAlgebraicSeries (r k) :=
  isAlgebraicSeries_of_forall_mem_properValues hr.constantCoeff_eq_zero (hr.mem_properValues hp) k

/-- Whether a series is algebraic only depends on its coefficients at the nonempty words. -/
theorem isAlgebraicSeries_congr (h : ∀ w ≠ 1, coeff w f = coeff w g) :
    IsAlgebraicSeries f ↔ IsAlgebraicSeries g := by
  suffices H : ∀ {f g : WordSeries ι R}, (∀ w ≠ 1, coeff w f = coeff w g) →
      IsAlgebraicSeries f → IsAlgebraicSeries g from ⟨H h, H fun w hw => (h w hw).symm⟩
  rintro f g h ⟨κ, hκ, p, r, k, hp, hr, hf⟩
  refine ⟨κ, hκ, p, r, k, hp, hr, ?_⟩
  generalize constantCoeff f = a at hf
  subst hf
  ext w
  rcases eq_or_ne w 1 with rfl | hw
  · simp [← constantCoeff_apply, hr.constantCoeff_eq_zero]
  · simp [← h w hw, hw]

/-- Adding a constant does not change whether a series is algebraic. -/
@[simp] theorem isAlgebraicSeries_add_C_iff (a : R) :
    IsAlgebraicSeries (f + C a) ↔ IsAlgebraicSeries f :=
  isAlgebraicSeries_congr fun w hw => by simp [hw]

@[simp] theorem isAlgebraicSeries_zero : IsAlgebraicSeries (0 : WordSeries ι R) :=
  isAlgebraicSeries_of_mem_properValues (s := (Empty.elim : Empty → _)) nofun nofun (zero_mem _)

/-- Constant series are algebraic. -/
@[simp] theorem isAlgebraicSeries_C (a : R) : IsAlgebraicSeries (C a : WordSeries ι R) := by
  simpa using isAlgebraicSeries_add_C_iff (f := (0 : WordSeries ι R)) a

@[simp] theorem isAlgebraicSeries_one : IsAlgebraicSeries (1 : WordSeries ι R) := by
  simpa using isAlgebraicSeries_C (ι := ι) (1 : R)

/-- The series of a letter is algebraic. -/
@[simp] theorem isAlgebraicSeries_X (i : ι) : IsAlgebraicSeries (X i : WordSeries ι R) :=
  isAlgebraicSeries_of_mem_properValues (s := (Empty.elim : Empty → _)) nofun nofun
    (mem_properValues.2 ⟨FreeAlgebra.ι R (.inl i), by simp, by simp⟩)

/-- Two algebraic series are, up to constants, members of one finite family that solves a proper
system. -/
private theorem IsAlgebraicSeries.exists_common (hf : IsAlgebraicSeries f)
    (hg : IsAlgebraicSeries g) :
    ∃ (κ : Type) (_ : Finite κ) (s : κ → WordSeries ι R) (j k : κ) (a b : R),
      (∀ l, constantCoeff (s l) = 0) ∧ (∀ l, s l ∈ properValues s) ∧
        C a + s j = f ∧ C b + s k = g := by
  obtain ⟨κ, hκ, p, r, j, hp, hr, hf⟩ := hf
  obtain ⟨κ', hκ', p', r', k, hp', hr', hg⟩ := hg
  exact ⟨κ ⊕ κ', inferInstance, Sum.elim r r', .inl j, .inr k, _, _,
    Sum.rec hr.constantCoeff_eq_zero hr'.constantCoeff_eq_zero,
    Sum.rec (fun l => properValues_comp_le _ Sum.inl (hr.mem_properValues hp l))
      fun l => properValues_comp_le _ Sum.inr (hr'.mem_properValues hp' l), hf, hg⟩

namespace IsAlgebraicSeries

/-- Sums of algebraic series are algebraic. -/
theorem add (hf : IsAlgebraicSeries f) (hg : IsAlgebraicSeries g) : IsAlgebraicSeries (f + g) := by
  obtain ⟨κ, _, s, j, k, a, b, hs₀, hs, rfl, rfl⟩ := hf.exists_common hg
  refine (isAlgebraicSeries_congr (g := s j + s k) fun w hw => by simp [hw]).2 ?_
  exact isAlgebraicSeries_of_mem_properValues hs₀ hs (add_mem (hs j) (hs k))

/-- Products of algebraic series are algebraic. -/
theorem mul (hf : IsAlgebraicSeries f) (hg : IsAlgebraicSeries g) : IsAlgebraicSeries (f * g) := by
  obtain ⟨κ, _, s, j, k, a, b, hs₀, hs, rfl, rfl⟩ := hf.exists_common hg
  refine (isAlgebraicSeries_congr (g := a • s k + b • s j + s j * s k) fun w hw => ?_).2 ?_
  · simp [add_mul, mul_add, hw, mul_comm, add_assoc, add_left_comm]
  · exact isAlgebraicSeries_of_mem_properValues hs₀ hs (add_mem (add_mem
      (Submodule.smul_mem _ _ (hs k)) (Submodule.smul_mem _ _ (hs j)))
      (mul_mem_properValues (hs j) k))

/-- If `g` and `h` are algebraic and `g` has no constant term, then the solution `f` of the linear
equation `f = h + g f` is algebraic. -/
theorem of_eq_add_mul {h : WordSeries ι R} (hh : IsAlgebraicSeries h) (hg : IsAlgebraicSeries g)
    (hg₀ : constantCoeff g = 0) (hf : f = h + g * f) : IsAlgebraicSeries f := by
  obtain ⟨κ, _, s, j, k, a, b, hs₀, hs, rfl, rfl⟩ := hg.exists_common hh
  obtain rfl : a = 0 := by simpa [hs₀] using hg₀
  -- The new unknown takes the value `f'`, which differs from `f` by the constant `b`.
  obtain ⟨f', hf', rfl⟩ : ∃ f', f' = s k + s j * f ∧ f = C b + f' :=
    ⟨_, rfl, by simpa [add_assoc] using hf⟩
  have hf₀ : constantCoeff f' = 0 := by rw [hf']; simp [hs₀]
  replace hf' : f' = s k + b • s j + s j * f' := by
    conv_lhs => rw [hf']
    ext
    simp [mul_add, add_assoc, mul_comm]
  have hs' (l : κ) := properValues_comp_le (fun o : Option κ => o.elim f' s) some (hs l)
  refine (isAlgebraicSeries_congr (g := f') fun w hw => by simp [hw]).2
    (isAlgebraicSeries_of_mem_properValues_elim hs₀ hs hf₀ ?_)
  simpa only [Option.elim_none, ← hf'] using
    add_mem (add_mem (hs' k) (Submodule.smul_mem _ b (hs' j))) (mul_mem_properValues (hs' j) none)

end IsAlgebraicSeries

variable (R ι) in
/-- The subalgebra of algebraic word series. -/
def algebraicSubalgebra : Subalgebra R (WordSeries ι R) where
  carrier := {f | IsAlgebraicSeries f}
  mul_mem' := .mul
  add_mem' := .add
  algebraMap_mem' := isAlgebraicSeries_C

@[simp] theorem mem_algebraicSubalgebra : f ∈ algebraicSubalgebra R ι ↔ IsAlgebraicSeries f := .rfl

namespace IsAlgebraicSeries

/-- Finite sums of algebraic series are algebraic. -/
theorem sum {s : Finset κ} {F : κ → WordSeries ι R} (hF : ∀ k ∈ s, IsAlgebraicSeries (F k)) :
    IsAlgebraicSeries (∑ k ∈ s, F k) :=
  (algebraicSubalgebra R ι).sum_mem hF

/-- Powers of algebraic series are algebraic. -/
theorem pow (hf : IsAlgebraicSeries f) (n : ℕ) : IsAlgebraicSeries (f ^ n) :=
  (algebraicSubalgebra R ι).pow_mem hf n

/-- Scalar multiples of algebraic series are algebraic. -/
theorem smul {S : Type*} [Semiring S] [Module S R] [IsScalarTower S R R] (hf : IsAlgebraicSeries f)
    (a : S) : IsAlgebraicSeries (a • f) := by
  have h : a • f = (a • (1 : R)) • f := by ext; simp
  exact h ▸ (algebraicSubalgebra R ι).smul_mem hf _

end IsAlgebraicSeries

/-- Evaluating a noncommutative polynomial at algebraic series gives an algebraic series. -/
theorem isAlgebraicSeries_freeAlgebra_lift {F : κ → WordSeries ι R}
    (hF : ∀ k, IsAlgebraicSeries (F k)) (q : FreeAlgebra R κ) :
    IsAlgebraicSeries (FreeAlgebra.lift R F q) :=
  FreeAlgebra.lift_mem (S := algebraicSubalgebra R ι) fun _ _ k _ => hF k

/-- Substituting algebraic series for the unknowns of a polynomial gives an algebraic series. -/
theorem isAlgebraicSeries_substSystem {r : κ → WordSeries ι R} (hr : ∀ k, IsAlgebraicSeries (r k))
    (q : FreeAlgebra R (ι ⊕ κ)) : IsAlgebraicSeries (substSystem r q) :=
  substSystem_def r ▸ isAlgebraicSeries_freeAlgebra_lift (Sum.rec isAlgebraicSeries_X hr) q

/-- Polynomials are algebraic. -/
@[simp] theorem isAlgebraicSeries_ofFreeAlgebra (q : FreeAlgebra R ι) :
    IsAlgebraicSeries (ofFreeAlgebra R ι q) := by
  have h : ofFreeAlgebra R ι = FreeAlgebra.lift R X := by ext; simp
  exact h ▸ isAlgebraicSeries_freeAlgebra_lift isAlgebraicSeries_X q

/-- Series supported on one word are algebraic. -/
@[simp] theorem isAlgebraicSeries_monomial (w : FreeMonoid ι) (a : R) :
    IsAlgebraicSeries (monomial w a) := by
  have h : monomial w a = C a * ofFreeAlgebra R ι (FreeAlgebra.basisFreeMonoid R ι w) := by
    ext; simp [ofFreeAlgebra_basisFreeMonoid, -basisFreeMonoid_apply]
  exact h ▸ (isAlgebraicSeries_C a).mul (isAlgebraicSeries_ofFreeAlgebra _)

/-- Applying a ring homomorphism to the coefficients of an algebraic series gives an algebraic
series. -/
theorem IsAlgebraicSeries.map {S : Type*} [CommSemiring S] (hf : IsAlgebraicSeries f)
    (φ : R →+* S) : IsAlgebraicSeries (WordSeries.map φ f) := by
  obtain ⟨κ, hκ, p, r, k, hp, hr, h⟩ := hf
  algebraize [φ]
  refine ⟨κ, hκ, _, _, k, hp.baseChange S, hr.baseChange S, ?_⟩
  rw [RingHom.algebraMap_toAlgebra, constantCoeff_map, ← map_C, ← map_add, h]

/-- An algebraic series only involves finitely many letters. -/
theorem IsAlgebraicSeries.exists_finset (hf : IsAlgebraicSeries f) :
    ∃ s : Finset ι, ∀ w, coeff w f ≠ 0 → ∀ i ∈ w.toList, i ∈ s := by
  obtain ⟨κ, _, p, r, k, hp, hr, h⟩ := hf
  have hs : {i | ∃ k, ∃ u ∈ ((FreeAlgebra.basisFreeMonoid R (ι ⊕ κ)).repr (p k)).support,
      .inl i ∈ u.toList}.Finite := by
    simp only [Set.ofPred_exists, ← exists_prop]
    exact Set.finite_iUnion fun k => Set.Finite.biUnion (Finset.finite_toSet _) fun u _ =>
      (List.finite_toSet u.toList).preimage Sum.inl_injective.injOn
  have hrk : r k ∈ supported R (hs.toFinset : Set ι) := hr.mem_supported hp
    (fun k u hu i hi => by simpa using ⟨k, u, hu, hi⟩) k
  exact ⟨hs.toFinset, mem_supported.1 (h ▸ add_mem (C_mem_supported _) hrk)⟩

/-- If every coefficient of an algebraic series over `R` is `0` or `1`, then the characteristic
series of its support is algebraic over every commutative semiring `S` with a homomorphism
`R →+* S`. -/
theorem IsAlgebraicSeries.ofLanguage_support {S : Type*} [CommSemiring S]
    (hf : IsAlgebraicSeries f) (h : ∀ w, coeff w f = 0 ∨ coeff w f = 1) (φ : R →+* S) :
    IsAlgebraicSeries (ofLanguage S (support f)) := by
  simpa only [← map_ofLanguage φ, ofLanguage_support_eq_self_iff.2 h] using hf.map φ

section AlgebraicSupport

variable {L : Language ι}

variable (R) in
/-- A language is an algebraic support over `R` when it is the support of an algebraic series with
coefficients in `R`. The notion depends on `R`, and is not Mathlib's `Language.IsContextFree`. -/
def _root_.Language.IsAlgebraicSupport (L : Language ι) : Prop :=
  ∃ f : WordSeries ι R, IsAlgebraicSeries f ∧ support f = L

theorem _root_.Language.isAlgebraicSupport_iff :
    L.IsAlgebraicSupport R ↔ ∃ f : WordSeries ι R, IsAlgebraicSeries f ∧ support f = L := .rfl

/-- The support of an algebraic series is an algebraic support. -/
theorem IsAlgebraicSeries.isAlgebraicSupport_support (hf : IsAlgebraicSeries f) :
    (support f).IsAlgebraicSupport R := ⟨f, hf, rfl⟩

/-- If `1 ≠ 0` in `R` and the characteristic series of a language is algebraic over `R`, then the
language is an algebraic support over `R`. -/
theorem IsAlgebraicSeries.isAlgebraicSupport_of_ofLanguage [Nontrivial R]
    (hL : IsAlgebraicSeries (ofLanguage R L)) : L.IsAlgebraicSupport R :=
  support_ofLanguage (R := R) L ▸ hL.isAlgebraicSupport_support

/-- The words of an algebraic support only involve finitely many letters. -/
theorem _root_.Language.IsAlgebraicSupport.exists_finset (hL : L.IsAlgebraicSupport R) :
    ∃ s : Finset ι, ∀ l ∈ L, ∀ i ∈ l, i ∈ s := by
  obtain ⟨f, hf, rfl⟩ := hL
  obtain ⟨s, hs⟩ := hf.exists_finset
  exact ⟨s, fun l hl => by simpa using hs (.ofList l) (mem_support.1 hl)⟩

end AlgebraicSupport

end CommSemiring

namespace IsAlgebraicSeries

variable [CommRing R] {f g : WordSeries ι R}

/-- Negatives of algebraic series are algebraic. -/
theorem neg (hf : IsAlgebraicSeries f) : IsAlgebraicSeries (-f) :=
  (algebraicSubalgebra R ι).neg_mem hf

/-- Differences of algebraic series are algebraic. -/
theorem sub (hf : IsAlgebraicSeries f) (hg : IsAlgebraicSeries g) : IsAlgebraicSeries (f - g) :=
  (algebraicSubalgebra R ι).sub_mem hf hg

/-- The inverse of an algebraic series is algebraic. For a series which is not a unit this is the
statement that `0` is algebraic. -/
theorem inverse (hf : IsAlgebraicSeries f) : IsAlgebraicSeries f⁻¹ʳ := by
  by_cases hu : IsUnit (constantCoeff f)
  · have hf' : f * f⁻¹ʳ = 1 := Ring.mul_inverse_cancel _ (isUnit_iff_isUnit_constantCoeff.2 hu)
    refine of_eq_add_mul (isAlgebraicSeries_C (constantCoeff f)⁻¹ʳ)
      (isAlgebraicSeries_one.sub ((isAlgebraicSeries_C (constantCoeff f)⁻¹ʳ).mul hf))
      (constantCoeff_one_sub_C_inverse_mul hu) ?_
    simp only [sub_mul, one_mul, mul_assoc, hf', mul_one, add_sub_cancel]
  · simp [Ring.inverse_non_unit f (mt isUnit_iff_isUnit_constantCoeff.1 hu)]

end IsAlgebraicSeries

end TauCeti.WordSeries
