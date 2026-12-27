/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Valuation pairs of commutative rings

A subring `R` of a commutative ring `A` is a *valuation pair* (`Subring.IsValuationPair R`) if
for all `a b : A` there exists an idempotent `e : R` such that both `a` and `b` are `R`-multiples
of `a - e * (a - b) = (1 - e) * a + e * b`.

Every `PreValuationRing A` (in particular every `ValuationRing A`) is a valuation pair inside
itself (`Subring.isValuationPair_top`), and every `ValuationSubring F` of a field `F` is a
valuation pair inside `F` (`ValuationSubring.isValuationPair_toSubring`).

## Main definitions and results

* `Subring.IsValuationPair`: valuation-pair condition on a subring `R` of a commutative ring `A`.
* `Subring.isValuationPair_iff`: characterization of `Subring.IsValuationPair`.
* `Subring.isValuationPair_of_mem_or_mem`: sufficient condition when `R`-spans of singletons are
  totally ordered (no nontrivial idempotents needed).
* `Subring.IsValuationPair.top_subring`: if `R ⊆ A` is a valuation pair, then `⊤ : Subring R` is a
  valuation pair.
* `Subring.IsValuationPair.exists_unit_mul_mem_iff`: over a valuation pair, the conductor
  `{c ∈ R | a * c ∈ R}` of any `a : A` is `η⁻¹ R` for a unit `η` of `A`.
* `Subring.IsValuationPair.exists_unit_common_divisor`: over a valuation pair, two units `ξ`, `β`
  of `A` have a common divisor `η`, a unit with `ξ * η⁻¹ ∈ R`, `η⁻¹ * β ∈ R` and `η ≡ ξ` modulo
  `β R`.
* `Subring.IsValuationPair.isPrincipal_of_fg`: over a valuation pair, every finitely generated
  `R`-submodule of `A` is principal.
* `Subring.IsValuationPair.exists_unit_forall_mul_mem_iff`: a vector with a unit entry has a
  content, a unit `t` such that `c` times the vector has entries in `R` exactly when `t * c ∈ R`.
* `Subring.isValuationPair_top`: every `PreValuationRing A` is a valuation pair inside itself.
* `Subring.IsValuationPair.pi`: the product `⨅ w, (R w).comap (Pi.evalRingHom B w)` of valuation
  pairs `R w ⊆ B w` is a valuation pair in `∀ w, B w`.
* `Subring.IsValuationPair.comap`: a valuation pair `R ⊆ B` pulls back along an injective ring
  homomorphism `A →+* B` whose range contains `R`; for instance, the integral finite adeles of a
  Dedekind domain form a valuation pair, as the pullback of the full product of local integers.
* `ValuationSubring.isValuationPair_toSubring`: every valuation subring of a field is a valuation
  pair inside that field.

## References

* L. Alpöge and L. Sernau, Lean formalization of the generalized Riemann hypothesis for Dirichlet
  `L`-functions (`Lib/General/LinearAlgebra/IntegralLattices.lean`, `New.IsValuationPair`),
  <https://github.com/lsernau/grh-lean> (Apache 2.0). The conductor lemma
  `Subring.IsValuationPair.exists_unit_mul_mem_iff` follows
  `New.Floors.IntegralPlace.exists_unit_sub_mem` in
  `Lib/SiegelWeil/OneVector/SemilocalDensityBounds.lean` of the same repository, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`. The content of a vector,
  `Subring.IsValuationPair.exists_unit_forall_mul_mem_iff`, is
  `New.Floors.IntegralPlace.exists_content` in `Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean`
  of the same commit, where it is derived from the Hermite form of the vector; here it is derived
  from `Subring.IsValuationPair.isPrincipal_of_fg`. The common-divisor lemma
  `Subring.IsValuationPair.exists_unit_common_divisor` follows
  `New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_common_divisor` in
  `New/Spanning/Frames/FiniteShells.lean` of the same commit.
* N. Bourbaki, *Commutative Algebra*, Chapter VI (valuation rings and finitely generated ideals).
-/

public section

open Submodule

namespace Subring

variable {A : Type*} [CommRing A]

/-- A subring `R` of a commutative ring `A` is a valuation pair if for all `a b : A` there exists
an idempotent `e : R` such that `a` and `b` are `R`-multiples of `a - e * (a - b)`. -/
def IsValuationPair (R : Subring A) : Prop :=
  ∀ a b : A, ∃ e : R, IsIdempotentElem e ∧ R ∙ a ⊔ R ∙ b ≤ R ∙ (a - e * (a - b))

/-- Characterization of `Subring.IsValuationPair`. -/
theorem isValuationPair_iff {R : Subring A} :
    R.IsValuationPair ↔
      ∀ a b : A, ∃ e : R, IsIdempotentElem e ∧ R ∙ a ⊔ R ∙ b ≤ R ∙ (a - e * (a - b)) :=
  Iff.rfl

/-- If for all `a b : A` either `a ∈ R ∙ b` or `b ∈ R ∙ a`, then `R` is a valuation pair. -/
theorem isValuationPair_of_mem_or_mem {R : Subring A} (h : ∀ a b : A, a ∈ R ∙ b ∨ b ∈ R ∙ a) :
    R.IsValuationPair := by
  refine isValuationPair_iff.2 fun a b ↦ ?_
  rcases h a b with hab | hba
  · refine ⟨1, IsIdempotentElem.one, ?_⟩
    simpa [sup_le_iff, span_singleton_le_iff_mem] using hab
  · refine ⟨0, IsIdempotentElem.zero, ?_⟩
    simpa [sup_le_iff, span_singleton_le_iff_mem] using hba

/-- Every `PreValuationRing A` (in particular every `ValuationRing A`) is a valuation pair inside
itself. -/
theorem isValuationPair_top [PreValuationRing A] : (⊤ : Subring A).IsValuationPair :=
  isValuationPair_of_mem_or_mem fun a b ↦ by
    obtain ⟨c, hc | hc⟩ := PreValuationRing.cond a b
    · exact Or.inr (mem_span_singleton.2 ⟨⟨c, trivial⟩, by simp [Subring.smul_def, mul_comm, hc]⟩)
    · exact Or.inl (mem_span_singleton.2 ⟨⟨c, trivial⟩, by simp [Subring.smul_def, mul_comm, hc]⟩)

/-- **Conductors over a valuation pair are principal.** If `R ⊆ A` is a valuation pair, then for
every `a : A` there is a unit `η` of `A` such that `η * c ∈ R` exactly when `c ∈ R` and
`a * c ∈ R`. So the conductor `{c ∈ R | a * c ∈ R}` of `a` is the set `η⁻¹ R` of the multiples of
`η⁻¹`, which lies in `R`. For an element `e` given by the valuation-pair condition at `1` and `a`,
the unit is `1 - e * (1 - a)`. -/
theorem IsValuationPair.exists_unit_mul_mem_iff {R : Subring A} (hR : R.IsValuationPair) (a : A) :
    ∃ η : Aˣ, ∀ c : A, (η : A) * c ∈ R ↔ c ∈ R ∧ a * c ∈ R := by
  obtain ⟨e, -, hle⟩ := hR 1 a
  obtain ⟨r, hr⟩ := mem_span_singleton.1 (le_sup_left.trans hle (mem_span_singleton_self 1))
  obtain ⟨s, hs⟩ := mem_span_singleton.1 (le_sup_right.trans hle (mem_span_singleton_self a))
  rw [Subring.smul_def, smul_eq_mul] at hr hs
  obtain ⟨η, hη⟩ := IsUnit.of_mul_eq_one_right _ hr
  rw [← hη] at hr hs
  refine ⟨η, fun c ↦ ⟨fun hc ↦ ⟨?_, ?_⟩, fun ⟨hc, hac⟩ ↦ ?_⟩⟩
  · simpa [← mul_assoc, hr] using R.mul_mem r.property hc
  · simpa [← mul_assoc, hs] using R.mul_mem s.property hc
  · have h_eq : (η : A) * c = (1 - e) * c + e * (a * c) := by rw [hη]; ring
    rw [h_eq]
    exact R.add_mem (R.mul_mem (R.sub_mem R.one_mem e.property) hc) (R.mul_mem e.property hac)

/-- **Common divisor of two units over a valuation pair.** If `R ⊆ A` is a valuation pair, any two
units `ξ`, `β` of `A` have a common divisor `η` over `R`: a unit `η` of `A` with `ξ * η⁻¹ ∈ R` and
`η⁻¹ * β ∈ R`, so `η` divides both `ξ` and `β` inside `R`. Moreover `η` is congruent to `ξ` modulo
`β R`: `η = ξ + c * β` for some `c ∈ R`. The valuation-pair condition at `ξ`, `β` gives an
idempotent `e : R` with `ξ` and `β` both `R`-multiples of `d = ξ - e * (ξ - β)`, and `d`, being an
`R`-multiple that recovers the unit `ξ`, is itself the unit `η`. -/
theorem IsValuationPair.exists_unit_common_divisor {R : Subring A} (hR : R.IsValuationPair)
    (ξ β : Aˣ) :
    ∃ η : Aˣ, (ξ : A) * η⁻¹.val ∈ R ∧ η⁻¹.val * (β : A) ∈ R ∧
      ∃ c ∈ R, (η : A) = (ξ : A) + c * (β : A) := by
  obtain ⟨e, he_idem, hle⟩ := hR (ξ : A) (β : A)
  obtain ⟨x, hx⟩ :=
    mem_span_singleton.1 (le_sup_left.trans hle (mem_span_singleton_self (ξ : A)))
  obtain ⟨y, hy⟩ :=
    mem_span_singleton.1 (le_sup_right.trans hle (mem_span_singleton_self (β : A)))
  rw [Subring.smul_def, smul_eq_mul] at hx hy
  -- `d = ξ - e * (ξ - β)`; `hx : ↑x * d = ↑ξ` and `hy : ↑y * d = ↑β`.
  have he' : (e : A) * (e : A) = (e : A) := by exact_mod_cast he_idem
  have hξ : (ξ : A) = ((ξ : A) - (e : A) * ((ξ : A) - (β : A))) * (x : A) := by
    rw [mul_comm]; exact hx.symm
  have hβ : (β : A) = ((ξ : A) - (e : A) * ((ξ : A) - (β : A))) * (y : A) := by
    rw [mul_comm]; exact hy.symm
  -- `e * d = e * β`, since `e` is idempotent.
  have h_ed : (e : A) * ((ξ : A) - (e : A) * ((ξ : A) - (β : A))) = (e : A) * (β : A) := by
    linear_combination ((β : A) - (ξ : A)) * he'
  -- Rewriting `e * ξ = ↑x * (e * β)` via `hξ` and `h_ed` turns `d` into `ξ + (e - x * e) * β`.
  have hd_eq : (ξ : A) + ((e : A) - (x : A) * (e : A)) * (β : A)
      = (ξ : A) - (e : A) * ((ξ : A) - (β : A)) := by
    linear_combination (e : A) * hξ + (x : A) * h_ed
  -- `d` has right inverse `ξ⁻¹ * x`, as `d * x = ξ` recovers the unit `ξ`.
  have hd_inv : ((ξ : A) - (e : A) * ((ξ : A) - (β : A))) * (ξ⁻¹.val * (x : A)) = 1 := by
    linear_combination ξ.mul_inv - ξ⁻¹.val * hξ
  let η : Aˣ := .mkOfMulEqOne ((ξ : A) + ((e : A) - (x : A) * (e : A)) * (β : A))
    (ξ⁻¹.val * (x : A)) (by rw [hd_eq]; exact hd_inv)
  have hη_inv : η⁻¹.val = ξ⁻¹.val * (x : A) := rfl
  refine ⟨η, ?_, ?_, (e : A) - (x : A) * (e : A),
    sub_mem e.property (mul_mem x.property e.property), rfl⟩
  · -- `ξ * η⁻¹ = ξ * (ξ⁻¹ * x) = x ∈ R`.
    rw [hη_inv, ← mul_assoc, ξ.mul_inv, one_mul]
    exact x.property
  · -- `η⁻¹ * β = ξ⁻¹ * x * β = y ∈ R`, using `β = d * y` and `d * (ξ⁻¹ * x) = 1`.
    have hy_eq : ξ⁻¹.val * (x : A) * (β : A) = (y : A) := by
      linear_combination (ξ⁻¹.val * (x : A)) * hβ + (y : A) * hd_inv
    rw [hη_inv, hy_eq]
    exact y.property

/-- **Finitely generated submodules over a valuation pair are principal.** If `R ⊆ A` is a
valuation pair, every finitely generated `R`-submodule of `A` is generated by one element. The
valuation-pair condition makes `R ∙ a ⊔ R ∙ b` the span of `a - e * (a - b)`, for an idempotent
`e : R` depending on `a` and `b`. -/
theorem IsValuationPair.isPrincipal_of_fg {R : Subring A} (hR : R.IsValuationPair)
    {M : Submodule R A} (hM : M.FG) : M.IsPrincipal := by
  induction M, hM using Submodule.fg_induction with
  | singleton x => exact ⟨x, rfl⟩
  | sup M N _ _ hM hN =>
    obtain ⟨a, rfl⟩ := hM.principal
    obtain ⟨b, rfl⟩ := hN.principal
    obtain ⟨e, -, hle⟩ := hR a b
    refine ⟨a - e * (a - b), le_antisymm hle ((span_singleton_le_iff_mem _ _).2 ?_)⟩
    have h : a - e * (a - b) = (1 - e) • a + e • b := by
      simp only [Subring.smul_def, smul_eq_mul]
      push_cast
      ring
    rw [h]
    exact add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self a)))
      (mem_sup_right (smul_mem _ _ (mem_span_singleton_self b)))

/-- **The content of a vector over a valuation pair.** Let `R ⊆ A` be a valuation pair and let
`p` be a vector over a finite index type with a unit entry `p i`. There is a unit `t` of `A`
such that `c * p j ∈ R` for every `j` exactly when `t * c ∈ R`: the `R`-span of the entries of
`p` is `R ∙ t`. -/
theorem IsValuationPair.exists_unit_forall_mul_mem_iff {R : Subring A} (hR : R.IsValuationPair)
    {ι : Type*} [Finite ι] {p : ι → A} {i : ι} (hp : IsUnit (p i)) :
    ∃ t : Aˣ, ∀ c : A, (∀ j, c * p j ∈ R) ↔ (t : A) * c ∈ R := by
  obtain ⟨d, hd⟩ := (hR.isPrincipal_of_fg (fg_span (Set.finite_range p))).principal
  have hpd (j : ι) : p j ∈ R ∙ d := hd ▸ subset_span ⟨j, rfl⟩
  obtain ⟨r, hr⟩ := mem_span_singleton.1 (hpd i)
  rw [Subring.smul_def, smul_eq_mul] at hr
  have hdu : IsUnit d := isUnit_of_mul_isUnit_right (hr ▸ hp)
  refine ⟨hdu.unit, fun c ↦ ⟨fun h ↦ ?_, fun h j ↦ ?_⟩⟩
  · -- multiplication by `c` maps the span of the entries of `p` into `R`, and `d` lies in it
    have hmul (x : A) (hx : x ∈ span R (Set.range p)) : c * x ∈ R := by
      induction hx using span_induction with
      | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h j
      | zero => simp
      | add x y _ _ hx hy => simpa only [mul_add] using R.add_mem hx hy
      | smul a x _ hx =>
        simpa only [Subring.smul_def, smul_eq_mul, mul_left_comm] using R.mul_mem a.property hx
    rw [IsUnit.unit_spec, mul_comm]
    exact hmul d (hd ▸ mem_span_singleton_self d)
  · obtain ⟨s, hs⟩ := mem_span_singleton.1 (hpd j)
    rw [← hs, Subring.smul_def, smul_eq_mul, mul_left_comm, mul_comm c]
    exact R.mul_mem s.property (by simpa only [IsUnit.unit_spec] using h)

section Pi

variable {σ : Type*} {B : σ → Type*} [∀ w, CommRing (B w)]

/-- If every `R w ⊆ B w` is a valuation pair, then so is the product subring
`⨅ w, (R w).comap (Pi.evalRingHom B w)` of `∀ w, B w`, the families `x` with `x w ∈ R w` for all
`w`. For instance, the integers `∏ w, O w` of a product of fields `∏ w, F w` with valuation
subrings `O w` form a valuation pair (with `ValuationSubring.isValuationPair_toSubring`). -/
theorem IsValuationPair.pi {R : ∀ w, Subring (B w)} (hR : ∀ w, (R w).IsValuationPair) :
    (⨅ w, (R w).comap (Pi.evalRingHom B w)).IsValuationPair := by
  set S := ⨅ w, (R w).comap (Pi.evalRingHom B w)
  have hS (x : ∀ w, B w) : x ∈ S ↔ ∀ w, x w ∈ R w := by simp [S, mem_iInf]
  refine isValuationPair_iff.2 fun a b ↦ ?_
  choose e he hle using fun w ↦ isValuationPair_iff.1 (hR w) (a w) (b w)
  have mul_mem {x : ∀ w, B w} (hx : ∀ w, x w ∈ R w ∙ (a w - e w * (a w - b w))) :
      x ∈ S ∙ (a - (fun w ↦ (e w : B w)) * (a - b)) := by
    choose r hr using fun w ↦ mem_span_singleton.1 (hx w)
    refine mem_span_singleton.2
      ⟨⟨fun w ↦ r w, (hS _).2 fun w ↦ (r w).property⟩, funext fun w ↦ ?_⟩
    simpa [Subring.smul_def] using hr w
  refine ⟨⟨fun w ↦ e w, (hS _).2 fun w ↦ (e w).property⟩,
    Subtype.ext (funext fun w ↦ congrArg Subtype.val (he w).eq), sup_le ?_ ?_⟩ <;>
    refine (span_singleton_le_iff_mem _ _).2 (mul_mem fun w ↦ ?_)
  · exact le_sup_left.trans (hle w) (mem_span_singleton_self _)
  · exact le_sup_right.trans (hle w) (mem_span_singleton_self _)

end Pi

section Comap

variable {B : Type*} [CommRing B]

/-- A valuation pair `R ⊆ B` pulls back along an injective ring homomorphism `f : A →+* B` whose
range contains `R`: then `R.comap f` is a valuation pair in `A`. The idempotent and the
multipliers that witness the condition in `B` lie in `R`, hence come from `A`. -/
theorem IsValuationPair.comap {R : Subring B} (hR : R.IsValuationPair) {f : A →+* B}
    (hf : Function.Injective f) (hRf : R ≤ f.range) : (R.comap f).IsValuationPair := by
  have lift (x : R) : ∃ y : R.comap f, f y = x := by
    obtain ⟨y, hy⟩ := hRf x.property
    exact ⟨⟨y, by simp [hy]⟩, hy⟩
  refine isValuationPair_iff.2 fun a b ↦ ?_
  obtain ⟨e, he, hle⟩ := isValuationPair_iff.1 hR (f a) (f b)
  obtain ⟨e', he'⟩ := lift e
  -- a multiple in `B` of `f (a - e' * (a - b))` by an element of `R` is a multiple in `A`
  have mem_of_mem {x : A} (hx : f x ∈ R ∙ (f a - e * (f a - f b))) :
      x ∈ R.comap f ∙ (a - e' * (a - b)) := by
    obtain ⟨r, hr⟩ := mem_span_singleton.1 hx
    obtain ⟨r', hr'⟩ := lift r
    refine mem_span_singleton.2 ⟨r', hf ?_⟩
    simpa [Subring.smul_def, hr', he'] using hr
  refine ⟨e', ?_, sup_le ((span_singleton_le_iff_mem _ _).2 ?_)
    ((span_singleton_le_iff_mem _ _).2 ?_)⟩
  · refine Subtype.ext (hf ?_)
    simpa [he'] using congrArg Subtype.val he.eq
  · exact mem_of_mem (le_sup_left.trans hle (mem_span_singleton_self _))
  · exact mem_of_mem (le_sup_right.trans hle (mem_span_singleton_self _))

/-- If `R ⊆ A` is a valuation pair, then `R` is a valuation pair inside itself: `⊤ : Subring R` is
the pullback of `R` along the inclusion `R.subtype`. -/
theorem IsValuationPair.top_subring {R : Subring A} (hR : R.IsValuationPair) :
    (⊤ : Subring R).IsValuationPair := by
  have h : R.comap R.subtype = ⊤ := eq_top_iff.2 fun x _ ↦ x.property
  simpa [h] using hR.comap Subtype.coe_injective (range_subtype R).ge

end Comap

end Subring

namespace ValuationSubring

variable {F : Type*} [Field F]

/-- Every valuation subring `O` of a field `F` is a valuation pair inside `F`. -/
theorem isValuationPair_toSubring (O : ValuationSubring F) : O.toSubring.IsValuationPair :=
  Subring.isValuationPair_of_mem_or_mem fun a b ↦ (le_total (O.valuation a) (O.valuation b)).imp
    (fun h ↦ let ⟨y, hy⟩ := (O.valuation_le_iff a b).1 h
      mem_span_singleton.2 ⟨y, by simpa [Subring.smul_def, mul_comm] using hy⟩)
    (fun h ↦ let ⟨y, hy⟩ := (O.valuation_le_iff b a).1 h
      mem_span_singleton.2 ⟨y, by simpa [Subring.smul_def, mul_comm] using hy⟩)

end ValuationSubring
